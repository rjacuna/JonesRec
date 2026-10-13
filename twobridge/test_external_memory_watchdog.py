import contextlib
import io
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from computation_resources import Resources
from external_memory_watchdog import WatchdogPolicy,PressureSampler,RestartBudget,wait_recovery
from supervise_longitude import supervise,ROOT


NORMAL={'pressured':False,'recovered':True,'reasons':[]}
PRESSURE={'pressured':True,'recovered':False,'reasons':['test_pressure']}


def exits(text):
    return [json.loads(line[5:]) for line in text.splitlines() if line.startswith('EXIT ')]


class WatchdogTests(unittest.TestCase):
    def test_policy_and_fast_default(self):
        self.assertEqual(Resources().frontier_storage,'memory')
        for kw in ({'poll_seconds':0},{'rss_gib':-1},{'max_restarts':-1},
                   {'stall_retries':0},{'recovery_seconds':float('nan')},
                   {'system_pressure':False},{'available_percent':20,'recovered_percent':10}):
            with self.assertRaises(ValueError):WatchdogPolicy(**kw)

    def test_live_sensor_read_only(self):
        with patch('external_memory_watchdog.process_tree',side_effect=AssertionError('unexpected RSS scan')):
            value=PressureSampler(WatchdogPolicy())(os.getpid())
        self.assertIn('recovered',value)
        if sys.platform=='darwin':self.assertIn(value['macos_pressure'],('normal','warning','critical'))

    def test_linux_available_memory_hysteresis(self):
        with patch('external_memory_watchdog.sys.platform','linux'):
            sample=PressureSampler(WatchdogPolicy())
            for available,pressured,recovered in ((9,True,False),(12,False,False),(16,False,True)):
                with patch.object(Path,'read_text',return_value=f'MemTotal: 100 kB\nMemAvailable: {available} kB\n'):
                    actual=sample();self.assertEqual((actual['pressured'],actual['recovered']),(pressured,recovered))

    def test_recovery_wait_resets_on_pressure(self):
        clock=[0];observations=iter([NORMAL,NORMAL,PRESSURE,NORMAL,NORMAL,NORMAL,NORMAL,NORMAL])
        def sleep(seconds):clock[0]+=seconds
        with patch('external_memory_watchdog.time.monotonic',side_effect=lambda:clock[0]),\
             patch('external_memory_watchdog.time.sleep',side_effect=sleep):
            self.assertTrue(wait_recovery(lambda _:next(observations),WatchdogPolicy(recovery_seconds=1),
                                         lambda:False,lambda *a,**k:None))
        self.assertEqual(clock[0],2.5)

    def test_no_progress_and_total_retry_bounds(self):
        budget=RestartBudget(WatchdogPolicy())
        self.assertEqual(budget.decision({'task':5}),'memory_restart')
        self.assertEqual(budget.decision({'task':5}),'memory_stalled')
        budget=RestartBudget(WatchdogPolicy(max_restarts=2))
        self.assertEqual(budget.decision({'task':5}),'memory_restart')
        self.assertEqual(budget.decision({'task':6}),'memory_restart')
        self.assertEqual(budget.decision({'task':7}),'memory_restart_limit')

    def supervise_fixture(self,directory,code,policy,sample=None):
        fixture=Path(directory)/'fixture.py';fixture.write_text(code)
        output=io.StringIO()
        with contextlib.redirect_stdout(output):
            code=supervise([sys.executable,str(fixture),str(directory)],Path(directory)/'facts.sqlite',
                           Path(directory)/'runs',policy,sample=sample)
        return code,output.getvalue()

    def test_real_rss_kill_and_restart_from_committed_checkpoint(self):
        code='''
import sys,time
from pathlib import Path
from skein_store import Store
from certification_progress import attempt,report
d=Path(sys.argv[1]);s=Store(d/'facts.sqlite')
with attempt(s):
    report('kernel_started',task='test',resumed_layer=0)
    old=s.get('test','laurent_frontier',1)
    if old is None:
        s.put('test','laurent_frontier',1,{'layer':1})
        # No progress event: kill between durable commit and event emission.
        memory=bytearray(100*1024*1024)
        time.sleep(30)
    else:
        assert old=={'layer':1}
        s.put('test','result',0,{'resumed':True})
'''
        with tempfile.TemporaryDirectory() as directory:
            policy=WatchdogPolicy(system_pressure=False,rss_gib=0.08,poll_seconds=0.02,
                                  recovery_seconds=0.02,terminate_seconds=0.1)
            rc,out=self.supervise_fixture(directory,code,policy)
            self.assertEqual(rc,0,out)
            records=exits(out);self.assertEqual([r['status'] for r in records],['memory_restart','success'])
            self.assertEqual(records[0]['durable_progress']['kernel:test'],1)
            self.assertEqual(records[0]['completed_checkpoints'],{})

    def test_repeated_pressure_stops_without_loop(self):
        with tempfile.TemporaryDirectory() as directory:
            policy=WatchdogPolicy(system_pressure=False,rss_gib=1,poll_seconds=0.01,
                                  recovery_seconds=0,terminate_seconds=0.1)
            rc,out=self.supervise_fixture(directory,'import time;time.sleep(30)',policy,
                                         lambda pid:PRESSURE if pid else NORMAL)
            self.assertEqual(rc,86,out)
            self.assertEqual([r['status'] for r in exits(out)],['memory_restart','memory_stalled'])

    def test_failure_does_not_restart(self):
        with tempfile.TemporaryDirectory() as directory:
            rc,out=self.supervise_fixture(directory,'raise SystemExit(7)',WatchdogPolicy(poll_seconds=0.01),
                                         lambda _:NORMAL)
            self.assertEqual(rc,7,out);self.assertEqual(len(exits(out)),1)

    def test_monitor_failure_is_fail_closed(self):
        def sample(pid):
            if pid:raise OSError('sensor unavailable')
            return NORMAL
        with tempfile.TemporaryDirectory() as directory:
            rc,out=self.supervise_fixture(directory,'import time;time.sleep(30)',
                                         WatchdogPolicy(poll_seconds=0.01,terminate_seconds=0.1),sample)
            self.assertEqual(rc,86,out)
            self.assertEqual([r['status'] for r in exits(out)],['memory_monitor_failed'])

    def test_source_change_blocks_restart(self):
        with tempfile.TemporaryDirectory() as directory:
            with patch('supervise_longitude.source_identity',side_effect=['old','old','changed']):
                rc,out=self.supervise_fixture(directory,'import time;time.sleep(30)',
                    WatchdogPolicy(recovery_seconds=0,terminate_seconds=0.1),lambda pid:PRESSURE if pid else NORMAL)
            self.assertEqual(rc,86,out);self.assertEqual(len(exits(out)),1)
            self.assertIn('source_changed_auto_resume_refused',out)

    def test_user_stop_while_waiting_never_restarts(self):
        with tempfile.TemporaryDirectory() as directory:
            code='''
import sys,time
from pathlib import Path
from supervise_longitude import supervise
from external_memory_watchdog import WatchdogPolicy
normal={'pressured':False,'recovered':True,'reasons':[]}
pressure={'pressured':True,'recovered':False,'reasons':['test']}
count=0
def sample(pid):
    global count
    count+=1
    return normal if count==1 else pressure
p=Path(sys.argv[1])
raise SystemExit(supervise([sys.executable,'-c','import time;time.sleep(30)'],p/'facts.sqlite',p/'runs',
    WatchdogPolicy(poll_seconds=0.01,recovery_seconds=0.01,terminate_seconds=0.1),sample=sample))
'''
            env=dict(os.environ,PYTHONPATH=str(ROOT/'twobridge'))
            child=subprocess.Popen([sys.executable,'-u','-c',code,directory],env=env,stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE,text=True,start_new_session=True)
            lines=[]
            try:
                while True:
                    line=child.stdout.readline();self.assertTrue(line)
                    lines.append(line)
                    if 'watchdog_waiting_for_recovery' in line:break
                child.send_signal(signal.SIGTERM)
                out,err=child.communicate(timeout=5);text=''.join(lines)+out
                self.assertEqual(child.returncode,143,err)
                self.assertEqual(text.count('LAUNCHED '),1)
                self.assertIn('user_stopped_while_waiting',text)
            finally:
                if child.poll() is None:os.killpg(child.pid,signal.SIGKILL);child.wait()

    def test_terminates_worker_even_when_coordinator_exits_first(self):
        with tempfile.TemporaryDirectory() as directory:
            code='''
import subprocess,sys,time
from pathlib import Path
d=Path(sys.argv[1])
worker="import os,signal,sys,time; from pathlib import Path; signal.signal(signal.SIGTERM,signal.SIG_IGN); Path(sys.argv[1]).write_text(str(os.getpid())); time.sleep(30)"
subprocess.Popen([sys.executable,'-c',worker,str(d/'worker.pid')])
time.sleep(30)
'''
            def sample(pid):return PRESSURE if pid and (Path(directory)/'worker.pid').exists() else NORMAL
            rc,out=self.supervise_fixture(directory,code,
                WatchdogPolicy(poll_seconds=0.01,terminate_seconds=0.02,max_restarts=0),sample)
            self.assertEqual(rc,86,out)
            pid=int((Path(directory)/'worker.pid').read_text())
            for _ in range(50):
                result=subprocess.run(['ps','-p',str(pid),'-o','stat='],capture_output=True,text=True)
                if not result.stdout.strip() or result.stdout.strip().startswith('Z'):break
                time.sleep(0.01)
            else:
                os.kill(pid,signal.SIGKILL)
                self.fail('worker survived pressure termination')


if __name__=='__main__':unittest.main()
