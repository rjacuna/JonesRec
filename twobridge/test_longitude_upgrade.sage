"""Failure-path, quotient, migration, independent-replay and lifecycle tests."""
import copy,json,os,runpy,signal,subprocess,sys,tempfile,time,unittest
from pathlib import Path
from sage.all import matrix
from trefoil_pipeline import ROOT
from skein_store import Store,digest
from annihilation_inputs import validate_operator,stored_operator
from u_laurent_engine import compile_diagram,evaluate as legacy
from longitude_laurent_engine import evaluate,quotient,migrate_frontier
from le_geometry import peripheral,as_curve
from k811_longitude_first_jet import basis
from parallel_backend import parallel
E=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))


class Upgrade(unittest.TestCase):
    def test_operator_schema_and_relative_path(self):
        original=stored_operator('5_2','A',path='out/jonesrec_ops.sqlite')
        self.assertIs(validate_operator(original),original)
        for row in ([original['order']+1,0,0,1],[-1,0,0,1],[0,0,0,0.5],[True,0,0,1]):
            bad=copy.deepcopy(original);bad['coefficients'].append(row)
            with self.assertRaises(ValueError):validate_operator(bad)
        bad=copy.deepcopy(original);bad['order']+=1
        with self.assertRaises(ValueError):validate_operator(bad)
    def test_ambiguous_handedness_and_source_barrier(self):
        source=json.loads((ROOT/'aj/data/figure_eight_quantum_longitude_9b113af04bc78243.json').read_text())
        honest=E['honest_J2']('4_1')
        with self.assertRaisesRegex(ValueError,'ambiguous'):
            E['calibrate'](source['U'],'4_1',honest,{'presentation':[7,1]})
        mirror,data=E['calibrate'](source['U'],'4_1',honest,{'presentation':[5,3]})
        self.assertIn('Schubert',data['justification'])
        old=E['source_barrier'].__globals__['ENTRY_PATH']
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'source';p.write_text('changed')
            E['source_barrier'].__globals__['ENTRY_PATH']=p
            try:
                with self.assertRaisesRegex(ValueError,'source changed'):E['source_barrier'](E['implementation_manifest']())
            finally:E['source_barrier'].__globals__['ENTRY_PATH']=old
    def test_quotient_resume_migration_and_parallel(self):
        curves=[as_curve(peripheral(3,1,0)[0])]+basis(1)
        with tempfile.TemporaryDirectory() as d:
            s=Store(Path(d)/'facts.sqlite');spec,compilation=compile_diagram(curves,s,r3=200,beam=50)
            old,_=legacy(spec);expected=quotient(old)
            actual,_=evaluate(spec);self.assertEqual(actual,expected)
            with parallel(2,['frontier']):
                out,_=evaluate(spec);self.assertEqual(out,expected)
            for prime in (101,None):
                task=digest({'test':'resume','prime':prime})
                with self.assertRaises(RuntimeError):evaluate(spec,s,task,prime=prime,max_states=0)
                resumed,_=evaluate(spec,s,task,prime=prime)
                reference={m:c%prime for m,c in expected.items() if c%prime} if prime else expected
                self.assertEqual(resumed,reference)
            s.put('old','input',0,{'compilation':compilation})
            with self.assertRaises(RuntimeError):legacy(spec,s,'old',max_states=0)
            migrate_frontier(s,'old','migrated',spec)
            migrated,_=evaluate(spec,s,'migrated');self.assertEqual(migrated,expected)
            changed=copy.deepcopy(spec);changed['order']=list(reversed(changed['order']))
            with self.assertRaises(ValueError):migrate_frontier(s,'old','bad',changed)
    def test_independent_replay_and_tamper(self):
        path=ROOT/'aj/data/stored_A_longitude_5_2_a01902832dd50585.json'
        with tempfile.TemporaryDirectory() as d:
            s=Store(Path(d)/'replay.sqlite');result=E['verify_export'](path,s)
            self.assertTrue(result['stored_A_in_Ann_J'])
            data=json.loads(path.read_text());data['forward_action'][0][0]='0'
            p=Path(d)/'bad.json';p.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError,'forward action'):E['verify_export'](p,s)
    def test_supervisor_exit_signal_and_user_stop(self):
        env=dict(os.environ,PYTHONPATH=str(ROOT/'twobridge'))
        with tempfile.TemporaryDirectory() as d:
            for code in ('raise SystemExit(7)','import os,signal;os.kill(os.getpid(),signal.SIGKILL)'):
                proc=subprocess.run([sys.executable,str(ROOT/'twobridge/supervise_longitude.py'),'--db',str(Path(d)/'life.sqlite'),
                                     '--command',sys.executable,'-c',code],env=env,capture_output=True,text=True)
                self.assertNotEqual(proc.returncode,0)
                receipt=json.loads([v[5:] for v in proc.stdout.splitlines() if v.startswith('EXIT ')][0])
                self.assertFalse(receipt['user_stop'])
                self.assertEqual(receipt['signal'],9 if 'SIGKILL' in code else None)
            proc=subprocess.Popen([sys.executable,str(ROOT/'twobridge/supervise_longitude.py'),'--db',str(Path(d)/'stop.sqlite'),
                                   '--command',sys.executable,'-c','import time;time.sleep(300)'],env=env,stdout=subprocess.PIPE,text=True)
            self.assertTrue(proc.stdout.readline().startswith('LAUNCHED'))
            proc.send_signal(signal.SIGTERM);out,_=proc.communicate(timeout=10)
            receipt=json.loads([v[5:] for v in out.splitlines() if v.startswith('EXIT ')][0])
            self.assertTrue(receipt['user_stop']);self.assertEqual(receipt['signal'],15)

    def test_interrupt_running_pool(self):
        # Interrupt the coordinator while a worker is still running. Cleanup
        # must not wait for the worker's five-minute computation to finish.
        code='''
import os,time
from parallel_backend import parallel,ordered_map
def work(i):
    print('WORKER '+str(os.getpid()),flush=True)
    time.sleep(300)
with parallel(2,['columns']):ordered_map('columns',work,[0,1])
'''
        proc=subprocess.Popen([sys.executable,'-c',code],stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE,text=True,start_new_session=True)
        try:
            self.assertTrue(proc.stdout.readline().startswith('WORKER '))
            proc.send_signal(signal.SIGINT)
            _,err=proc.communicate(timeout=10)
            self.assertNotEqual(proc.returncode,0)
            self.assertIn('KeyboardInterrupt',err)
        finally:
            if proc.poll() is None:os.killpg(proc.pid,signal.SIGKILL);proc.wait()

if __name__=='__main__':unittest.main()
