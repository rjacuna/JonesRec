"""Real 4_1 in-memory checkpoint survives supervisor kill and exact resume."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

from le_geometry import peripheral,as_curve
from k811_longitude_first_jet import basis
from u_laurent_engine import compile_diagram,encode
from longitude_laurent_engine import evaluate
from computation_resources import Resources
from external_memory_watchdog import WatchdogPolicy
from supervise_longitude import supervise
from skein_store import Store


class LaurentWatchdogTests(unittest.TestCase):
    def test_kill_resume_exact_figure_eight(self):
        spec,_=compile_diagram([as_curve(peripheral(5,3,0)[0])]+basis(1),r3=200,beam=50)
        expected,stats=evaluate(spec)
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);(root/'spec.json').write_text(json.dumps(spec))
            script=root/'worker.py'
            script.write_text('''
import json,sys,time
from pathlib import Path
from skein_store import Store
from certification_progress import attempt
from computation_resources import current_resources
import longitude_laurent_engine as L
p=Path(sys.argv[1]);s=Store(p/'facts.sqlite');spec=json.loads((p/'spec.json').read_text())
assert current_resources().frontier_storage=='memory'
original=L.save_frontier
def save(*args,**kwargs):
    result=original(*args,**kwargs)
    if not (p/'checkpoint-ready').exists():
        (p/'checkpoint-ready').write_text('1')
        time.sleep(30)  # injected interruption after commit, before progress event
    return result
L.save_frontier=save
with attempt(s):L.evaluate(spec,s,'figure-eight',checkpoint_every=1)
''')
            interrupted=[]
            def sample(pid):
                if pid is not None and (root/'checkpoint-ready').exists() and not interrupted:
                    interrupted.append(pid)
                    return {'pressured':True,'recovered':False,'reasons':['injected_test_pressure']}
                return {'pressured':False,'recovered':True,'reasons':[]}
            output=io.StringIO()
            with contextlib.redirect_stdout(output):
                rc=supervise([sys.executable,str(script),directory],root/'facts.sqlite',root/'runs',
                    WatchdogPolicy(poll_seconds=0.02,recovery_seconds=0.02,terminate_seconds=0.1),sample=sample)
            self.assertEqual(rc,0,output.getvalue());self.assertEqual(len(interrupted),1)
            result=Store(root/'facts.sqlite').get('figure-eight','result',0)
            self.assertEqual(result,{'polynomial':encode(expected),'stats':stats})
            receipts=[json.loads(line[5:]) for line in output.getvalue().splitlines() if line.startswith('EXIT ')]
            self.assertEqual([r['status'] for r in receipts],['memory_restart','success'])
            self.assertEqual(receipts[0]['durable_progress']['kernel:figure-eight'],1)
            self.assertEqual(Resources().frontier_storage,'memory')


if __name__=='__main__':unittest.main()
