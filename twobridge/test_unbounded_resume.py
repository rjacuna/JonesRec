import inspect, tempfile, unittest
from copy import deepcopy
from pathlib import Path
from skein_store import Store
from skein_checkpoints import save_frontier,load_frontier
from u_resume import resume_frontier
from u_laurent_engine import evaluate,VERSION
from u_moment_engine import evaluate as moment
from punctured_fusion import evaluate as punctured
from u_optimized_pipeline import fused_trace
from run_u_versioned import run
from test_parallel_63 import mathematical_result,state_guard
from skein_store import digest


class UnlimitedDefaults(unittest.TestCase):
    def test_defaults(self):
        for function in (evaluate,moment,punctured,fused_trace,run):
            self.assertIsNone(inspect.signature(function).parameters['max_states'].default)

    def test_observations_and_mixed_failure(self):
        first={'measurements':[{'work':'frontier','seconds':1.0,'sha256':'a'}]}
        second={'measurements':[{'work':'frontier','seconds':2.0,'sha256':'a'}]}
        self.assertEqual(mathematical_result(first),mathematical_result(second))
        self.assertTrue(state_guard(RuntimeError('Laurent state guard; complete frontier saved')))
        self.assertTrue(state_guard(RuntimeError('parallel columns failed: item 0 RuntimeError: Laurent state guard; complete frontier saved\nitem 1 RuntimeError: Laurent state guard; complete frontier saved')))
        self.assertFalse(state_guard(RuntimeError('parallel columns failed: item 0 RuntimeError: Laurent state guard; complete frontier saved\nitem 1 ValueError: bad input')))

    def test_resume_requires_exact_diagram(self):
        with tempfile.TemporaryDirectory() as directory:
            source=Store(Path(directory)/'source.sqlite');target=Store(Path(directory)/'target.sqlite')
            old={'edges':[],'loops':[],'factor':[],'order':[0],
                 'design':{'geometry':[], 'implementation':'old'}}
            new=deepcopy(old);new['design']['implementation']='new'
            source.put('compilation','diagram',0,old)
            source.put('source','input',0,{'compilation':'compilation','modular':False})
            source.put('source','coefficient_domain',0,{'diagram':digest(old),'prime':None,'engine':VERSION})
            states={():{(0,0,0,0):2}}
            save_frontier(source,'source',1,1,states)
            self.assertEqual(resume_frontier(source,'source',target,'target',new),1)
            self.assertEqual(load_frontier(target,'target',target.get('target','laurent_frontier',1)),states)
            resume_frontier(source,'source',target,'target',new)
            damaged=deepcopy(new);damaged['order']=[1]
            with self.assertRaises(ValueError):resume_frontier(source,'source',target,'bad',damaged)
            self.assertFalse(target.slots('bad','laurent_frontier'))

if __name__=='__main__':unittest.main()
