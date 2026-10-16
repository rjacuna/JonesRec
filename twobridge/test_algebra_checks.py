"""Production algebra gates stay exact under coarse parallel execution."""
import copy,gzip,json,runpy,tempfile,unittest
from pathlib import Path
from parallel_backend import parallel,ordered_map
from skein_store import Store

ROOT=Path(__file__).resolve().parents[1]

class AlgebraChecks(unittest.TestCase):
    def test_sage_matrix_survives_spilled_transport(self):
        from quantum_longitude import FM,tm,M
        from sage.all import matrix
        values=[matrix(FM,[[tm**i/(M+1),M**i]]) for i in range(1,4)]
        with parallel(2,inline_result_bytes=32):
            actual=ordered_map('exact-checks',lambda i:values[i],range(3))
        self.assertEqual(actual,values)

    def test_parallel_exact_check_and_altered_operator(self):
        engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
        data=json.loads(gzip.decompress((ROOT/'research/cloud_benchmark_20261016/frozen_inputs.json.gz').read_bytes()))
        f=next(row for row in data['families'] if row['knot']=='4_1')
        source={k:f['reference_matrices'][k] for k in ('U','V')}
        before=copy.deepcopy(source);answers=[]
        with tempfile.TemporaryDirectory() as directory:
            for workers in (1,2):
                with parallel(workers,['exact-checks']):
                    E,cal=engine['forward'](source,'4_1',dict(f['honest_J2']),f['geometry'],f['handedness'])
                    checked=engine['check'](E,f['operator'],Store(Path(directory)/f'{workers}.sqlite'),'test')
                    answers.append((E,cal,checked))
            self.assertEqual(answers[0],answers[1])
            self.assertEqual(source,before)
            bad=copy.deepcopy(f['operator'])
            bad['coefficients'].append([0,0,0,1])
            with self.assertRaises(ValueError):
                engine['check'](answers[0][0],bad,Store(Path(directory)/'bad.sqlite'),'bad')

if __name__=='__main__':unittest.main()
