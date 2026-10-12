"""Exact Sage regression for all process stages, using actual 5_2 geometry."""
import json,tempfile
from pathlib import Path
from parallel_backend import parallel
from skein_store import Store,digest
from u_optimized_pipeline import curve_for,laurent_columns,moment_columns
from u_moment_engine import compile_curve,evaluate as moment
from u_laurent_engine import compile_diagram,evaluate,encode
from u_laurent_crt import reconstruct
from le_geometry import as_curve
from k811_longitude_first_jet import basis
from annihilation_trace import ForwardTrace
from annihilation_inputs import load
from trefoil_pipeline import ROOT

def run():
    with tempfile.TemporaryDirectory() as d:
        store=Store(Path(d)/'work.sqlite')
        points=curve_for(7,5,'U')
        reference,tasks=laurent_columns(points,3,store,r3=200,beam=50)
        with parallel(2,['columns']):
            actual,again=laurent_columns(points,3,store,r3=200,beam=50)
        assert actual==reference and again==tasks
        # Fresh contractions, then exact persisted guard/resume in processes.
        spec,_=compile_diagram([as_curve(points)]+basis(3),r3=200,beam=50)
        sequential,_=evaluate(spec)
        with parallel(2,['frontier']):
            try:evaluate(spec,store,'guarded',max_states=20,checkpoint_every=1)
            except RuntimeError:pass
            resumed,_=evaluate(spec,store,'guarded',max_states=100000)
            integer,_=reconstruct(spec,store,'compiled')
        assert sequential==resumed==integer
        with parallel(2,['primes']):
            integer,_=reconstruct(spec,Store(Path(d)/'crt.sqlite'),'compiled')
        assert integer==sequential
        diagram,_=compile_curve(points)
        forward,_=moment(diagram,2,1,method='forward')
        with parallel(2,['bilinear']):
            pivotal,_=moment(diagram,2,1,store,'moment',method='bilinear')
        assert forward==pivotal
        # Same coefficient field and actual 5_2 inverse-Habiro trace, compare
        # semilinear matrix updates coordinatewise and sequentially.
        receipts=list((ROOT/'aj/data').glob('stored_A_5_2_geometric_*.json'))
        trace=json.loads(receipts[0].read_text())['design']['trace']
        S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
        row=S.T.row(0)
        expected=row.apply_map(S.shift)*S.T
        with parallel(2,['ore-updates']):assert S.advance(row)==expected
    print('PASS 5_2: cached columns, exact frontier guard/resume, symbolic CRT, pivotal halves, semilinear coordinates')

if __name__=='__main__':run()
