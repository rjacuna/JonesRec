"""Exact reconstruction check for all prime knots through five crossings.

Run with sage -python twobridge/check_algebraic_meridian.py.
The constructor receives only the shared word, its framing, and slide rows.
Stored U,V matrices are read only afterward, by the comparison harness.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from jonesrec._receipts import DEFAULTS
from production_geometry import ProductionGeometry
from peripheral_cutouts import cached_family,compile_family
from algebraic_peripheral import reconstruct
from quantum_longitude import K
from sage.all import matrix


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--knots',nargs='+',default=['3_1','4_1','5_1','5_2'])
    parser.add_argument('--out',type=Path,default=ROOT/'out/algebraic_meridian_20261029')
    parser.add_argument('--raw',action='store_true',help='Skip verified greedy simplification of shared pieces.')
    parser.add_argument('--verify-local',action='store_true',help='Also compare the diagonal insertion with the original two crossings.')
    args=parser.parse_args();args.out.mkdir(parents=True,exist_ok=True)
    records=[]
    for name in args.knots:
        started=time.monotonic();reference=ROOT/DEFAULTS[name]
        # Supply no U/V coefficient to the reconstruction function.
        inputs=json.loads(reference.read_text())
        geometry=inputs['design']['geometry'];slide_rows=inputs['matrix_source']['slide_rows']
        del inputs
        print(json.dumps({'knot':name,'phase':'prepare','presentation':geometry['presentation']}),flush=True)
        source=ProductionGeometry.construct(*geometry['presentation'])
        design=(compile_family(source) if args.raw else
            cached_family(source,max_states=1,max_extra_crossings=0,pickup=False))
        (args.out/(name+'_design.json')).write_text(json.dumps(design,indent=2,default=str)+'\n')
        def progress(event):print(json.dumps(dict(knot=name,**event)),flush=True)
        rebuilt,moments,weights,stats=reconstruct(design,slide_rows,verify_local=args.verify_local,progress=progress)
        expected=json.loads(reference.read_text())['matrix_source']
        results={side:rebuilt[side]==matrix(K,expected[side]) for side in ('U','V')}
        record={'knot':name,'presentation':geometry['presentation'],'rank':design['rank'],
            'exact_matrix_equality':results,'entries_checked':2*design['rank']**2,
            'meridian_is_not_alpha_times_U':rebuilt['V']!=K.gen(1)*rebuilt['U'],
            'matrices':{side:[[str(c) for c in row] for row in rebuilt[side].rows()] for side in ('U','V')},
            'statistics':stats,'seconds':time.monotonic()-started,
            'reference':{'path':str(reference),'sha256':hashlib.sha256(reference.read_bytes()).hexdigest()},
            'notation':{'x':'alpha','y':'gamma'},
            'comparison':'Exact rational-function equality, not numerical sampling.'}
        (args.out/(name+'_result.json')).write_text(json.dumps(record,indent=2)+'\n')
        records.append(record)
        summary={'all_passed':all(all(r['exact_matrix_equality'].values()) for r in records),
                 'records':records}
        (args.out/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
        print(json.dumps({'knot':name,'phase':'comparison','matches':results,'seconds':record['seconds']}),flush=True)
        if not all(results.values()):raise AssertionError('Exact U/V mismatch for '+name)
    print('PASS all requested U/V matrices reconstructed exactly.',flush=True)


if __name__=='__main__':main()
