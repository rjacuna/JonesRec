"""Fresh-checkpoint U/V benchmark against the production timings in NOTES.md.

Geometry and exact slide polynomials are the same archived inputs as those
timings. Preparation and Sage startup are excluded, as in the old benchmark.
No reference matrix is supplied to the reconstruction algorithm.
"""
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import sys
import time

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'twobridge/symbolic_fusion_runtime'),str(ROOT/'twobridge'),str(ROOT)]
from run import execute
from quantum_longitude import K
from sage.all import matrix

SOURCES={
    '3_1':'out/peripheral_cutouts_benchmark/enhanced.json',
    '4_1':'out/peripheral_cutouts_benchmark_4_1/enhanced.json',
    '5_1':'out/peripheral_cutouts_through_6_2/5_1/enhanced.json',
    '5_2':'out/peripheral_cutouts_through_6_2/5_2/enhanced.json',
}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--knots',nargs='+',choices=SOURCES,default=list(SOURCES))
    parser.add_argument('--out',type=Path,default=ROOT/'out/single_tree_insertions_20261029/benchmark')
    parser.add_argument('--historical-comparison',type=Path,required=True,help='Archived timings for the whole-halves and isolated-meridian runs.')
    parser.add_argument('--trials',type=int,default=1)
    parser.add_argument('--backend',choices=('resident','central'),default='resident')
    parser.add_argument('--legacy',action='store_true',help='Use the former separate-frontier algorithm as a matched control.')
    args=parser.parse_args()
    if args.trials<1:parser.error('--trials must be positive')
    args.out.mkdir(parents=True,exist_ok=True)
    historical=json.loads(args.historical_comparison.read_text())
    prior=json.loads((ROOT/'out/algebraic_meridian_20261029/results.json').read_text())
    references={row['knot']:row['reference']['path'] for row in prior['records']}
    records=[]
    for name in args.knots:
        raw=(ROOT/SOURCES[name]).read_bytes()
        design=json.loads(raw)
        assert 'saved_slides' in design, 'Benchmark must exclude slide recomputation.'
        target=args.out/(name+'_design.json')
        target.write_bytes(raw)
        for trial in range(args.trials):
            run=args.out/name/('trial-'+str(trial+1))
            if run.exists():raise FileExistsError('Fresh-checkpoint benchmark requires a new directory: '+str(run))
            start=time.monotonic()
            values,receipt=execute(target,run,workers=1,backend=args.backend,half_first=True,
                task_cache=False,reuse_prefixes=True,reserve=0,interval=60,
                algebraic_insertions=not args.legacy)
            seconds=time.monotonic()-start
            # Read independent U,V only after both matrices have been constructed.
            reference=Path(references[name]);expected=json.loads(reference.read_text())['matrix_source']
            equality={side:values[side]==matrix(K,expected[side]) for side in ('U','V')}
            record={'knot':name,'trial':trial+1,'seconds':seconds,'peak_states':receipt['peak_fusion_states'],
                'exact_U_V':equality,'entries_checked':2*design['rank']**2,
                'design_source':SOURCES[name],'design_sha256':hashlib.sha256(raw).hexdigest(),
                'reference':str(reference),'reference_sha256':hashlib.sha256(reference.read_bytes()).hexdigest(),
                'execution':receipt['execution'],'receipt':str(run/'results/result.json'),
                'matrices':{side:[[str(v) for v in row] for row in values[side].rows()] for side in ('U','V')}}
            records.append(record)
            summary={'all_passed':all(all(r['exact_U_V'].values()) for r in records),
                'scope':'One worker, fresh checkpoints, archived geometry and slides, excludes preparation and Sage startup.',
                'legacy_control':args.legacy,'records':records,'comparisons':[]}
            for completed in dict.fromkeys(r['knot'] for r in records):
                rows=[r for r in records if r['knot']==completed]
                old={r['strategy']:r['evaluation_seconds'] for r in historical if r['knot']==completed}
                median=statistics.median(r['seconds'] for r in rows)
                summary['comparisons'].append({'knot':completed,'median_seconds':median,'trials':len(rows),
                    'historical_isolated_seconds':old['isolated-meridian'],
                    'historical_best_seconds':min(old.values()),
                    'speedup_vs_isolated':old['isolated-meridian']/median,
                    'speedup_vs_best':min(old.values())/median,
                    'peak_states':max(r['peak_states'] for r in rows)})
            (args.out/'results.json').write_text(json.dumps(summary,indent=2)+'\n')
            print('BENCHMARK',json.dumps({k:record[k] for k in ('knot','trial','seconds','peak_states','exact_U_V')}),flush=True)
            if not all(equality.values()):raise AssertionError('Exact matrix mismatch for '+name)


if __name__=='__main__':main()
