"""Paired standalone timing; background family workers are kept running."""
import argparse,json,resource,subprocess,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from run import inputs
p=argparse.ArgumentParser();p.add_argument('--method',choices=['scalar','packed']);p.add_argument('--power',type=int,default=2);p.add_argument('--tag',default='');args=p.parse_args()
if args.method:
    row=next(r for r in inputs() if r['diagram']=='left' and r['core_power']==args.power)
    if args.method=='scalar':from shared_polynomial_burden import audit
    else:from packed_polynomial_burden import audit
    t=time.monotonic();poly,stats=audit(row['selected_spec']);elapsed=time.monotonic()-t
    from structural_burden import U
    import hashlib
    print(json.dumps({'method':args.method,'power':args.power,'seconds':elapsed,
          'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform=='darwin' else 1024),
          'polynomial_sha256':hashlib.sha256(json.dumps(U.encode(poly)).encode()).hexdigest()}),flush=True)
else:
    results=[]
    for trial in range(3):
        for method in (['scalar','packed'] if trial%2==0 else ['packed','scalar']):
            output=subprocess.check_output([sys.executable,__file__,'--method',method,'--power',str(args.power)],text=True)
            row=json.loads(output);row['trial']=trial;results.append(row)
            print(json.dumps(row),flush=True)
    assert len({r['polynomial_sha256'] for r in results})==1
    suffix=('_'+args.tag) if args.tag else ''
    target=Path(__file__).resolve().parent/f'benchmark_left_{args.power}{suffix}.json'
    with target.open('x') as out:json.dump({'records':results,'family_workers_running':True},out,indent=2)
