"""Preferred local symbolic U/V entry point; never starts AWS or Hhat."""
import argparse,json,os
from pathlib import Path
from run import execute

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--design',required=True);parser.add_argument('--out',required=True)
    parser.add_argument('--workers',type=int)
    parser.add_argument('--backend',choices=('resident','central'),default='resident',help='worker-owned frontiers (default), or the previous central evaluator')
    parser.add_argument('--reserve-gib',type=float,default=2)
    parser.add_argument('--memory-gib',type=float)
    parser.add_argument('--checkpoint-seconds',type=float,default=480)
    parser.add_argument('--half-first',action='store_true')
    parser.add_argument('--algebraic-meridian',action='store_true',help='Apply the meridional full twist in fusion coordinates.')
    parser.add_argument('--through',choices=('U','V'),default='V')
    args=parser.parse_args();design=json.loads(Path(args.design).read_text())
    workers=args.workers if args.workers is not None else (1 if design['rank']<=5 else min(2,os.cpu_count() or 1))
    if workers<1:parser.error('--workers must be positive')
    return execute(args.design,args.out,workers=workers,threshold=128,
        interval=args.checkpoint_seconds,reserve=int(args.reserve_gib*2**30),
        ceiling=None if args.memory_gib is None else int(args.memory_gib*2**30),
        half_first=args.half_first,task_cache=False,transport='native',
        parallel_stage='fuse',reuse_prefixes=True,through=args.through,backend=args.backend,
        algebraic_insertions='separate' if args.algebraic_meridian else False)

if __name__=='__main__':main()
