"""python -m minimality (launches the installed Sage Python arithmetic runtime)."""
import argparse
import importlib.util
import json
import os
import sys
from pathlib import Path


def main():
    if importlib.util.find_spec('sage') is None:
        os.execvp('sage',['sage','-python','-m','minimality',*sys.argv[1:]])
    if len(sys.argv)>1 and sys.argv[1]=='serial':
        from .serial import main as serial_main
        return serial_main(sys.argv[2:])
    from .storage import ROOT,Store,digest,canonical
    from .inputs import DEFAULTS,receipt,replay,honest_values,assumed_input,conditional_result
    from .pipeline import run
    from .qhyper import QHyper
    from .algebra import encode_op,decode_op,verify_universal
    ap=argparse.ArgumentParser(description=__doc__)
    sub=ap.add_subparsers(dest='command',required=True)
    for name in ('certify','verify'):
        p=sub.add_parser(name)
        p.add_argument('inputs',nargs='+',help='small-knot names / receipt paths, or minimality certificate paths')
        p.add_argument('--db',default=str(ROOT/'out/minimality/certificates.sqlite'))
        p.add_argument('--package');p.add_argument('--kernel');p.add_argument('--timeout',type=float,default=None,
            help='explicit bounded diagnostic; a timeout never proves exclusion')
        p.add_argument('--max-degree',type=int,default=None)
        p.add_argument('--backend',choices=('auto','qhyper','ore-specialized'),default='auto')
        p.add_argument('--q',type=int,choices=(2,3,5),default=2)
        p.add_argument('--assume-annihilation',action='store_true',help='conditional proof for stored A operators; assume all-index annihilation of J')
    args=ap.parse_args();store=Store(args.db)
    def progress(value):print(json.dumps(value,sort_keys=True),flush=True)
    from contextlib import ExitStack
    with ExitStack() as stack:
        worker=None
        for entry in args.inputs:
            saved=None
            if args.command=='verify':
                saved=json.loads(Path(entry).read_text());path=Path(saved['binding']['receipt'])
            else:path=ROOT/'aj/data'/DEFAULTS[entry] if entry in DEFAULTS else Path(entry)
            if (saved is not None and saved['annihilation'].get('assumed')) or (saved is None and args.assume_annihilation):
                P,binding,ann=assumed_input(path if saved else entry)
            else:
                P,binding,_=receipt(path);ann=replay(path,store)
            values=honest_values(binding['knot'])
            numeric_saved=saved is not None and saved.get('schema')=='minimality-numeric-v1'
            mode=('ore-specialized' if numeric_saved else 'qhyper') if saved else args.backend
            numeric_result=None
            if mode in ('auto','ore-specialized'):
                from .numeric import run as numeric_run
                numeric_result=numeric_run(P,values,ann,binding,saved['backend']['g'] if numeric_saved else args.q,progress)
            if numeric_result is not None and (numeric_result['status']=='minimal' or mode=='ore-specialized'):
                result=numeric_result
            else:
                if worker is None:worker=stack.enter_context(QHyper(args.package,args.kernel,args.timeout))
                provided={r['key']:r['certificate'] for r in saved['reconstructions']} if saved else None
                result=run(P,values,ann,binding,worker,None if saved else store,args.max_degree,progress,provided)
            result=conditional_result(result)
            if not saved:
                task=digest({'schema':result['schema'],'source':result['source'],'binding':binding,'backend':result['backend']})
                store.put(task,'checked_result',digest(result),result)
            if saved:
                # Re-execute both positive algebra and negative qHyper jobs, no cached results.
                if result!=saved:raise ValueError('minimality certificate differs on discovery replay')
                print('VERIFIED',entry,result['status'],flush=True)
            else:
                directory=ROOT/'out/minimality';directory.mkdir(parents=True,exist_ok=True)
                out=directory/(binding['knot']+'_'+digest(result)[:16]+'.json')
                payload=canonical(result)+'\n'
                if out.exists() and out.read_text()!=payload:raise ValueError('immutable export conflict')
                if not out.exists():
                    with out.open('x') as f:f.write(payload)
                print('SAVED',out,result['status'],flush=True)


if __name__=='__main__':main()
