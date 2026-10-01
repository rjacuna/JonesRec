"""Untrusted modular scouting for bounded operator spaces.

Generic core takes exact modular sequence values. The optional knot CLI reuses
JonesRec's fast Habiro transform and recurrence extension UNDER the current
explicit input-annihilation assumption. No specialization is promoted to a
symbolic factor or a minimality theorem.
"""
from sage.all import GF, matrix, is_prime
import time


def scout(values, e_order, q_degree, q_sample, prime, windows=None):
    if not is_prime(prime) or q_sample % prime == 0:
        raise ValueError('prime and nonzero q specialization required')
    if e_order<0 or q_degree<0:
        raise ValueError('nonnegative rectangle bounds required')
    if windows is None: windows=range(len(values)-e_order)
    windows=list(windows)
    if any(n<0 or n+e_order>=len(values) for n in windows):
        raise ValueError('insufficient modular sequence values')
    cells=[(b,j) for b in range(e_order+1) for j in range(q_degree+1)]
    rows=[]
    for n in windows:
        powers=[pow(q_sample,j*n,prime) for j in range(q_degree+1)]
        rows.append([(int(values[n+b])*powers[j])%prime for b,j in cells])
    t=time.perf_counter()
    M=matrix(GF(prime),len(rows),len(cells),sum(rows,[]))
    kernel=M.right_kernel()
    return dict(scope='modular discovery only',q_sample=int(q_sample),prime=int(prime),
                e_order=e_order,q_degree=q_degree,windows=len(windows),columns=len(cells),
                kernel_dimension=int(kernel.dimension()),seconds=time.perf_counter()-t,
                cells=cells,kernel_basis=[[int(x) for x in v] for v in kernel.basis()])


def main(argv=None):
    import argparse,json
    from pathlib import Path
    import numpy as np
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('knot')
    ap.add_argument('--E-order',type=int,required=True)
    ap.add_argument('--Q-degrees',default='40,44')
    ap.add_argument('--q',type=int,default=2)
    ap.add_argument('--prime',type=int,default=1073754191)
    ap.add_argument('--terms',type=int,default=600)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args(argv)
    from qholo import load_J,eval_laurent,habiro_C_at,extend_C_at,load_recC
    t=time.perf_counter()
    J,_=load_J(args.knot)
    qs=np.array([args.q],dtype=np.int64)
    C=habiro_C_at(eval_laurent(J,qs,args.prime),qs,args.prime)
    initial=len(C)
    if args.terms>initial:
        C=extend_C_at(C,load_recC(args.knot),qs,args.prime,args.terms-1)
    else:C=C[:args.terms]
    preparation=time.perf_counter()-t
    reports=[]
    for D in map(int,args.Q_degrees.split(',')):
        report=scout(C[:,0],args.E_order,D,args.q,args.prime)
        reports.append(report)
        print(json.dumps({k:v for k,v in report.items() if k not in ('cells','kernel_basis')}),flush=True)
    result=dict(knot=args.knot,sequence='C(k)',indexing='Q C(k)=q^k C(k)',
                scope='modular discovery; extension assumes the stored Hhat annihilates C at all indices',
                honest_terms=initial,extended_terms=len(C),preparation_seconds=preparation,reports=reports)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result))

if __name__=='__main__':main()
