"""Fixed stored-Ahat flux diagnostics on the actual sixteen-state network.

No dense multivariate polynomial target is expanded. Exact finite-field
collocation is a bounded search diagnostic; consistency is not acceptance
without symbolic reconstruction and exact independent substitution.
"""
import argparse
import hashlib
import json
from math import ceil,prod
from pathlib import Path
import random
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,matrix,vector,load
from pretty import load as load_operator
from certificate_811_local import OUT
from certificate_811_fixed_probe import weak_compositions


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--degree',type=int,default=0)
    ap.add_argument('--basis',choices=['plain','color','component'],default='plain',
                    help='color uses source-derived shifted readouts instead of uniform expanded numerators')
    ap.add_argument('--pole-power',type=int,default=0,
                    help='extra Laurent pole in the flux direction; color basis only')
    ap.add_argument('--cross-poles',action='store_true',
                    help='include backward orbit poles from adjacent vertex transport determinants')
    ap.add_argument('--prime',type=int,default=1000003)
    ap.add_argument('--v',type=int,default=2)
    ap.add_argument('--N',type=int,default=3)
    ap.add_argument('--seed',type=int,default=81120261003)
    args=ap.parse_args();start=time.perf_counter()
    r=load(str(OUT/'network_flat_state.sobj'));F=GF(args.prime);v=F(args.v);N=F(args.N)
    op,_=load_operator('8_11','A');order=max(b for b,j,e in op)
    q=v**(-2);Q=N**(-2)
    qp={e:q**e for b,j,e in op};Qp={j:Q**j for b,j,e in op}
    a=[F(0)]*(order+1)
    for (b,j,e),c in op.items():a[b]+=c*qp[e]*Qp[j]
    if not any(a):raise ValueError('fixed operator vanished under specialization')
    def compile_matrix(M):
        return [[(x.numerator().change_ring(F),x.denominator().change_ring(F)) for x in row]
                for row in M.rows()]
    def compiled(f):return f.numerator().change_ring(F),f.denominator().change_ring(F)
    def value(f,xs):return f[0](*xs)/f[1](*xs)
    def eval_matrix(M,xs):return matrix(F,[[value(f,xs) for f in row] for row in M])
    vertices=[[compile_matrix(M) for M in vertex] for vertex in r['vertex_transports']]
    index=[compile_matrix(M) for M in r['transports'][:3]]
    rn=compiled(r['scalar_color_ratio']);rho=list(map(compiled,r['scalar_index_ratios']))
    powers=[tuple(2*e for e in es) for d in range(args.degree+1) for es in weak_compositions(d,3)]
    components=[(i,s) for i in range(16) for s in range(16) if i or s==0]
    unknowns=(3*len(components) if args.basis=='component' else 48)*len(powers)
    print(json.dumps(dict(phase='prepared',dimension=16,order=order,unknowns=unknowns,
                          seconds=time.perf_counter()-start)),flush=True)
    def readouts(xs,count):
        P=[matrix.identity(F,2) for _ in range(4)]
        result=[];relative=F(1);moved=list(xs)
        for i in range(count):
            readout=vector(F,[1])
            for M in P:readout=vector(F,[x*y for x in readout for y in M.row(0)])
            result.append(relative*readout)
            if i+1<count:
                # Source columns compose in reverse chronological order.
                P=[eval_matrix(M[-1],moved)*previous for M,previous in zip(vertices,P)]
                relative*=value(rn,moved)
                moved[1]*=v
        return result
    def denominator(xs):
        n=xs[1];out=F(1)
        for V in xs[2:]:
            out*=V**2
            for j in range(1,order+2):
                out*=(V**2-v**(2*j)*n**2)**2*(v**(2*j)*n**2*V**2-1)
        return out
    def direction_pole(xs,axis):
        out=xs[axis+2]**args.pole_power
        if args.cross_poles:
            if axis in [0,1]:out*=xs[2]**2*xs[3]**2-1
            if axis in [1,2]:out*=xs[3]**2*xs[4]**2-1
        return out
    rng=random.Random(args.seed);rows=[];rhs=[];points=[];skipped=0;readout_rank=None
    samples=ceil(unknowns/16)+4
    while len(points)<samples:
        xs=[v,N]+[F(rng.randrange(2,args.prime-1)) for _ in range(3)]
        try:
            source_rows=readouts(xs,16 if args.basis!='plain' else order+1)
            if readout_rank is None:readout_rank=int(matrix(F,source_rows).rank())
            t=sum((coefficient*row for coefficient,row in zip(a,source_rows)),vector(F,16))
            Di=1/denominator(xs) if args.basis=='plain' else F(1)
            monomials=[prod((X**e for X,e in zip(xs[2:],es)),start=F(1)) for es in powers]
            columns=[]
            for axis in range(3):
                moved=list(xs);moved[axis+2]*=v
                multiplier=value(rho[axis],xs)
                if args.basis=='plain':multiplier/=denominator(moved)
                M=eval_matrix(index[axis],xs)
                moved_rows=readouts(moved,16) if args.basis!='plain' else None
                indexed_basis=components if args.basis=='component' else [(None,s) for s in range(16)]
                for color,coordinate in indexed_basis:
                    for m,es in zip(monomials,powers):
                        if args.basis=='plain':
                            col=multiplier*m*v**es[axis]*M.row(coordinate)
                            col[coordinate]-=m*Di
                        elif args.basis=='color':
                            pole=direction_pole(xs,axis);shifted_pole=direction_pole(moved,axis)
                            col=(multiplier*m*v**es[axis]*(moved_rows[coordinate]*M)/
                                 shifted_pole-m*source_rows[coordinate]/pole)
                        else:
                            pole=direction_pole(xs,axis);shifted_pole=direction_pole(moved,axis)
                            col=multiplier*m*v**es[axis]*moved_rows[color][coordinate]*M.row(coordinate)/shifted_pole
                            col[coordinate]-=m*source_rows[color][coordinate]/pole
                        columns.append(col)
        except (ZeroDivisionError,ValueError):
            skipped+=1;continue
        block=matrix(F,columns).transpose()
        rows+=block.rows();rhs+=list(t);points.append(list(map(int,xs[2:])))
    A=matrix(F,rows);b=vector(F,rhs)
    rank=A.rank();augmented=A.augment(matrix(F,len(b),1,list(b))).rank()
    report=dict(knot='8_11',state_dimension=16,source_edge_variables=['k1','k2','k3'],
                fixed_stored_Ahat_order=order,operator_terms=len(op),
                target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
                degree_in_squared_edge_coordinates=args.degree,prime=args.prime,
                parameters=dict(v=args.v,N=args.N),seed=args.seed,
                flux_basis=args.basis,
                extra_flux_direction_pole_power=args.pole_power,
                cross_vertex_poles=args.cross_poles,
                denominator_strategy=('prod_i Vi^2 prod_j=1..14 (Vi^2-v^(2j)N^2)^2 '
                                     '(v^(2j)N^2Vi^2-1)' if args.basis=='plain' else
                                     'source-derived color shifts0..15; no extra denominator'),
                matrix_shape=list(map(int,A.dimensions())),rank=int(rank),augmented_rank=int(augmented),
                color_readout_rank_at_first_sample=readout_rank,
                consistent=rank==augmented,skipped_poles=skipped,point_coordinates=points,
                symbolic_certificate_found=False,generic_nonexistence_certified=False,
                boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    if rank==augmented:
        solution=A.solve_right(b)
        if A*solution!=b:raise ArithmeticError('candidate collocation solution failed replay')
        report['candidate_coefficients_mod_prime']=list(map(int,solution))
    path=OUT/f'state_probe_{args.basis}_pole{args.pole_power}_cross{int(args.cross_poles)}_degree{args.degree}_seed{args.seed}.json'
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:x for k,x in report.items() if k!='point_coordinates'}),flush=True)


if __name__=='__main__':main()
