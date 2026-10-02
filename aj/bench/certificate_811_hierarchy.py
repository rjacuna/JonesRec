"""Triangular fixed-Ahat search, beginning with its scalar coordinate.

The sixteen coordinates are the binary tensor order of [Z, top] at four
actual source vertices.  Upper triangular transports make coordinate s
depend only on flux coordinates <=s.  This file does not assume a scalar
solution extends to the full network.  Bounded modular failures do not
prove nonexistence; successful modular collocation still needs symbolic
reconstruction, exact replay, regularization, and all boundary proofs.
"""
import argparse
import hashlib
import json
from math import prod
from pathlib import Path
import random
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix,vector,save
from certificate_811_local import OUT
from certificate_811_fixed_probe import weak_compositions
from pretty import load as load_operator


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--degree',type=int,default=2)
    ap.add_argument('--colors',type=int,default=14)
    ap.add_argument('--pole-power',type=int,default=2)
    ap.add_argument('--cross-poles',action='store_true')
    ap.add_argument('--reference',choices=['current','highest'],default='current')
    ap.add_argument('--operator-space',action='store_true',
                    help='derive the scalar telescoper projection as well as retaining the fixed target')
    ap.add_argument('--replay-points',type=int,default=100)
    ap.add_argument('--prime',type=int,default=1000003)
    ap.add_argument('--v',type=int,default=2)
    ap.add_argument('--N',type=int,default=3)
    ap.add_argument('--seed',type=int,default=81120261004)
    args=ap.parse_args();start=time.perf_counter()
    r=load(str(OUT/'network_flat_state.sobj'))
    F=GF(args.prime);v=F(args.v);N=F(args.N)
    op,_=load_operator('8_11','A');order=max(b for b,j,e in op)
    if args.colors<order+1:raise ValueError('basis must retain every target color')
    q=v**(-2);Q=N**(-2);a=[F(0)]*(order+1)
    qp={e:q**e for b,j,e in op};Qp={j:Q**j for b,j,e in op}
    for (b,j,e),c in op.items():a[b]+=c*qp[e]*Qp[j]
    if not any(a):raise ValueError('fixed operator specialized to zero')
    def compiled(f):return f.numerator().change_ring(F),f.denominator().change_ring(F)
    def value(f,xs):return f[0](*xs)/f[1](*xs)
    rn=compiled(r['scalar_color_ratio'])
    diagonal=[compiled(rho*M[0,0]) for rho,M in
              zip(r['scalar_index_ratios'],r['transports'][:3])]
    # Record the exact source-derived scalar connection without expanding
    # the 457100-term fixed operator or changing its target.
    for M in r['transports']:
        if any(M[i,j] for i in range(M.nrows()) for j in range(i)):
            raise ArithmeticError('transport lost triangularity')
    powers=[tuple(2*e for e in es) for d in range(args.degree+1)
            for es in weak_compositions(d,3)]
    unknowns=3*args.colors*len(powers)
    def relatives(xs):
        result=[F(1)];moved=list(xs)
        for i in range(args.colors-1):
            result.append(result[-1]*value(rn,moved));moved[1]*=v
        if args.reference=='highest':result=[x/result[order] for x in result]
        return result
    def direction_pole(xs,axis):
        out=xs[axis+2]**args.pole_power
        if args.cross_poles:
            if axis in [0,1]:out*=xs[2]**2*xs[3]**2-1
            if axis in [1,2]:out*=xs[3]**2*xs[4]**2-1
        return out
    def equation(xs):
        relative=relatives(xs);t=sum(c*f for c,f in zip(a,relative))
        monomials=[prod((X**e for X,e in zip(xs[2:],es)),start=F(1)) for es in powers]
        result=[]
        for axis in range(3):
            moved=list(xs);moved[axis+2]*=v
            moved_relative=relatives(moved)
            # Highest-color reference uses the diagonal connection at n+r.
            connection=list(xs)
            if args.reference=='highest':connection[1]*=v**order
            mult=value(diagonal[axis],connection)
            pole=direction_pole(xs,axis);shifted_pole=direction_pole(moved,axis)
            for rel,mrel in zip(relative,moved_relative):
                for m,es in zip(monomials,powers):
                    result.append(m*(mult*v**es[axis]*mrel/shifted_pole-rel/pole))
        return result,t,relative[:order+1]
    rng=random.Random(args.seed);rows=[];rhs=[];relative_rows=[];points=[];skipped=0
    print(json.dumps(dict(phase='scalar_prepared',unknowns=unknowns,source_dimension=16,
                          fixed_order=order,seconds=time.perf_counter()-start)),flush=True)
    while len(rows)<unknowns+16:
        xs=[v,N]+[F(rng.randrange(2,args.prime-1)) for _ in range(3)]
        try:row,t,relative=equation(xs)
        except (ZeroDivisionError,ValueError):skipped+=1;continue
        rows.append(row);rhs.append(t);relative_rows.append(relative)
        points.append(list(map(int,xs[2:])))
    A=matrix(F,rows);b=vector(F,rhs)
    rank=int(A.rank());augmented=int(A.augment(matrix(F,len(b),1,list(b))).rank())
    report=dict(knot='8_11',component=0,state_dimension=16,
                component_order='binary tensor coordinates [Z,top], last vertex fastest',
                fixed_stored_Ahat_order=order,operator_terms=len(op),
                target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
                triangular_identity='t_s=sum_i rho_i*sum_{j<=s} shift_i(B_ij)*M_i[j,s]-B_is',
                scalar_target='sum_r a_r*scalar_relative_color_r',
                degree_in_squared_edge_coordinates=args.degree,color_basis_count=args.colors,
                reference=args.reference,pole_power=args.pole_power,cross_poles=args.cross_poles,
                prime=args.prime,parameters=dict(v=args.v,N=args.N),seed=args.seed,
                matrix_shape=list(map(int,A.dimensions())),rank=rank,augmented_rank=augmented,
                homogeneous_dimension=unknowns-rank,consistent=rank==augmented,
                skipped_poles=skipped,point_coordinates=points,
                symbolic_certificate_found=False,global_flux_found=False,
                generic_nonexistence_certified=False,boundaries_certified=False,ann_all_proved=False)
    stem=f'hierarchy_scalar_{args.reference}_pole{args.pole_power}_cross{int(args.cross_poles)}_colors{args.colors}_degree{args.degree}'
    if args.operator_space:
        T=matrix(F,relative_rows)
        E=A.augment(T).echelon_form()
        constraints=matrix(F,[list(row[unknowns:]) for row in E.rows()
                              if not any(row[:unknowns]) and any(row[unknowns:])])
        if not constraints.nrows():constraints=matrix(F,0,order+1)
        operator_space=constraints.right_kernel().basis()
        report['scalar_operator_space_dimension']=len(operator_space)
        if operator_space:
            # Basis rows can all have order13 even when a combination
            # cancels that coordinate. Determine minimal order through
            # the projection constraints, not the returned basis rows.
            for scalar_order in range(order+1):
                short=constraints[:,:scalar_order+1].right_kernel()
                if short.dimension():
                    candidate=vector(F,list(short.basis()[0])+[F(0)]*(order-scalar_order))
                    break
            candidate=candidate/candidate[scalar_order]
            flux=A.solve_right(T*candidate)
            if A*flux!=T*candidate:raise ArithmeticError('scalar telescoper collocation failed')
            fresh=0
            for _ in range(args.replay_points):
                xs=[v,N]+[F(rng.randrange(2,args.prime-1)) for _ in range(3)]
                try:row,_,relative=equation(xs)
                except (ZeroDivisionError,ValueError):continue
                if vector(F,row)*flux!=vector(F,relative)*candidate:
                    raise ArithmeticError('scalar telescoper failed fresh modular replay')
                fresh+=1
            report['smallest_scalar_operator_in_basis']=scalar_order
            report['scalar_operator_coefficients_mod_prime']=list(map(int,candidate))
            report['scalar_operator_fresh_replays']=fresh
            save(dict(coefficients=candidate,flux=flux,powers=powers,
                      operator_space=operator_space,operator_constraints=constraints,report=report),
                 str(OUT/(stem+'_operator.sobj')))
    if rank==augmented:
        solution=A.solve_right(b);assert A*solution==b
        # These nullspace directions must remain available to the higher
        # forcing equations; choosing a scalar particular solution alone
        # is not a complete triangular solve.
        kernel=A.right_kernel().basis()
        checks=0
        for _ in range(args.replay_points):
            xs=[v,N]+[F(rng.randrange(2,args.prime-1)) for _ in range(3)]
            try:row,t,_=equation(xs)
            except (ZeroDivisionError,ValueError):continue
            if vector(F,row)*solution!=t:raise ArithmeticError('scalar candidate failed fresh points')
            if any(vector(F,row)*w for w in kernel):raise ArithmeticError('homogeneous candidate failed fresh points')
            checks+=1
        save(dict(solution=solution,kernel=kernel,powers=powers,diagonal_ratios=[
                 rho*M[0,0] for rho,M in zip(r['scalar_index_ratios'],r['transports'][:3])],
                 source_color_ratio=r['scalar_color_ratio'],report=report),str(OUT/(stem+'.sobj')))
        report['independent_modular_replays']=checks
        report['candidate_coefficients_mod_prime']=list(map(int,solution))
    report['seconds']=time.perf_counter()-start
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:x for k,x in report.items() if k not in
                      ['point_coordinates','candidate_coefficients_mod_prime']}),flush=True)


if __name__=='__main__':main()
