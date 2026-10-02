"""Coupled triangular lifting pilot for actual8_11 coordinates0 and1.

Retain the scalar particular solution plus all898 homogeneous directions.
The next coordinate uses actual color-pulled top states as its basis.
All color/index entries and target coefficients come from the actual16-state
network and stored Ahat. A modular finite-ansatz result is only discovery,
not characteristic-zero acceptance, nonexistence or AnnAll.
"""
import argparse,hashlib,json,random,sys,time
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix,vector
from certificate_811_local import OUT
from pretty import load as load_operator


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--prime',type=int,default=1000003);ap.add_argument('--v',type=int,default=2)
    ap.add_argument('--N',type=int,default=3);ap.add_argument('--fresh',type=int,default=50)
    ap.add_argument('--basis',choices=['top','bare'],default='top')
    args=ap.parse_args();start=time.perf_counter()
    source=load(str(OUT/'network_flat_state.sobj'))
    scalar=load(str(OUT/'hierarchy_scalar_current_pole2_cross1_colors14_degree6.sobj'))
    F=GF(args.prime);v=F(args.v);N=F(args.N)
    if scalar['report']['prime']!=args.prime or scalar['report']['parameters']!=dict(v=args.v,N=args.N):
        raise ValueError('scalar homogeneous artifact belongs to another fiber')
    op,_=load_operator('8_11','A');q=v**(-2);Q=N**(-2);a=[F(0)]*14
    qp={e:q**e for b,j,e in op};Qp={j:Q**j for b,j,e in op}
    for (b,j,e),z in op.items():a[b]+=z*qp[e]*Qp[j]
    def compiled(f):return f.numerator().change_ring(F),f.denominator().change_ring(F)
    def value(f,xs):return f[0](*xs)/f[1](*xs)
    rn=compiled(source['scalar_color_ratio']);Mn=source['transports'][3]
    if Mn[0,0]!=1:raise ArithmeticError('unexpected readout color diagonal')
    color01=compiled(Mn[0,1]);color11=compiled(Mn[1,1])
    ratios=source['scalar_index_ratios'];Ms=source['transports'][:3]
    diag0=[compiled(r*M[0,0]) for r,M in zip(ratios,Ms)]
    diag1=[compiled(r*M[1,1]) for r,M in zip(ratios,Ms)]
    cross=[compiled(r*M[0,1]) for r,M in zip(ratios,Ms)]
    if Ms[0][0,1] or Ms[1][0,1]:raise ArithmeticError('coordinate1 should only couple along third edge')
    powers=scalar['powers'];L=len(powers);block=14*L;unknown_next=3*block
    s0=vector(F,scalar['solution']);H0=matrix(F,scalar['kernel']);freedoms=H0.nrows()
    H3=H0[:,2*block:];s3=s0[2*block:]
    unknowns=unknown_next+freedoms;target_rows=unknowns+16
    def relatives(xs):
        h=F(1);diag=F(1);off=F(0);result=[(h,off,diag)];moved=list(xs)
        for r in range(13):
            step=value(color01,moved);stepdiag=value(color11,moved)
            off+=diag*step;diag*=stepdiag;h*=value(rn,moved);moved[1]*=v
            result.append((h,off,diag))
        return result
    def direction_pole(xs,axis):
        out=xs[axis+2]**2
        if axis in [0,1]:out*=xs[2]**2*xs[3]**2-1
        if axis in [1,2]:out*=xs[3]**2*xs[4]**2-1
        return out
    def equations(xs):
        rel=relatives(xs);t1=sum(c*h*off for c,(h,off,d) in zip(a,rel))
        mon=[prod((X**e for X,e in zip(xs[2:],es)),start=F(1)) for es in powers]
        row1=[];cross3=[]
        for axis in range(3):
            moved=list(xs);moved[axis+2]*=v;mrel=relatives(moved)
            d1=value(diag1[axis],xs);p=direction_pole(xs,axis);mp=direction_pole(moved,axis)
            r01=value(cross[axis],xs)
            for (h,off,d),(mh,moff,md) in zip(rel,mrel):
                g=d if args.basis=='top' else F(1);mg=md if args.basis=='top' else F(1)
                for m,es in zip(mon,powers):
                    shifted=m*v**es[axis]
                    row1.append(d1*shifted*mh*mg/mp-m*h*g/p)
                    if axis==2:cross3.append(r01*shifted*mh/mp)
        return row1,cross3,t1
    rng=random.Random(81120261007);rows=[];cross_rows=[];rhs=[];points=[];skipped=0
    print(json.dumps(dict(phase='coupled_component1_prepared',state_dimension=16,
      coordinates=[0,1],scalar_homogeneous_directions=freedoms,next_coordinate_unknowns=unknown_next,
      coupled_unknowns=unknowns,rows=target_rows,basis=args.basis,seconds=time.perf_counter()-start)),flush=True)
    while len(rows)<target_rows:
        xs=[v,N]+[F(rng.randrange(2,args.prime-1)) for _ in range(3)]
        try:row,crossrow,t=equations(xs)
        except (ZeroDivisionError,ValueError):skipped+=1;continue
        rows.append(row);cross_rows.append(crossrow);rhs.append(t-vector(F,crossrow)*s3)
        points.append(list(map(int,xs[2:])))
        if len(rows)%500==0:
            print(json.dumps(dict(phase='coupled_component1_collocation',rows=len(rows),seconds=time.perf_counter()-start)),flush=True)
    A1=matrix(F,rows);C=matrix(F,cross_rows);del rows,cross_rows
    induced=C*H3.transpose();del C
    E=A1.augment(induced);del A1,induced;b=vector(F,rhs)
    print(json.dumps(dict(phase='coupled_component1_matrix',shape=list(E.dimensions()),seconds=time.perf_counter()-start)),flush=True)
    reduced=E.augment(matrix(F,len(b),1,list(b))).echelon_form();pivots=list(reduced.pivots())
    consistent=unknowns not in pivots;rank=len(pivots)-int(not consistent)
    report=dict(knot='8_11',actual_source='4strand plat [2,2,-1,2,2,-1,-1,2]',
      target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
      state_dimension=16,coordinates=[0,1],prime=args.prime,parameters=dict(v=args.v,N=args.N),
      source_basis='scalar bare color ratios; next coordinate actual color-pulled top ratios' if args.basis=='top' else 'both coordinates bare scalar color ratios',
      scalar_homogeneous_directions_retained=freedoms,degree_in_squared_edge_coordinates=6,
      matrix_shape=list(E.dimensions()),rank=rank,augmented_rank=len(pivots),consistent=consistent,
      coupled_homogeneous_dimension=unknowns-rank,skipped_poles=skipped,
      characteristic_zero_proved=False,exact_formal_edge_replay=False,
      full16_state_flux_found=False,generic_nonexistence_proved=False,
      boundaries_certified=False,ann_all_proved=False)
    payload=dict(report=report,powers=powers,points=points,reduced_augmented_matrix=reduced,
                 scalar_particular=s0,scalar_homogeneous_basis=H0)
    if consistent:
        solution=vector(F,unknowns)
        for row,pivot in enumerate(pivots):solution[pivot]=reduced[row,unknowns]
        if E*solution!=b:raise ArithmeticError('coupled solution fails original matrix')
        nextflux=solution[:unknown_next];scalarflux=s0+solution[unknown_next:]*H0
        checks=0
        for _ in range(args.fresh):
            xs=[v,N]+[F(rng.randrange(2,args.prime-1)) for _ in range(3)]
            try:row,crossrow,t=equations(xs)
            except (ZeroDivisionError,ValueError):continue
            if vector(F,row)*nextflux+vector(F,crossrow)*scalarflux[2*block:]!=t:
                raise ArithmeticError('coupled component1 fails fresh modular point')
            checks+=1
        report['fresh_modular_replays']=checks
        payload.update(solution=solution,scalar_flux=scalarflux,next_flux=nextflux)
    report['seconds']=time.perf_counter()-start
    stem=f'component1_coupled_{args.basis}_degree6_v{args.v}_N{args.N}_p{args.prime}'
    save(payload,str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
