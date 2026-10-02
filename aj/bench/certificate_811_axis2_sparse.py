"""Exact matrix pole reduction without repeated whole-function expansion.

Fluxes remain lists of source-derived pole pieces. The universal matrix
partial-fraction identity is checked exactly first; each source column's
initial decomposition and each propagated residue equation are then
checked independently. The fixed Ahat remainder is retained.
"""
import argparse
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--colors',type=int,default=4)
    ap.add_argument('--source-colors',type=int,default=14)
    ap.add_argument('--scale-third',action='store_true')
    ap.add_argument('--full-replay',action='store_true')
    args=ap.parse_args();start=time.perf_counter()
    src=load(str(OUT/f'axis1_source_reduction_formal_colors{args.source_colors}.sobj'))
    quotient=load(str(OUT/'axis1_quotient_formal.sobj'))
    B=PolynomialRing(QQ,names=('v','N','X3','beta'));K=B.fraction_field()
    v,N,X3,beta=map(K,B.gens());R=PolynomialRing(K,'X2');X=R.gen();L=R.fraction_field()
    def embed(f,images):return L(f.numerator()(*images))/f.denominator()(*images)
    M=quotient['transports'][0].apply_map(lambda f:embed(f,[v,N,X,X3])).change_ring(L)
    p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    def value(f,a):return f.numerator()(a)/f.denominator()(a)
    def evaluate(M,a):return M.apply_map(lambda f:value(f,a)).change_ring(K)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def difference(b):return b.apply_map(shift)*M-b
    def residue(f,a):
        if f.denominator()(a):return K(0)
        q,rem=f.denominator().quo_rem(X-a)
        if rem or not q(a):raise ArithmeticError('unexpected repeated moving pole')
        return f.numerator()(a)/q(a)
    def infinity(f):
        if f.numerator().degree()>f.denominator().degree():raise ArithmeticError('unbounded matrix/source entry')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if\
            f.numerator().degree()==f.denominator().degree() else K(0)
    Mi=M.apply_map(infinity).change_ring(K)
    Rp=M.apply_map(lambda f:residue(f,p)).change_ring(K)
    Rn=M.apply_map(lambda f:residue(f,N**2)).change_ring(K)
    S2=M.apply_map(lambda f:value(f*(X-s)**2,s)).change_ring(K)
    S1=M.apply_map(lambda f:value((f*(X-s)**2).derivative(),s)).change_ring(K)
    decomposition=Mi.change_ring(L)+Rp.change_ring(L)/(X-p)+Rn.change_ring(L)/(X-N**2)+\
        S1.change_ring(L)/(X-s)+S2.change_ring(L)/(X-s)**2
    if M!=decomposition:raise ArithmeticError('matrix partial fraction decomposition failed')
    I=matrix.identity(K,2)
    def piece_data(C,beta):
        alpha=v**2*beta
        sh=lambda a:C*(1/(v**2*a-alpha)-1/(x0-alpha))
        derivative=-v**2*C/(v**2*s-alpha)**2
        return dict(moving=C/v**2*evaluate(M,beta),previous=-C,
                    base=sh(p)*Rp,self2=sh(s)*S2,self1=sh(s)*S1+derivative*S2,
                    constant=C/(x0-alpha)*(I-Mi))
    universal=[]
    for coordinate in range(2):
        C=vector(K,[K(int(i==coordinate)) for i in range(2)])
        b=C.change_ring(L)*(L(1)/(X-v**2*beta)-1/(x0-v**2*beta))
        d=piece_data(C,beta)
        rhs=d['moving'].change_ring(L)/(X-beta)+d['previous'].change_ring(L)/(X-v**2*beta)+\
            d['base'].change_ring(L)/(X-p)+d['self2'].change_ring(L)/(X-s)**2+\
            d['self1'].change_ring(L)/(X-s)+d['constant'].change_ring(L)
        if difference(b)!=rhs:raise ArithmeticError('universal pole flux decomposition failed')
        universal.append(dict(coordinate=coordinate,flux=b,data=d,rational_identity_verified=True))
    print(json.dumps(dict(phase='universal_matrix_flux_verified',identities=2,
                          seconds=time.perf_counter()-start)),flush=True)
    fr=L(1);fr3=K(1);records=[]
    for color,record in enumerate(src['source_reductions'][:args.colors]):
        if color:
            fr*=L(v**(2*color)*N**2-X)/(v**(2*color+2)*N**2*X-1)
            fr3*=(v**(2*color)*N**2-X3)/(v**(2*color+2)*N**2*X3-1)
        source=vector(L,[embed(c,[v,N,X])*fr*(fr3 if args.scale_third else 1)
                         for c in record['remainder']])
        moving={j:vector(K,[residue(f,1/(v**(2*j)*N**2)) for f in source])
                for j in range(2,color+2)}
        initial_moving={j:vector(K,c) for j,c in moving.items()}
        const=vector(K,[infinity(f) for f in source])
        partial=const.change_ring(L)+sum((c.change_ring(L)/(X-1/(v**(2*j)*N**2))
                                         for j,c in moving.items()),vector(L,2))
        if source!=partial:raise ArithmeticError('initial source pole decomposition failed')
        rb=moving.get(2,vector(K,2));rs1=vector(K,2);rs2=vector(K,2);rc=const
        pieces=[]
        for j in range(color+1,2,-1):
            beta_j=1/(v**(2*j)*N**2);c=moving[j]
            if not any(c):continue
            C=v**2*c*evaluate(M,beta_j).inverse()
            d=piece_data(C,beta_j)
            if d['moving']!=c:raise ArithmeticError('residue propagation equation failed')
            if j==3:rb+=C
            else:moving[j-1]+=C
            rb-=d['base'];rs1-=d['self1'];rs2-=d['self2'];rc-=d['constant']
            pieces.append(dict(pole_orbit_index=j,coefficients=C,flux_pole=v**2*beta_j))
        rem=rc.change_ring(L)+rb.change_ring(L)/(X-p)+rs1.change_ring(L)/(X-s)+rs2.change_ring(L)/(X-s)**2
        if args.full_replay:
            b=sum((piece['coefficients'].change_ring(L)*(L(1)/(X-piece['flux_pole'])-
                   1/(x0-piece['flux_pole'])) for piece in pieces),vector(L,2))
            if source!=difference(b)+rem:raise ArithmeticError('expanded independent sparse replay failed')
        records.append(dict(color=color,source_basis=source,initial_partial_fractions=initial_moving,
                            flux_pieces=pieces,remainder_coefficients=[rc,rb,rs1,rs2],
                            remainder=rem,expanded_replay=args.full_replay))
        print(json.dumps(dict(phase='sparse_source_column_reduced',color=color,
                              orbit_pieces=len(pieces),seconds=time.perf_counter()-start)),flush=True)
        # Keep a recoverable exact prefix even if the final columns need
        # further engineering. A checkpoint never asserts completion.
        save(dict(field=K,matrix_connection=M,matrix_decomposition=[Mi,Rp,Rn,S1,S2],
                  universal=universal,source_reductions=records,complete=False,ann_all_proved=False),
             str(OUT/f'axis2_sparse_{"scaled_" if args.scale_third else ""}colors{args.colors}_partial.sobj'))
    report=dict(knot='8_11',scalar_component=0,formal_characteristic_zero=True,colors=args.colors,
                universal_exact_matrix_flux_identities=2,exact_initial_source_decompositions=len(records),
                exact_residue_equations=sum(len(r['flux_pieces']) for r in records),
                expanded_independent_replays=len(records) if args.full_replay else 0,
                third_source_factor_included=args.scale_third,remaining_dimension_upper_bound=8,
                third_axis_eliminated=False,target_remainder_zero_proved=False,
                boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem=f'axis2_sparse_{"scaled_" if args.scale_third else ""}colors{args.colors}'
    save(dict(field=K,matrix_connection=M,matrix_decomposition=[Mi,Rp,Rn,S1,S2],
              universal=universal,source_reductions=records,report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
