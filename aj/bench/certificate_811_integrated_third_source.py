"""Third-index laws of the actual second-integrated130 source and its faces.

Rows are identities in the original integrated44 source, retaining their k2
correction flux. Finite summation couples +actual terminal12 and -lower32.
The fixed raw target row is projected with the same actual embeddings; its
130 entries are never required to vanish independently. Born strata retain
their own boxes and are not padded into this old-box source.
"""
import argparse, json, sys, time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF, load, save, matrix, vector
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--suffix',default='_n2')
    ap.add_argument('--rows',type=int,default=16)
    args=ap.parse_args(); start=time.perf_counter()
    second=load(str(OUT/('actual_integrated44_second_quotient'+args.suffix+'.sobj')))
    ledger=load(str(OUT/('actual_second_finite_sum_ledger'+args.suffix+'.sobj')))
    first=load(str(OUT/'actual_integrated_affine56_constraint.sobj'))
    lower=load(str(OUT/'actual_integrated_second_lower_relations.sobj'))
    terminal=load(str(OUT/'actual_integrated_terminal_constraint.sobj'))
    M=second['connection']; L=M.base_ring(); R=L.ring(); Y=R.gen()
    K=R.base_ring(); F=K.base_ring(); Z=K(K.ring().gen())
    v=F(second['report']['v']); N=F(second['report']['N']); n=ledger['report']['n']
    if N!=v**n: raise ArithmeticError('third source requested fiber is not actual color')
    p=1/(v**4*N**2); s=1/v**2; x0=v**2*N**2; endpoint=N**2; dim=44
    keep=list(range(40))+list(range(48,52)); B=second['retained_physical44_basis']
    ambient=second['ambient_physical44_basis']; count=min(args.rows,B.nrows())

    def embed(f):
        def pol(a):
            out=R(0)
            for (aa,b,c,d),z in a.dict().items(): out+=F(z)*v**aa*N**b*Y**c*Z**d
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    def scalar_embed(f):
        g=embed(f)
        if g.numerator().degree()>0 or g.denominator().degree()>0:
            raise ArithmeticError('actual face embedding unexpectedly depends on k2')
        return K(g.numerator()[0])/g.denominator()[0]
    def at(f,x):
        if not f.denominator()(x): raise ArithmeticError('original third source evaluation guard fails')
        return K(f.numerator()(x))/f.denominator()(x)
    def shiftY(f): return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def shiftZ(f):
        def pol(a): return R([K(c.numerator()(v**2*Z))/c.denominator()(v**2*Z) for c in a.list()])
        return L(pol(f.numerator()))/pol(f.denominator())
    def delta(b): return b.apply_map(shiftY)*M-b
    M3=first['reduced_transports'][2].matrix_from_rows_and_columns(keep,keep).apply_map(embed).change_ring(L)
    El=lower['physical44_embedding'].apply_map(scalar_embed).change_ring(K)
    Eu=terminal['physical44_embedding'].apply_map(scalar_embed).change_ring(K)
    Tl=lower['reduced_transports'][2].apply_map(scalar_embed).change_ring(K)
    Tu=terminal['reduced_transports'][2].apply_map(scalar_embed).change_ring(K)
    def infinity(f):
        if not f: return K(0)
        d=f.numerator().degree()-f.denominator().degree()
        if d>0: raise ArithmeticError('second source connection grows at infinity')
        return K(0) if d<0 else f.numerator().leading_coefficient()/f.denominator().leading_coefficient()
    A=v**2*M.apply_map(infinity).change_ring(K)-matrix.identity(K,dim)
    Ar=list(A.transpose().pivots()); Ac=list(A.pivots()); Ai=A.matrix_from_rows_and_columns(Ar,Ac).inverse()
    Az=M.apply_map(lambda f:at(f,0)).change_ring(K)/v**2-matrix.identity(K,dim)
    Zr=list(Az.transpose().pivots()); Zc=list(Az.pivots()); Zi=Az.matrix_from_rows_and_columns(Zr,Zc).inverse()
    def image_solve(lead,A,rows,cols,inverse,kind):
        out=vector(K,dim); weights=vector(K,[lead[j] for j in cols])*inverse
        for i,w in zip(rows,weights): out[i]=w
        if out*A!=lead: raise ArithmeticError('third source outside '+kind+' image')
        return out
    def residue(f,x):
        if f.denominator()(x): return K(0)
        q,r=f.denominator().quo_rem(Y-x)
        if r or not q(x): raise ArithmeticError('third source undeclared multiple residue')
        return K(f.numerator()(x))/q(x)
    def grouped(row):
        cs=[]
        for f in row:
            q,_=f.numerator().quo_rem(f.denominator())
            if q.degree()>0: raise ArithmeticError('third source residual polynomial degree exceeds zero')
            c0=K(q[0]); cp=residue(f,p); c2=at(f*(Y-s)**2,s)
            c1=residue(f-L(c2)/(Y-s)**2,s)
            if f!=L(c0)+L(cp)/(Y-p)+L(c1)/(Y-s)+L(c2)/(Y-s)**2:
                raise ArithmeticError('third source undeclared residual pole')
            cs.append([c0,cp,c1,c2])
        return vector(K,[c[j] for j in range(4) for c in cs])
    def face_rows(flux):
        lowerrow=flux.apply_map(lambda f:at(f,1))*El
        # The original singular M2 is not evaluated. Contract its canonical
        # transported row with the exact actual terminal embedding first.
        transported=flux.apply_map(shiftY)*M
        contracted=transported*Eu.change_ring(L)
        upperrow=contracted.apply_map(lambda f:at(f,endpoint))
        return lowerrow,upperrow,transported
    rows=[]; fluxes=[]; lowers=[]; uppers=[]; records=[]
    for i in range(count):
        original=B.row(i).apply_map(shiftZ)*M3; t=vector(L,original); flux=vector(L,dim)
        degree=max([ -1]+[int(f.numerator().degree()-f.denominator().degree()) for f in t if f])
        if degree>1: raise ArithmeticError('third source requires additional polynomial degree')
        if degree==1:
            lead=vector(K,[f.numerator().leading_coefficient()/f.denominator().leading_coefficient()
                            if f and f.numerator().degree()-f.denominator().degree()==1 else 0 for f in t])
            piece=image_solve(lead,A,Ar,Ac,Ai,'linear').change_ring(L)*(Y-x0)
            flux+=piece; t-=delta(piece)
        zero=vector(K,[residue(f,0) for f in t])
        if any(zero):
            piece=image_solve(zero,Az,Zr,Zc,Zi,'zero').change_ring(L)*(L(1)/Y-1/x0)
            flux+=piece; t-=delta(piece)
        coeff=grouped(t)
        if coeff.change_ring(L)*ambient!=t: raise ArithmeticError('original ambient176 source reconstruction fails')
        reduced=coeff*second['projection']
        flux+=coeff.change_ring(L)*second['quotient_flux_corrections']
        if original!=delta(flux)+reduced.change_ring(L)*B:
            raise ArithmeticError('original integrated44 third source replay fails')
        lo,up,transported=face_rows(flux)
        rows.append(reduced); fluxes.append(flux); lowers.append(lo); uppers.append(up)
        records.append(dict(basis_index=i,original_source44=original,second_flux44=flux,
                            quotient130_coefficients=reduced,negative_lower32_coefficients=-lo,
                            positive_terminal12_coefficients=up,
                            terminal_contracted_before_evaluation=True))
        if i%8==0: print(json.dumps(dict(phase='actual_third_source_row',row=i,seconds=time.perf_counter()-start)),flush=True)
    T=matrix(K,rows); Fl=matrix(L,fluxes); Lo=matrix(K,lowers); Up=matrix(K,uppers)
    source_checks=0; target_checks=0; state_rows=[]
    def ev(f,z):
        den=f.denominator()(z)
        if not den: raise ArithmeticError('actual third lattice coefficient guard fails')
        return F(f.numerator()(z))/den
    for r in ledger['second_integrated_source_states']:
        k3=r['k3']; low=vector(F,[r['lower_source'][j] for j in lower['retained_indices']])
        upper=vector(F,[r['upper_source'][j] for j in terminal['retained_indices']])
        state_rows.append(dict(k3=k3,quotient130=r['state'],lower32=low,terminal12=upper))
    for old,new in zip(state_rows,state_rows[1:]):
        z=v**(2*old['k3']); actual=vector(F,list(new['quotient130'][:count]))
        predicted=(T.apply_map(lambda f:ev(f,z)).change_ring(F)*old['quotient130']
                   -Lo.apply_map(lambda f:ev(f,z)).change_ring(F)*old['lower32']
                   +Up.apply_map(lambda f:ev(f,z)).change_ring(F)*old['terminal12'])
        if predicted!=actual: raise ArithmeticError('actual third finite-k2 face ledger mismatch')
        if Tl.apply_map(lambda f:ev(f,z)).change_ring(F)*old['lower32']!=new['lower32']:
            raise ArithmeticError('actual lower32 third source shift mismatch')
        if Tu.apply_map(lambda f:ev(f,z)).change_ring(F)*old['terminal12']!=new['terminal12']:
            raise ArithmeticError('actual terminal12 third source shift mismatch')
        source_checks+=count
    qtarget=second['target_remainder']; lotarget,uptarget,rawterminal=face_rows(second['complete_second_flux'])
    target_by_k3=[]
    for state in state_rows:
        z=v**(2*state['k3'])
        value=(vector(F,[ev(f,z) for f in qtarget]).dot_product(state['quotient130'])
               -vector(F,[ev(f,z) for f in lotarget]).dot_product(state['lower32'])
               +vector(F,[ev(f,z) for f in uptarget]).dot_product(state['terminal12']))
        old=next(r for r in ledger['report']['per_k3_ledger'] if r['k3']==state['k3'])
        if value!=F(old['actual_old_target']): raise ArithmeticError('actual raw coupled target row mismatch')
        target_checks+=1; target_by_k3.append(dict(k3=state['k3'],coupled_old_box_target=int(value)))
    excluded=set(range(Eu.ncols()))-set(terminal['readout_invariant_indices'])
    terminal_target_support=[i for i,f in enumerate(uptarget) if f]
    report=dict(status='actual_third130_source_with_lower32_terminal12_replayed',
                prime=int(F.characteristic()),v=int(v),N=int(N),n=n,
                source_dimensions=[130,32,12],completed_third_source_rows=count,
                complete=count==130,exact_original44_rational_source_replays=count,
                actual_finite_k2_source_coordinate_checks=source_checks,
                actual_raw_target_row_checks=target_checks,target_by_k3=target_by_k3,
                terminal_target_support=terminal_target_support,
                terminal_target_uses_only_readout8=not any(uptarget[i] for i in excluded),
                target_signs='quotient130 - lower32 + terminal12',
                actual_creation_strata_still_required=ledger['report']['actual_created_strata'],
                different_birth_domains_not_padded=True,
                characteristic_zero=False,kernel_source_binding_complete=False,
                ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact=dict(field=K,original_second_connection=M,original_third44_connection=M3,
                  retained_second_basis=B,third_quotient130_transport=T,
                  negative_lower32_coupling=-Lo,positive_terminal12_coupling=Up,
                  lower32_transport=Tl,terminal12_transport=Tu,second_axis_flux=Fl,
                  target_quotient130=qtarget,target_negative_lower32=-lotarget,
                  target_positive_terminal12=uptarget,actual_source_states=state_rows,
                  original_target_terminal44=rawterminal,source_records=records,report=report)
    if count==130:
        coupled=matrix(K,174,174); coupled[:130,:130]=T; coupled[:130,130:162]=-Lo
        coupled[:130,162:]=Up; coupled[130:162,130:162]=Tl; coupled[162:,162:]=Tu
        artifact['coupled_third_transport174']=coupled
    stem='actual_integrated_third_coupled'+args.suffix+('_rows'+str(count) if count<130 else '')
    save(artifact,str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__': main()
