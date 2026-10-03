"""Extended residual quotient of the actual augmented174 third source.

All original difference generators retain lower and regular canonical upper
traces. Use only exact coefficient kernels, never source independence or a
separate quotient-zero premise. Born3 still has its distinct actual k2 box.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();moving=load(str(OUT/'actual_integrated_third_moving_n2.sobj'))
    ledger=load(str(OUT/'actual_integrated_third_target_ledger_n2.sobj'))
    M=moving['connection'];K=M.base_ring();R=K.ring();F=R.base_ring();Z=R.gen()
    v=F(4);n=2;N=v**n;q=v**2;x0=q*N**2;endpoint=N**2
    p=F(1)/(v**4*N**2);s=F(1)/q;u=F(1)/2;dim=174
    def at(f,x):
        den=f.denominator()(x)
        if not den:raise ArithmeticError('residual source original coefficient guard fails')
        return F(f.numerator()(x))/den
    def shift(f):return K(f.numerator()(q*Z))/f.denominator()(q*Z)
    def delta(b):return b.apply_map(shift)*M-b
    def residue(f,x):
        if f.denominator()(x):return F(0)
        den,rem=f.denominator().quo_rem(Z-x)
        if rem or not den(x):raise ArithmeticError('residual undeclared multiple pole')
        return F(f.numerator()(x))/den(x)
    shapes=[K(1),K(1)/(Z-p),K(1)/(Z-s),K(1)/(Z-s)**2,K(1)/(Z-u)]
    def grouped(row):
        grouped_values=[]
        for f in row:
            polynomial,_=f.numerator().quo_rem(f.denominator())
            if polynomial.degree()>0:raise ArithmeticError('residual generator has undeclared polynomial growth')
            c0=F(polynomial[0]);cp=residue(f,p);c2=at(f*(Z-s)**2,s)
            c1=residue(f-K(c2)/(Z-s)**2,s);cu=residue(f,u)
            coefficients=[c0,cp,c1,c2,cu]
            if f!=sum((K(c)*h for c,h in zip(coefficients,shapes)),K(0)):
                raise ArithmeticError('residual generator outside original five-pole chart')
            grouped_values.append(coefficients)
        return vector(F,[cs[j] for j in range(5) for cs in grouped_values])
    def reconstruct(cs):
        return vector(K,[sum((K(cs[j*dim+i])*h for j,h in enumerate(shapes)),K(0)) for i in range(dim)])
    def infinity(f):
        if not f:return F(0)
        degree=f.numerator().degree()-f.denominator().degree()
        if degree>0:raise ArithmeticError('original coupled transport grows at infinity')
        return F(0) if degree<0 else F(f.numerator().leading_coefficient()/f.denominator().leading_coefficient())
    principal=M.apply_map(lambda f:at(f*(Z-endpoint),endpoint)).change_ring(F)
    charts=[('zero',M.apply_map(lambda f:at(f,F(0))).change_ring(F)/q-matrix.identity(F,dim),K(1)/Z-F(1)/x0),
            ('self',M.apply_map(lambda f:at(f,s/q)).change_ring(F),K(1)/(Z-s)-F(1)/(x0-s)),
            ('base',M.apply_map(lambda f:at(f,p/q)).change_ring(F),K(1)/(Z-p)-F(1)/(x0-p)),
            ('frame',M.apply_map(lambda f:at(f,u/q)).change_ring(F),K(1)/(Z-u)-F(1)/(x0-u)),
            ('linear',q*M.apply_map(infinity).change_ring(F)-matrix.identity(F,dim),K(Z-x0)),
            ('constant_regular_terminal',principal,K(1))]
    kernels=[];generators=[];generator_coefficients=[];records=[]
    for kind,A,shape in charts:
        basis=A.left_kernel().basis_matrix();kernels.append(dict(kind=kind,constraint=A,basis=basis,shape=shape))
        for row in basis.rows():
            flux=row.change_ring(K)*shape;difference=delta(flux);coefficients=grouped(difference)
            if difference!=reconstruct(coefficients):raise ArithmeticError('original residual source generator replay fails')
            # Both traces are explicitly regular; no endpoint transport
            # matrix is evaluated separately from this contracted row.
            lower=flux.apply_map(lambda f:at(f,F(1))).change_ring(F)
            upper=(flux.apply_map(shift)*M).apply_map(lambda f:at(f,endpoint)).change_ring(F)
            generators.append(coefficients);generator_coefficients.append(row)
            records.append(dict(kind=kind,lower174=lower,canonical_upper174=upper))
        print(json.dumps(dict(phase='actual_third_residual_kernel',kind=kind,dimension=basis.nrows(),seconds=time.perf_counter()-start)),flush=True)
    H=matrix(F,generators);pivots=list(H.transpose().pivots());independent=H.matrix_from_rows(pivots)
    columnpivots=list(independent.pivots());pivot=independent.matrix_from_columns(columnpivots);inverse=pivot.inverse()
    if inverse*pivot!=matrix.identity(F,len(pivots)) or pivot*inverse!=matrix.identity(F,len(pivots)):
        raise ArithmeticError('actual third residual pivot inverse fails')
    if H!=H.matrix_from_columns(columnpivots)*inverse*independent:
        raise ArithmeticError('full residual generator reconstruction fails')
    original=moving['remainder'];coefficients=grouped(original)
    weights=vector(F,[coefficients[j] for j in columnpivots])*inverse
    reduced=coefficients-weights*independent
    if any(reduced[j] for j in columnpivots):raise ArithmeticError('residual target pivot elimination fails')
    correction=vector(K,dim)
    # Combine constant coefficient rows by their six flux shapes before
    # creating rational rows; avoid a large expanded correction matrix.
    for kind,_,shape in charts:
        total=vector(F,dim)
        for w,i in zip(weights,pivots):
            if records[i]['kind']==kind:total+=w*generator_coefficients[i]
        correction+=total.change_ring(K)*shape
    remainder=reconstruct(reduced)
    if original!=delta(correction)+remainder:raise ArithmeticError('actual moving target residual reduction fails')
    flux=moving['third_flux']+correction
    if moving['original_target']!=delta(flux)+remainder:raise ArithmeticError('full actual augmented174 source replay fails')
    lower=flux.apply_map(lambda f:at(f,F(1))).change_ring(F)
    upper=(flux.apply_map(shift)*M).apply_map(lambda f:at(f,endpoint)).change_ring(F)
    actual_original=F(0);actual_remaining=F(0)
    rows=ledger['k3_box_rows']
    for row in rows:
        z=v**(2*row['k3']);ss=row['actual_source174']
        actual_original+=moving['original_target'].apply_map(lambda f:at(f,z)).change_ring(F).dot_product(ss)
        actual_remaining+=remainder.apply_map(lambda f:at(f,z)).change_ring(F).dot_product(ss)
    lv=lower.dot_product(rows[0]['actual_source174']);uv=upper.dot_product(rows[-1]['actual_source174'])
    if actual_original!=actual_remaining+uv-lv:raise ArithmeticError('actual residual finite endpoint ledger fails')
    report=dict(status='actual_augmented174_third_extended_residual_quotient_replayed',
                n=n,v=int(v),N=int(N),prime=int(F.characteristic()),source_dimension=dim,
                ambient_residual_classes=5*dim,kernel_dimensions={k['kind']:k['basis'].nrows() for k in kernels},
                exact_generator_rank=len(pivots),remaining_residual_dimension=5*dim-len(pivots),
                actual_target_nonzero_residual_coordinates=[i for i,f in enumerate(reduced) if f],
                exact_original_generator_coordinate_replays=H.nrows()*dim,
                exact_original_target_coordinate_replays=dim,
                all_original_lower_and_regular_upper_traces_retained=True,
                actual_lower_trace=int(lv),actual_canonical_upper_trace=int(uv),
                actual_remaining_k3_box_target=int(actual_remaining),actual_original_k3_box_target=int(actual_original),
                separate_born3_box_and_born23_endpoint_still_required=True,
                no_independent_residual_target_zero_required=True,
                characteristic_zero=False,kernel_source_binding_complete=False,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    save(dict(field=K,connection=M,original_target=moving['original_target'],third_flux=flux,
              remainder=remainder,residual_target_coefficients=reduced,relation_matrix=H,
              independent_relation_rows=pivots,pivot_columns=columnpivots,pivot_inverse=inverse,
              kernel_constraints=kernels,actual_lower174_row=lower,actual_canonical_upper174_row=upper,
              generator_traces=records,report=report),str(OUT/'actual_integrated_third_residual_extended_n2.sobj'))
    (OUT/'actual_integrated_third_residual_extended_n2.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
