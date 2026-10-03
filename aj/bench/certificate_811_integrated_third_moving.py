"""Exact moving-pole reduction of the actual augmented174 target fiber.

Normalize each flux at X3=v²N² so its shifted product has a regular terminal
contraction. Retain lower and canonical upper rows on actual source174. Born3
has a different real box and is not discarded or declared independently zero.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter()
    inputpath=OUT/'actual_integrated_third_augmented_target_chart_n2.sobj'
    data=load(str(inputpath));ledger=load(str(OUT/'actual_integrated_third_target_ledger_n2.sobj'))
    K=data['field'];R=K.ring();F=R.base_ring();Z=R.gen();v=F(4);n=2;N=v**n;q=v**2;x0=q*N**2
    M=data['active_transport']
    if data['active_coordinates']!=list(range(174)):raise ArithmeticError('moving solver requires the full actual174 source')
    target=vector(K,list(data['augmented_target174']));remainder=vector(K,list(target));flux=vector(K,174);steps=[]
    def at(f,x):
        den=f.denominator()(x)
        if not den:raise ArithmeticError('original moving-source coefficient denominator fails')
        return F(f.numerator()(x))/den
    def shift(f):return K(f.numerator()(q*Z))/f.denominator()(q*Z)
    def delta(row):return row.apply_map(shift)*M-row
    def residue(f,p):
        if f.denominator()(p):return F(0)
        quotient,rem=f.denominator().quo_rem(Z-p)
        if rem or not quotient(p):raise ArithmeticError('undeclared multiple moving pole')
        return F(f.numerator()(p))/quotient(p)
    def save_prefix():
        save(dict(field=K,original_target=target,flux=flux,remainder=remainder,
                  completed_steps=steps,partial=True),str(OUT/'actual_integrated_third_moving_n2_prefix.sobj'))
    # The thirteen original color offsets have negative poles ending at
    # v^(-2*16), with their original physical base pole at v^(-2*4).
    for exponent in range(-16,-4):
        p=v**(2*exponent);lead=vector(F,[residue(f,p) for f in remainder])
        if not any(lead):continue
        Mp=M.apply_map(lambda f:at(f,p)).change_ring(F)
        rows=list(Mp.transpose().pivots());cols=list(Mp.pivots())
        inverse=Mp.matrix_from_rows_and_columns(rows,cols).inverse()
        coeff=vector(F,174);weights=vector(F,[q*lead[j] for j in cols])*inverse
        for i,w in zip(rows,weights):coeff[i]=w
        if coeff*Mp!=q*lead:raise ArithmeticError(('moving residue outside exact original source image',exponent,len(rows)))
        scalar=K(1)/(Z-q*p)-F(1)/(x0-q*p)
        piece=coeff.change_ring(K)*scalar
        remainder-=delta(piece);flux+=piece
        if any(residue(f,p) for f in remainder):raise ArithmeticError('negative moving pole not eliminated')
        steps.append(dict(kind='negative_moving',fiber_exponent=exponent,
                          flux_pole=int(q*p),normalizing_point=int(x0),
                          original_source_image_rank=len(rows),coefficient=list(map(int,coeff))))
        save_prefix();print(json.dumps(dict(phase='actual_third_negative_moving',exponent=exponent,seconds=time.perf_counter()-start)),flush=True)
    # Positive bounded-shell poles descend to the future top pole. Any
    # remaining future pole is retained; no support-zero premise is added.
    for exponent in range(15,3,-1):
        p=v**(2*exponent);lead=vector(F,[residue(f,p) for f in remainder])
        if not any(lead):continue
        coeff=-lead;scalar=K(1)/(Z-p)-F(1)/(x0-p)
        piece=coeff.change_ring(K)*scalar
        remainder-=delta(piece);flux+=piece
        if any(residue(f,p) for f in remainder):raise ArithmeticError('positive moving pole not eliminated')
        steps.append(dict(kind='positive_moving',fiber_exponent=exponent,
                          flux_pole=int(p),normalizing_point=int(x0),coefficient=list(map(int,coeff))))
        save_prefix();print(json.dumps(dict(phase='actual_third_positive_moving',exponent=exponent,seconds=time.perf_counter()-start)),flush=True)
    if any(at(f,x0) for f in flux):raise ArithmeticError('literal third flux normalization failed')
    if target!=delta(flux)+remainder:raise ArithmeticError('actual augmented174 original rational moving replay failed')
    lower=flux.apply_map(lambda f:at(f,F(1))).change_ring(F)
    canonical=flux.apply_map(shift)*M
    upper=canonical.apply_map(lambda f:at(f,N**2)).change_ring(F)
    rows=ledger['k3_box_rows'];finite_original=F(0);finite_remainder=F(0);checks=0
    for old,new in zip(rows,rows[1:]):
        z=v**(2*old['k3']);zn=q*z
        ds=delta(flux).apply_map(lambda f:at(f,z)).change_ring(F).dot_product(old['actual_source174'])
        telescoped=(flux.apply_map(lambda f:at(f,zn)).change_ring(F).dot_product(new['actual_source174'])
                    -flux.apply_map(lambda f:at(f,z)).change_ring(F).dot_product(old['actual_source174']))
        if ds!=telescoped:raise ArithmeticError('moving flux actual interior source replay fails')
        checks+=1
    for row in rows:
        z=v**(2*row['k3']);ss=row['actual_source174']
        finite_original+=target.apply_map(lambda f:at(f,z)).change_ring(F).dot_product(ss)
        finite_remainder+=remainder.apply_map(lambda f:at(f,z)).change_ring(F).dot_product(ss)
    lv=lower.dot_product(rows[0]['actual_source174']);uv=upper.dot_product(rows[-1]['actual_source174'])
    if finite_original!=finite_remainder+uv-lv:raise ArithmeticError('actual moving reduction finite endpoint ledger fails')
    profiles=[]
    for i,f in enumerate(remainder):
        if not f:continue
        poles=[]
        for a,m in f.denominator().factor():
            root=-a[0]/a[1] if a.degree()==1 else None
            exponents=[j for j in range(-32,33) if root is not None and v**(2*j)==root]
            poles.append(dict(degree=int(a.degree()),multiplicity=int(m),root=None if root is None else int(root),fiber_exponents=exponents))
        profiles.append(dict(coordinate=i,numerator_degree=int(f.numerator().degree()),denominator_degree=int(f.denominator().degree()),poles=poles))
    report=dict(status='actual_augmented174_third_moving_poles_reduced',
                input_path=str(inputpath),input_sha256=hashlib.sha256(inputpath.read_bytes()).hexdigest(),
                n=n,v=int(v),N=int(N),prime=int(F.characteristic()),source_dimension=174,
                moving_steps=len(steps),negative_moving_steps=sum(s['kind']=='negative_moving' for s in steps),
                positive_moving_steps=sum(s['kind']=='positive_moving' for s in steps),
                exact_original_rational_coordinate_replays=174,
                actual_interior_flux_checks=checks,actual_lower_trace=int(lv),actual_canonical_upper_trace=int(uv),
                actual_remaining_k3_box_target=int(finite_remainder),actual_original_k3_box_target=int(finite_original),
                remainder_profiles=profiles,all_original_flux_lower_and_canonical_upper_rows_retained=True,
                separate_born3_box_and_born23_endpoint_still_required=True,
                characteristic_zero=False,kernel_source_binding_complete=False,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    save(dict(field=K,original_target=target,connection=M,third_flux=flux,remainder=remainder,
              actual_lower174_row=lower,actual_canonical_upper174_row=upper,steps=steps,report=report),
         str(OUT/'actual_integrated_third_moving_n2.sobj'))
    path=OUT/'actual_integrated_third_moving_n2.json';path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in report if k!='remainder_profiles'}),flush=True)


if __name__=='__main__':main()
