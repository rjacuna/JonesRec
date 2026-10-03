"""Bounded exact original terminal12 coefficient and tiny future products.

The canonical F(qY)*M*Et has already been contracted and canceled by the
pinned top recipe. This producer never evaluates the singular matrix M(n).
"""
import hashlib
import json
from pathlib import Path
from sage.all import QQ, ZZ, PolynomialRing

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={
 'actual_physical_e0_second_primitive_source_schema.json':'92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d',
 'actual_physical_e0_pullback_char0_recipe.json':'2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff',
 'actual_integrated_terminal_constraint.json':'a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432',
 'actual_terminal_original_canonical_recovery_readback.json':'09b42067e65a5a38a3e74fbed2f0d429fae76016e37e2cbf593c50c7f43431cc',
 'actual_physical_e0_second_primitive_canonical_top.json':'37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df'}


def main():
    destination=OUT/'actual_physical_e0_second_terminal_coefficient12.json'
    tiny=OUT/'actual_physical_e0_second_primitive_future_raw_products.json'
    if destination.exists() or tiny.exists():raise ValueError('preserve completed exact terminal products')
    sources=[];data={}
    for name,pin in PINS.items():
        p=OUT/name;b=p.read_bytes()
        if hashlib.sha256(b).hexdigest()!=pin:raise ValueError('terminal source pin changed')
        sources.append(dict(path=str(p),sha256=pin,bytes=len(b)));data[name]=json.loads(b)
    schema=data['actual_physical_e0_second_primitive_source_schema.json']
    selected=data['actual_physical_e0_pullback_char0_recipe.json']
    top=data['actual_physical_e0_second_primitive_canonical_top.json']
    E=data['actual_integrated_terminal_constraint.json']['physical44_embedding']['entries']
    full=data['actual_terminal_original_canonical_recovery_readback.json']
    etids={(r['row'],r['column']):r['original_fraction_id'] for r in full['original_Et44x12_sparse']}
    P=PolynomialRing(QQ,['v','N','Y','Z']);K=P.fraction_field();v,N,Y,Z=P.gens()
    def poly(raw,role='literal4'):
        return sum((QQ(a)/QQ(b)*v**e[0]*N**e[1]*(Y**e[2]*Z**e[3] if role=='literal4' else Z**e[2]) for e,a,b in raw),P(0))
    def pair(r,role='literal4'):return K(poly(r['numerator'],role))/poly(r['denominator'],role)
    def enc(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(P(p).dict().items())]
    def frac(f):
        f=K(f);return dict(numerator=enc(f.numerator()),denominator=enc(f.denominator()))
    def at(f):
        f=K(f);d=f.denominator()(v,N,N**2,Z)
        if not d:raise ArithmeticError('terminal contraction not regular after cancellation')
        return K(f.numerator()(v,N,N**2,Z))/d
    def factors(p):
        fac=P(p).factor();u=QQ(fac.unit())
        return dict(unit_numerator=str(u.numerator()),unit_denominator=str(u.denominator()),
            factors=[dict(polynomial=enc(a),multiplicity=int(m)) for a,m in fac])
    def nested(r):
        parts=[sum((pair(t['coefficient'],'coefficient_Z')*Y**t['integrated_index_power'] for t in r[k]),K(0)) for k in ['numerator','denominator']]
        return parts[0]/parts[1]
    first={j:nested(r) for j,r in selected['original_first_C44_row0_nested']}
    flux={j:pair(top['original_nested_F14'][i]['original_flat_fraction']) for j,i in schema['original_F44_sparse32']}
    bmap={r[0]:r for r in schema['selected_B130_source44_shape_pointers94']}
    polys=[];ids={}
    def pid(p):
        p=P(p)
        if any(c.denominator()!=1 for c in p.coefficients()):raise ValueError('terminal integer witness is not integral')
        if p not in ids:ids[p]=len(polys);polys.append(p)
        return ids[p]
    comparisons=[]
    for c in range(12):
        original_products=[];totals=[]
        for role,sign in [('first',-1),('quotient',1),('old_flux',-1)]:
            terms=[]
            if role=='quotient':
                for row,fid in schema['original_Cq130_sparse94']:
                    _,j,shape,_=bmap[row];e=pair(E[j][c])
                    if not e:continue
                    value=pair(selected['literal_fraction_catalog'][fid],'coefficient_Z')*pair(schema['literal_four_shapes'][shape])*e
                    terms.append((dict(role=role,quotient_row=row,Cq_fraction_id=fid,B_shape_id=shape,Et_row=j,Et_column=c,Et_original_fraction_id=etids[j,c]),value))
            else:
                for j,value in (first if role=='first' else flux).items():
                    e=pair(E[j][c])
                    if not e:continue
                    pointer=dict(role=role,source44_column=j,Et_row=j,Et_column=c,Et_original_fraction_id=etids[j,c])
                    terms.append((pointer,value*e))
            total=sum((value for _,value in terms),K(0))
            for ptr,value in terms:
                original_products.append(dict(**ptr,signed_coefficient=sign,reduced_generic_fraction=frac(value)))
            totals.append(dict(role=role,sign=sign,generic_fraction=frac(total),terminal_fraction=frac(at(total)),
                terminal_denominator_factor_recipe=factors(at(total).denominator())))
        u=pair(top['canonical_top12_comparisons'][c]['canonical_top_fraction'])
        totals.append(dict(role='canonical_canceled_top',sign=1,generic_fraction=None,terminal_fraction=frac(u),
            terminal_denominator_factor_recipe=factors(u.denominator())))
        values=[r['sign']*pair(r['terminal_fraction']) for r in totals]
        if sum(values,K(0)):raise ArithmeticError('exact original terminal coefficient identity fails')
        D=P(1)
        for f in values:D=D.lcm(P(f.denominator()))
        for r,f in zip(totals,values):
            q,rem=D.quo_rem(f.denominator())
            if rem:raise ArithmeticError('shared terminal denominator quotient not integral polynomial')
            r.update(signed_numerator=pid(f.numerator()),denominator=pid(f.denominator()),common_quotient=pid(q),cleared_numerator=pid(f.numerator()*q))
        comparisons.append(dict(column=c,original_sparse_products=original_products,signed_contracted_roles4=totals,
            common_denominator=pid(D),common_denominator_factor_recipe=factors(D),exact_signed_cleared_sum_zero=True))
    result=dict(schema='actual.physical.e0.second.terminal.coefficient12.exact.v1',sources=sources,variables=['v','N','Y','Z'],
        identity='Cfirst44(N²)*Et=Cq0*B130(N²)*Et+u12-F44(N²)*Et',
        comparisons12=comparisons,integer_polynomial_catalog=[enc(p) for p in polys],
        canonical_top_contracted_and_canceled_before_specialization=True,raw_M2_endpoint_evaluated=False,
        true_new_second_face_separate=True,kernel_terminal_coefficient_complete=False,ann_all_proved=False)
    # The surviving future products use exact original Et pairs, not semantic
    # fraction deduplication. Paired odd columns are retained explicitly.
    eta=top['compact_top_factor'];eta_n=poly(eta['numerator']);eta_d=poly(eta['denominator'])
    fm=dict(schema['original_F44_sparse32']);products=[]
    for c in range(12):
        for j in top['future_surviving_source44_mask']:
            qraw=top['original_nested_F14'][fm[j]]['future_quotient_fraction']
            eraw=E[j][c]
            if not qraw['numerator'] or not eraw['numerator']:continue
            qn,qd=poly(qraw['numerator']),poly(qraw['denominator'])
            en,ed=poly(eraw['numerator']),poly(eraw['denominator'])
            if any(e[2] for e in en.dict()) or any(e[2] for e in ed.dict()):raise ValueError('original Et unexpectedly depends on Y')
            rn,rd=eta_n*qn*en,eta_d*qd*ed;f=K(rn)/rd
            cn,remn=rn.quo_rem(P(f.numerator()));cd,remd=rd.quo_rem(P(f.denominator()))
            if remn or remd or cn!=cd:raise ArithmeticError('original eta Q Et cancellation quotient not exact')
            products.append(dict(column=c,source44_column=j,F_catalog_id=fm[j],Et_original_fraction_id=etids[j,c],
                original_eta_pair=eta,original_future_Q_pair=qraw,original_Et_pair=eraw,
                literal_raw_numerator=enc(rn),literal_raw_denominator=enc(rd),reduced_product_fraction=frac(f),
                exact_cancellation_quotient=enc(cn),original_raw_denominator_factor_recipe=factors(rd)))
    raw=dict(schema='actual.physical.e0.second.primitive.future.raw.products.v1',sources=sources,variables=['v','N','Y','Z'],
        products26=products,paired_even_odd_columns_retained=True,full_original_Et_catalog_pin=PINS['actual_terminal_original_canonical_recovery_readback.json'],
        exact_signed_multiplication_and_cancellation_replayed=True,ann_all_proved=False)
    for path,obj in [(destination,result),(tiny,raw)]:
        temp=path.with_suffix('.json.tmp');temp.write_text(json.dumps(obj,separators=(',',':'))+'\n')
        if json.loads(temp.read_text())!=obj:raise ValueError('atomic terminal products readback failed')
        temp.replace(path);b=path.read_bytes();print(json.dumps(dict(artifact=dict(path=str(path),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b)),
            terminal_comparisons12=len(comparisons),future_nonzero_products=len(products),raw_M2_endpoint_evaluated=False)),flush=True)


if __name__=='__main__':main()
