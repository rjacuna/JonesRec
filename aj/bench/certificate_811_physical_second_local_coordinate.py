"""One guarded exact generic coordinate of the physical second-axis primitive.

Original nested F expressions and all source pointers are retained as a small
rational circuit.  Every circuit operation has a polynomial cancellation
witness; the final signed sum uses one shared integer denominator.  No full
source transport, endpoint law, M174, or annihilation assumption is used.
"""
import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
from sage.all import QQ, ZZ, PolynomialRing

PINS={
    'actual_physical_e0_second_primitive_source_schema.json':'92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d',
    'actual_physical_e0_pullback_char0_recipe.json':'2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff',
    'actual_physical_first_C44_original_compact_comparison.json':'d17e774d81c46551ef348cd25410d6bc05e1d0cc70d32533d0cae4b0746f90a5',
    'actual_integrated_third_selected_primitive_recipe_char0_rows4.json':'9bc9300c20193cd8c3ba1b8a6ed77e3bdc7bb74167c56d0c6bfba20a9433805e'}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--coordinate',type=int,required=True)
    args=ap.parse_args();column=args.coordinate
    if not 0<=column<44:
        raise ValueError('selected source coordinate outside44')
    destination=OUT/f'actual_physical_e0_second_local_coordinate{column:02d}.json'
    if destination.exists():
        raise ValueError('preserve completed selected coordinate certificate')
    started=time.perf_counter();sources=[];data={}
    for name,pin in PINS.items():
        path=OUT/name;raw=path.read_bytes()
        if hashlib.sha256(raw).hexdigest()!=pin:
            raise ValueError('original local coordinate source pin differs: '+name)
        data[name]=json.loads(raw);sources.append(dict(path=str(path),sha256=pin,bytes=len(raw)))
    schema=data['actual_physical_e0_second_primitive_source_schema.json']
    selected=data['actual_physical_e0_pullback_char0_recipe.json']
    first=data['actual_physical_first_C44_original_compact_comparison.json']
    mdata=data['actual_integrated_third_selected_primitive_recipe_char0_rows4.json']
    P=PolynomialRing(QQ,['v','N','Y','Z']);K=P.fraction_field();v,N,Y,Z=P.gens()
    def encode(p):
        return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(P(p).dict().items())]
    def raw_poly(terms,role):
        out=P(0);seen=set()
        for e,a,b in terms:
            if len(e) not in [3,4] or any(type(i) is not int or i<0 for i in e) or tuple(e) in seen:
                raise ValueError('source polynomial variable indices differ')
            seen.add(tuple(e));c=QQ(a)/QQ(b)
            if not c:
                raise ValueError('source polynomial contains literal zero term')
            if len(e)==4:
                exponent=tuple(e)
            elif role=='coefficient_Z':
                exponent=(e[0],e[1],0,e[2])
            else:
                raise ValueError('unknown original coefficient variable role')
            out+=c*v**exponent[0]*N**exponent[1]*Y**exponent[2]*Z**exponent[3]
        return out
    def primitive(p):
        p=P(p)
        if not p:
            return p
        multiple=ZZ(1)
        for c in p.coefficients():
            multiple=multiple.lcm(c.denominator())
        q=p*multiple;content=ZZ(0)
        for c in q.coefficients():
            content=content.gcd(ZZ(c))
        q=q/content
        return -q if q.leading_coefficient()<0 else q
    polys=[];pids={}
    def pid(p):
        p=P(p)
        if p not in pids:
            pids[p]=len(polys);polys.append(p)
        return pids[p]
    nodes=[];values=[];node_ids={};guards=[]
    def node(kind,payload,value,raw_pair=None):
        key=json.dumps([kind,payload],sort_keys=True,separators=(',',':'))
        if key in node_ids:
            return node_ids[key]
        value=K(value);num,den=value.numerator(),value.denominator()
        record=dict(id=len(nodes),kind=kind,**payload,reduced_numerator=pid(num),reduced_denominator=pid(den))
        if raw_pair is not None:
            rn,rd=map(P,raw_pair)
            if not rd or rn*den!=num*rd:
                raise ArithmeticError('circuit polynomial cancellation identity fails')
            if not rn:
                cancellation=P(0)
                # Zero numerators still retain their nonzero raw denominator.
                record['zero_raw_denominator']=pid(rd)
            else:
                cancellation,remainder=rd.quo_rem(den)
                if remainder or rn!=num*cancellation:
                    raise ArithmeticError('circuit cancellation quotient is not polynomial')
                record['cancellation_quotient']=pid(cancellation)
            record.update(raw_numerator=pid(rn),raw_denominator=pid(rd),
                raw_numerator_times_reduced_denominator=pid(rn*den),
                reduced_numerator_times_raw_denominator=pid(num*rd))
        nodes.append(record);values.append(value);node_ids[key]=record['id']
        return record['id']
    def leaf_pair(record,source_pointer,role='coefficient_Z'):
        num=raw_poly(record['numerator'],role);den=raw_poly(record['denominator'],role)
        if not den:
            raise ArithmeticError('original rational leaf denominator is zero polynomial')
        idx=node('original_fraction',dict(source_pointer=source_pointer,
            original_signed_pair=record,variable_role=role),K(num)/den,(num,den))
        guards.append(dict(kind='original_leaf_denominator',node=idx,polynomial=pid(den),source_pointer=source_pointer))
        return idx
    def mono(power,shifted=False):
        f=(v**(2*power) if shifted else P(1))*Y**power
        return node('integrated_monomial',dict(power=power,shifted=shifted),K(f))
    zero=node('integer',dict(value=0),K(0))
    one=node('integer',dict(value=1),K(1))
    def operation(kind,left,right):
        a,b=values[left],values[right];an,ad=a.numerator(),a.denominator();bn,bd=b.numerator(),b.denominator()
        if kind=='add':
            rn,rd=an*bd+bn*ad,ad*bd;value=a+b
        elif kind=='multiply':
            rn,rd=an*bn,ad*bd;value=a*b
        elif kind=='divide':
            if not b:
                raise ArithmeticError('original nested denominator is zero polynomial')
            rn,rd=an*bd,ad*bn;value=a/b
            guards.append(dict(kind='original_nested_divisor_numerator',node=right,polynomial=pid(bn)))
        else:
            raise ValueError('unknown circuit operation')
        return node(kind,dict(left=left,right=right),value,(rn,rd))
    def nested(record,source_pointer,shifted=False):
        def polynomial(rows,part):
            result=zero
            for i,r in enumerate(rows):
                c=leaf_pair(r['coefficient'],dict(**source_pointer,part=part,coefficient_index=i))
                result=operation('add',result,operation('multiply',c,mono(r['integrated_index_power'],shifted)))
            return result
        n=polynomial(record['numerator'],'numerator');d=polynomial(record['denominator'],'denominator')
        return operation('divide',n,d)
    # The left row is the independently proved actual first source coefficient
    # in its three-kind compact form, tied to the original signed36 recipe.
    first_kind=dict(first['exact_original36_to_compact3_map']).get(column)
    lhs=zero if first_kind is None else leaf_pair(first['comparisons3'][first_kind]['compact_fraction'],
        dict(artifact=PINS['actual_physical_first_C44_original_compact_comparison.json'],
             key=f'comparisons3[{first_kind}].compact_fraction'),role='literal4')
    signed=[];basis_map={r[0]:r for r in schema['selected_B130_source44_shape_pointers94']}
    for j,f in schema['original_Cq130_sparse94']:
        b=basis_map[j]
        if b[1]!=column:
            continue
        c=leaf_pair(selected['literal_fraction_catalog'][f],
            dict(artifact=PINS['actual_physical_e0_pullback_char0_recipe.json'],key=f'literal_fraction_catalog[{f}]'))
        h=leaf_pair(schema['literal_four_shapes'][b[2]],
            dict(artifact=PINS['actual_physical_e0_second_primitive_source_schema.json'],key=f'literal_four_shapes[{b[2]}]'),role='literal4')
        t=operation('multiply',c,h)
        signed.append(dict(sign=1,node=t,role='Cq_times_original_B',quotient_row=j,source44_column=column,shape_index=b[2]))
    flux_map=dict(schema['original_F44_sparse32'])
    for m in schema['selected_original_M2_sparse86']:
        if m['column']!=column:
            continue
        f=flux_map[m['row']]
        fs=nested(schema['original_nested_F44_catalog14'][f],
            dict(artifact=PINS['actual_physical_e0_second_primitive_source_schema.json'],key=f'original_nested_F44_catalog14[{f}]'),shifted=True)
        mid=m['fraction_id'];mr=mdata['literal_coefficient_catalog'][mid]
        original_m=leaf_pair(mr['literal_flat_fraction'],
            dict(artifact=PINS['actual_integrated_third_selected_primitive_recipe_char0_rows4.json'],
                key=f'literal_coefficient_catalog[{mid}].literal_flat_fraction'),role='literal4')
        t=operation('multiply',fs,original_m)
        signed.append(dict(sign=1,node=t,role='shifted_F_times_original_M2',source_row=m['row'],source_column=column,
                           F_catalog_id=f,M_fraction_id=mid))
    if column in flux_map:
        f=flux_map[column];old=nested(schema['original_nested_F44_catalog14'][f],
            dict(artifact=PINS['actual_physical_e0_second_primitive_source_schema.json'],key=f'original_nested_F44_catalog14[{f}]'))
        signed.append(dict(sign=-1,node=old,role='negative_original_F',source44_column=column,F_catalog_id=f))
    signed.append(dict(sign=-1,node=lhs,role='negative_compact_actual_first_C44',source44_column=column))
    total=sum((r['sign']*values[r['node']] for r in signed),K(0))
    if total:
        raise ArithmeticError('exact generic original local coordinate identity fails')
    print(json.dumps(dict(stage='generic_local_coordinate_verified',coordinate=column,nodes=len(nodes),
        signed_terms=len(signed),seconds=time.perf_counter()-started)),flush=True)
    factor_catalog=[];factor_ids={}
    def factor_recipe(p):
        p=P(p)
        if not p:
            raise ValueError('zero cannot be a denominator factor recipe')
        fac=p.factor();unit=QQ(fac.unit());records=[];rebuilt=P(1)
        for f,m in fac:
            atom=primitive(f);ratio=QQ(f.leading_coefficient()/atom.leading_coefficient())
            unit*=ratio**m
            if atom not in factor_ids:
                factor_ids[atom]=len(factor_catalog);factor_catalog.append(atom)
            records.append([factor_ids[atom],int(m)]);rebuilt*=atom**m
        rebuilt*=unit
        if rebuilt!=p:
            raise ArithmeticError('exact signed denominator product differs')
        return dict(polynomial=pid(p),unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=records)
    products={}
    for r in signed:
        d=values[r['node']].denominator()
        if d not in products:
            products[d]=factor_recipe(d)
    max_powers={}
    for r in products.values():
        for f,m in r['factors']:
            max_powers[f]=max(max_powers.get(f,0),m)
    common=P(1)
    for f,m in sorted(max_powers.items()):
        common*=factor_catalog[f]**m
    cleared=P(0)
    for r in signed:
        f=values[r['node']];q,remainder=common.quo_rem(f.denominator())
        if remainder:
            raise ArithmeticError('common denominator quotient is not polynomial')
        numerator=r['sign']*f.numerator()*q;cleared+=numerator
        r.update(common_denominator_quotient=pid(q),denominator_times_quotient=pid(f.denominator()*q),
                 signed_cleared_numerator=pid(numerator),denominator_factor_recipe=products[f.denominator()])
    if cleared:
        raise ArithmeticError('exact signed common-denominator numerator sum fails')
    for g in guards:
        g['exact_signed_factor_recipe']=factor_recipe(polys[g['polynomial']])
    # Cancellation quotients retain their rational units/factors too. They
    # bind the original nested circuits without expanding repeated inverses.
    for r in nodes:
        if 'cancellation_quotient' in r:
            r['cancellation_factor_recipe']=factor_recipe(polys[r['cancellation_quotient']])
    result=dict(schema='actual.physical.e0.second.local.coordinate.exact.circuit.v1',
        coordinate=column,variables=['v','N','Y','Z'],sources=sources,
        identity='Cfirst44=Cq0*B130+F44(v^2*Y)*M2_44-F44(Y)',
        polynomial_catalog=[encode(p) for p in polys],rational_circuit_nodes=nodes,
        signed_final_terms=signed,common_denominator=dict(polynomial=pid(common),
            unit_numerator='1',unit_denominator='1',factors=[[f,m] for f,m in sorted(max_powers.items())]),
        signed_cleared_numerator_sum=encode(cleared),
        named_denominator_factor_catalog=[encode(p) for p in factor_catalog],original_guard_inventory=guards,
        original_nested_F14_expressions_retained_by_pins=True,original_Cq94_B_and_M86_sources_retained=True,
        generic_QQ_identity=True,exact_circuit_operation_polynomial_witnesses=True,
        exact_signed_common_denominator_products=True,
        profile=dict(rational_nodes=len(nodes),signed_final_terms=len(signed),polynomial_count=len(polys),
            maximum_polynomial_terms=max(map(lambda p:len(p.dict()),polys)),
            maximum_variable_degrees=[max(int(p.degree(g)) for p in polys if p) for g in P.gens()],
            denominator_factor_count=len(factor_catalog)),
        kernel_representation='Original rational circuit -> reduced fractions by signed polynomial cancellation witnesses; each reduced final denominator divides commonD; cleared signed numerator sum0.',
        natural_domain='strict k2<n,k3<=n; N=v^n,Y=(v^k2)^2,Z=(v^k3)^2, preserve every original guard; endpoint obligations separate',
        kernel_local_coefficient_binding_complete=False,actual_canonical_top_binding_complete=False,
        actual_true_new_second_face_binding_complete=False,no_M174_source_law_assumed=True,
        source_zero_or_Ann_assumption_used=False,original_raw_operator_sha256=selected['original_raw_operator_sha256'],
        raw_target_divided=False,ann_all_proved=False,seconds=time.perf_counter()-started)
    # pid(common) above may add one polynomial; serialize the final catalog
    # after all references are allocated.
    result['polynomial_catalog']=[encode(p) for p in polys]
    temporary=destination.with_name(destination.stem+'_writing.json')
    temporary.write_text(json.dumps(result,separators=(',',':'))+'\n')
    if json.loads(temporary.read_text())!=result:
        raise ArithmeticError('atomic coordinate JSON readback failed')
    temporary.replace(destination)
    raw=destination.read_bytes()
    print(json.dumps(dict(artifact=dict(path=str(destination),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),
        coordinate=column,profile=result['profile'],seconds=result['seconds'])),flush=True)


if __name__=='__main__':
    main()
