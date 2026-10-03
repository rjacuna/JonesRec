"""Independent sparse integer replay of the twelve actual terminal coefficients."""
import copy
import hashlib
import json
from pathlib import Path
from certificate_811_physical_second_local_readback import parse,times,plus,scale,ONE
from certificate_811_physical_second_primitive_top_readback import fr,mul,add,div,same,at

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={
 'actual_physical_e0_second_terminal_coefficient12.json':'02c5cf2df8776d3ed61a4ef0f822aeb305761f04c2cafe6a94723a7857e78b0c',
 'actual_physical_e0_second_terminal_coefficient12_common.json':'702c73ce7dcb35cd005d84ca645b697f82f2ed6e4a237b8d4864e0f6cb6045e4'}


def nested(r):
    terms=[]
    for part in ['numerator','denominator']:
        answer=({},ONE)
        for t in r[part]:
            mon=({(0,0,t['integrated_index_power'],0):1},ONE)
            answer=add(answer,mul(fr(t['coefficient'],'coefficient_Z'),mon))
        terms.append(answer)
    return div(*terms)


def replay(d,common,original):
    schema=original['92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d']
    selected=original['2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff']
    E=original['a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432']['physical44_embedding']['entries']
    full=original['09b42067e65a5a38a3e74fbed2f0d429fae76016e37e2cbf593c50c7f43431cc']
    top=original['37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df']
    ids={(r['row'],r['column']):r['original_fraction_id'] for r in full['original_Et44x12_sparse']}
    first=dict(selected['original_first_C44_row0_nested']);flux=dict(schema['original_F44_sparse32'])
    B={r[0]:r for r in schema['selected_B130_source44_shape_pointers94']};cq=dict(schema['original_Cq130_sparse94'])
    polynomials=list(map(parse,common['integer_polynomial_catalog']));p=lambda i:polynomials[i]
    finalpoly=list(map(parse,d['integer_polynomial_catalog']));fp=lambda i:finalpoly[i]
    sums={(r['column'],r['role']):r for r in common['original_role_sums36']};count=0
    if d['variables']!=['v','N','Y','Z'] or common['variables']!=d['variables']:raise ValueError('terminal variable ordering changed')
    if [r['column'] for r in d['comparisons12']]!=list(range(12)):raise ValueError('terminal column ordering changed')
    for r in d['comparisons12']:
        c=r['column'];expected={};saved=r['original_sparse_products']
        for j,a in first.items():
            if E[j][c]['numerator']:expected['first',j]=mul(nested(a),fr(E[j][c]))
        for row,fid in cq.items():
            _,j,shape,_=B[row]
            if E[j][c]['numerator']:
                expected['quotient',row]=mul(mul(fr(selected['literal_fraction_catalog'][fid],'coefficient_Z'),fr(schema['literal_four_shapes'][shape])),fr(E[j][c]))
        for j,fid in flux.items():
            if E[j][c]['numerator']:expected['old_flux',j]=mul(nested(schema['original_nested_F44_catalog14'][fid]),fr(E[j][c]))
        found=set()
        for t in saved:
            role=t['role'];key=(role,t['quotient_row'] if role=='quotient' else t['source44_column'])
            if key in found or key not in expected:raise ValueError('terminal original product sparse pointer changed')
            found.add(key);j=t['Et_row']
            if t['Et_column']!=c or t['Et_original_fraction_id']!=ids[j,c]:raise ValueError('original Et sparse fraction ID changed')
            if role=='quotient':
                row=key[1]
                if (t['Cq_fraction_id'],t['B_shape_id'],j)!=(cq[row],B[row][2],B[row][1]):raise ValueError('original Cq/B selectors changed')
            elif j!=key[1]:raise ValueError('original first/F source selector changed')
            same(expected[key],fr(t['reduced_generic_fraction']),'terminal original raw sparse product differs')
            count+=1
        if found!=set(expected):raise ValueError('terminal original sparse products incomplete')
        for role in r['signed_contracted_roles4'][:3]:
            sr=sums[c,role['role']];D=p(sr['common_denominator']);total={};indices=[]
            if not D:raise ValueError('terminal role common denominator zero')
            for t in sr['terms']:
                i=t['original_product_index'];indices.append(i);raw=saved[i]
                if raw['role']!=role['role']:raise ValueError('role common sum pointer changed')
                n,b=fr(raw['reduced_generic_fraction']);q=p(t['common_quotient'])
                if (p(t['numerator']),p(t['denominator']))!=(n,b):raise ValueError('retained literal reduced pair changed')
                if times(b,q)!=D or times(n,q)!=p(t['cleared_numerator']):raise ValueError('generic role shared quotient differs')
                total=plus(total,p(t['cleared_numerator']))
            if indices!=[i for i,t in enumerate(saved) if t['role']==role['role']]:raise ValueError('generic role terms incomplete')
            target=fr(role['generic_fraction']);q=p(sr['target_quotient'])
            if target!=(p(sr['target_numerator']),p(sr['target_denominator'])):raise ValueError('generic role target pair changed')
            if times(target[1],q)!=D or times(target[0],q)!=total or p(sr['target_cleared_numerator'])!=total:raise ValueError('generic role cleared sum differs')
            same(at(target),fr(role['terminal_fraction']),'terminal role specialized before cancellation or differs')
        topterm=r['signed_contracted_roles4'][3]
        if topterm['role']!='canonical_canceled_top' or topterm['sign']!=1:raise ValueError('canonical top sign changed')
        same(fr(topterm['terminal_fraction']),fr(top['canonical_top12_comparisons'][c]['canonical_top_fraction']),'original canceled canonical top changed')
        D=fp(r['common_denominator']);total={}
        for role,sign in zip(r['signed_contracted_roles4'],[-1,1,-1,1]):
            if role['sign']!=sign:raise ValueError('actual terminal coefficient sign changed')
            n,b=fr(role['terminal_fraction']);n=scale(n,sign);q=fp(role['common_quotient'])
            if (n,b)!=(fp(role['signed_numerator']),fp(role['denominator'])):raise ValueError('terminal role exact signed pair changed')
            if times(b,q)!=D or times(n,q)!=fp(role['cleared_numerator']):raise ValueError('terminal final shared quotient differs')
            total=plus(total,times(n,q))
        if total:raise ValueError('original terminal coefficient signed sum is nonzero')
    return count


def main():
    data={};sources=[]
    for name,pin in PINS.items():
        p=OUT/name;b=p.read_bytes()
        if hashlib.sha256(b).hexdigest()!=pin:raise ValueError('immutable terminal witness changed')
        data[name]=json.loads(b);sources.append(dict(path=str(p),sha256=pin,bytes=len(b)))
    d=data['actual_physical_e0_second_terminal_coefficient12.json'];common=data['actual_physical_e0_second_terminal_coefficient12_common.json'];original={}
    for source in d['sources']:
        p=Path(source['path']);b=p.read_bytes()
        if hashlib.sha256(b).hexdigest()!=source['sha256']:raise ValueError('original terminal source pin changed')
        original[source['sha256']]=json.loads(b)
    count=replay(d,common,original);rejected=0
    for kind in ['sign','quotient']:
        x=copy.deepcopy(d);y=copy.deepcopy(common)
        if kind=='sign':x['comparisons12'][0]['signed_contracted_roles4'][3]['sign']=-1
        else:y['original_role_sums36'][0]['terms'][0]['common_quotient']=0
        try:replay(x,y,original)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted terminal coefficient witness accepted')
    report=dict(schema='actual.physical.e0.second.terminal.coefficient12.independent.readback.v1',sources=sources,
        original_sparse_products_replayed=count,original_generic_role_sums_replayed=36,terminal_coefficient_comparisons_replayed=12,
        rejected_mutations=rejected,integer_arithmetic_independent_of_Sage=True,raw_M2_endpoint_evaluated=False,
        true_new_second_face_separate=True,kernel_terminal_coefficient_complete=False,ann_all_proved=False)
    dest=OUT/'actual_physical_e0_second_terminal_coefficient12_independent_readback.json';dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
