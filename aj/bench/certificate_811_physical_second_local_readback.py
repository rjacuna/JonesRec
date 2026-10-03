"""Independent integer circuit/product replay of one generic local coordinate."""
import argparse
import copy
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
ONE={(0,0,0,0):Fraction(1)}


def parse(raw,role='literal4'):
    result={}
    for e,a,b in raw:
        if role=='coefficient_Z':
            if len(e)!=3:
                raise ValueError('original coefficient index dimension differs')
            e=[e[0],e[1],0,e[2]]
        if len(e)!=4 or any(type(x) is not int or x<0 for x in e) or tuple(e) in result:
            raise ValueError('local coordinate polynomial indices differ')
        c=Fraction(int(a),int(b))
        if not c:
            raise ValueError('local coordinate polynomial has literal zero')
        result[tuple(e)]=c
    return result


def times(a,b):
    result={}
    for e,c in a.items():
        for f,d in b.items():
            k=tuple(x+y for x,y in zip(e,f))
            result[k]=result.get(k,Fraction(0))+c*d
            if not result[k]:
                del result[k]
    return result


def plus(a,b):
    result=dict(a)
    for e,c in b.items():
        result[e]=result.get(e,Fraction(0))+c
        if not result[e]:
            del result[e]
    return result


def scale(a,c):
    return {e:d*c for e,d in a.items() if d*c}


def same(a,b,why):
    if a!=b:
        raise ValueError(why)


def pointer(source,key):
    result=source
    for name,index in re.findall(r'([A-Za-z_][A-Za-z_0-9]*)(?:\[([0-9]+)\])?',key):
        result=result[name]
        if index:
            result=result[int(index)]
    return result


def replay(data,source_by_hash):
    same(data['variables'],['v','N','Y','Z'],'local coordinate variables differ')
    pp=[parse(p) for p in data['polynomial_catalog']]
    fs=[parse(p) for p in data['named_denominator_factor_catalog']]
    def product_recipe(r):
        out=scale(ONE,Fraction(int(r['unit_numerator']),int(r['unit_denominator'])))
        for f,m in r['factors']:
            if type(m) is not int or m<=0 or not 0<=f<len(fs):
                raise ValueError('bad factor pointer/multiplicity')
            for _ in range(m):
                out=times(out,fs[f])
        same(out,pp[r['polynomial']],'signed exact factor product differs')
        return out
    values=[];operation_count=0;source_leaf_count=0
    for i,r in enumerate(data['rational_circuit_nodes']):
        same(r['id'],i,'rational circuit is not in dependency order')
        n,d=pp[r['reduced_numerator']],pp[r['reduced_denominator']]
        if not d:
            raise ValueError('reduced rational denominator is zero')
        kind=r['kind']
        if kind=='integer':
            rn,rd=scale(ONE,Fraction(r['value'])),ONE
        elif kind=='integrated_monomial':
            k=r['power']
            if type(k) is not int or k<0:
                raise ValueError('bad integrated power')
            rn={(2*k if r['shifted'] else 0,0,k,0):Fraction(1)};rd=ONE
        elif kind=='original_fraction':
            p=r['source_pointer'];original=pointer(source_by_hash[p['artifact']],p['key'])
            if 'part' in p:
                original=original[p['part']][p['coefficient_index']]['coefficient']
            same(r['original_signed_pair'],original,'original signed rational source changed')
            rn=parse(original['numerator'],r['variable_role']);rd=parse(original['denominator'],r['variable_role'])
            source_leaf_count+=1
        else:
            if kind not in ['add','multiply','divide'] or r['left']>=i or r['right']>=i:
                raise ValueError('bad rational circuit dependency/operation')
            an,ad=values[r['left']];bn,bd=values[r['right']]
            if kind=='add':
                rn,rd=plus(times(an,bd),times(bn,ad)),times(ad,bd)
            elif kind=='multiply':
                rn,rd=times(an,bn),times(ad,bd)
            else:
                if not bn:
                    raise ValueError('original rational divisor is identically zero')
                rn,rd=times(an,bd),times(ad,bn)
            operation_count+=1
        same(times(rn,d),times(n,rd),'independent circuit reduced fraction comparison differs')
        if 'raw_numerator' in r:
            same(pp[r['raw_numerator']],rn,'stored raw circuit numerator differs')
            same(pp[r['raw_denominator']],rd,'stored raw circuit denominator differs')
            same(pp[r['raw_numerator_times_reduced_denominator']],times(rn,d),'raw left cancellation product differs')
            same(pp[r['reduced_numerator_times_raw_denominator']],times(n,rd),'raw right cancellation product differs')
            if rn:
                q=pp[r['cancellation_quotient']]
                same(times(n,q),rn,'canceled numerator times quotient differs')
                same(times(d,q),rd,'canceled denominator times quotient differs')
                product_recipe(r['cancellation_factor_recipe'])
            else:
                same(pp[r['zero_raw_denominator']],rd,'zero fraction raw denominator differs')
        values.append((n,d))
    common=product_recipe(data['common_denominator']);cleared={}
    for r in data['signed_final_terms']:
        if r['sign'] not in [1,-1]:
            raise ValueError('signed local term has bad sign')
        n,d=values[r['node']];q=pp[r['common_denominator_quotient']]
        same(times(d,q),common,'exact shared denominator quotient differs')
        same(pp[r['denominator_times_quotient']],common,'stored shared denominator product differs')
        p=scale(times(n,q),Fraction(r['sign']))
        same(pp[r['signed_cleared_numerator']],p,'signed cleared numerator differs')
        product_recipe(r['denominator_factor_recipe']);cleared=plus(cleared,p)
    same(cleared,{},'independent shared numerator sum is not zero')
    same(parse(data['signed_cleared_numerator_sum']),{},'literal final numerator sum is not zero')
    for g in data['original_guard_inventory']:
        product_recipe(g['exact_signed_factor_recipe'])
        if not pp[g['polynomial']]:
            raise ValueError('original retained guard is identically zero')
    # Reconstruct the signed term selection from immutable sparse source maps.
    schema=source_by_hash['92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d']
    col=data['coordinate'];basis={r[0]:r for r in schema['selected_B130_source44_shape_pointers94']}
    nodes=data['rational_circuit_nodes']
    def leaf_at(i,expected,role):
        r=nodes[i]
        same(r['kind'],'original_fraction','selected term operand is not its original fraction')
        same(r['source_pointer'],expected,'selected term original fraction pointer differs')
        same(r['variable_role'],role,'selected original variable role differs')
    def nested_at(i,f,shifted):
        original=schema['original_nested_F44_catalog14'][f]
        r=nodes[i]
        same(r['kind'],'divide','selected primitive is not original nested numerator/denominator')
        for part,root in [('numerator',r['left']),('denominator',r['right'])]:
            current=root
            for index in reversed(range(len(original[part]))):
                term=original[part][index];a=nodes[current]
                same(a['kind'],'add','original nested polynomial sum structure differs')
                t=nodes[a['right']]
                same(t['kind'],'multiply','original nested coefficient/monomial structure differs')
                leaf_at(t['left'],dict(artifact='92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d',
                    key=f'original_nested_F44_catalog14[{f}]',part=part,coefficient_index=index),'coefficient_Z')
                m=nodes[t['right']]
                same([m['kind'],m['power'],m['shifted']],
                     ['integrated_monomial',term['integrated_index_power'],shifted],
                     'original primitive integrated shift or monomial differs')
                current=a['left']
            same([nodes[current]['kind'],nodes[current]['value']],['integer',0],
                 'original nested polynomial does not start at literal zero')
    expected=[('Cq_times_original_B',j,basis[j][2]) for j,f in schema['original_Cq130_sparse94'] if basis[j][1]==col]
    actual=[(r['role'],r['quotient_row'],r['shape_index']) for r in data['signed_final_terms'] if r['role']=='Cq_times_original_B']
    same(actual,expected,'original Cq/B signed term selection differs')
    original_cq=dict(schema['original_Cq130_sparse94'])
    for r in data['signed_final_terms']:
        if r['role']!='Cq_times_original_B':
            continue
        same(r['sign'],1,'Cq/B original term sign differs')
        n=nodes[r['node']]
        same(n['kind'],'multiply','Cq/B selected term is not original product')
        leaf_at(n['left'],dict(artifact='2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff',
            key=f"literal_fraction_catalog[{original_cq[r['quotient_row']]}]"),'coefficient_Z')
        leaf_at(n['right'],dict(artifact='92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d',
            key=f"literal_four_shapes[{r['shape_index']}]"),'literal4')
    f=dict(schema['original_F44_sparse32'])
    expected=[(r['row'],f[r['row']],r['fraction_id']) for r in schema['selected_original_M2_sparse86'] if r['column']==col]
    actual=[(r['source_row'],r['F_catalog_id'],r['M_fraction_id']) for r in data['signed_final_terms'] if r['role']=='shifted_F_times_original_M2']
    same(actual,expected,'original shifted primitive/M signed term selection differs')
    for r in data['signed_final_terms']:
        if r['role']!='shifted_F_times_original_M2':
            continue
        same(r['sign'],1,'shifted primitive/M original sign differs')
        n=nodes[r['node']]
        same(n['kind'],'multiply','shifted primitive/M is not original product')
        nested_at(n['left'],r['F_catalog_id'],True)
        leaf_at(n['right'],dict(artifact='9bc9300c20193cd8c3ba1b8a6ed77e3bdc7bb74167c56d0c6bfba20a9433805e',
            key=f"literal_coefficient_catalog[{r['M_fraction_id']}].literal_flat_fraction"),'literal4')
    old=[r for r in data['signed_final_terms'] if r['role']=='negative_original_F']
    same([(r['sign'],r['F_catalog_id']) for r in old],[(-1,f[col])] if col in f else [],'original unshifted primitive selection differs')
    for r in old:
        nested_at(r['node'],r['F_catalog_id'],False)
    left=[r for r in data['signed_final_terms'] if r['role']=='negative_compact_actual_first_C44']
    same([(r['sign'],r['source44_column']) for r in left],[(-1,col)],'compact original first source coefficient selection differs')
    first=source_by_hash['d17e774d81c46551ef348cd25410d6bc05e1d0cc70d32533d0cae4b0746f90a5']
    kind=dict(first['exact_original36_to_compact3_map']).get(col)
    if kind is None:
        n=nodes[left[0]['node']]
        same([n['kind'],n['value']],['integer',0],'literal first source zero coordinate differs')
    else:
        leaf_at(left[0]['node'],dict(artifact='d17e774d81c46551ef348cd25410d6bc05e1d0cc70d32533d0cae4b0746f90a5',
            key=f'comparisons3[{kind}].compact_fraction'),'literal4')
    return dict(rational_nodes=len(values),source_fraction_leaves=source_leaf_count,
        arithmetic_circuit_operations=operation_count,signed_final_terms=len(data['signed_final_terms']),
        signed_shared_numerator_sum_zero=True,original_guard_records=len(data['original_guard_inventory']))


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--coordinate',type=int,required=True)
    args=ap.parse_args();path=OUT/f'actual_physical_e0_second_local_coordinate{args.coordinate:02d}.json'
    raw=path.read_bytes();data=json.loads(raw);sources={}
    for r in data['sources']:
        b=Path(r['path']).read_bytes()
        same(hashlib.sha256(b).hexdigest(),r['sha256'],'original selected source pin changed')
        sources[r['sha256']]=json.loads(b)
    counts=replay(data,sources);rejected=0
    changed=copy.deepcopy(data);changed['signed_final_terms'][0]['sign']*=-1
    try:replay(changed,sources)
    except ValueError:rejected+=1
    else:raise ValueError('corrupted local coefficient sign accepted')
    changed=copy.deepcopy(data);changed['signed_final_terms'][0]['common_denominator_quotient']=0
    try:replay(changed,sources)
    except ValueError:rejected+=1
    else:raise ValueError('corrupted shared denominator quotient accepted')
    report=dict(schema='actual.physical.e0.second.local.coordinate.independent.integer.readback.v1',
        source=dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),coordinate=args.coordinate,
        **counts,rejected_mutations=rejected,independent_polynomial_parser_and_arithmetic=True,
        generic_QQ_coefficient_identity=True,kernel_local_coefficient_binding_complete=False,ann_all_proved=False)
    destination=path.with_name(path.stem+'_independent_readback.json')
    if destination.exists():
        same(json.loads(destination.read_text()),report,'preserve completed local coefficient readback')
    else:
        destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':
    main()
