import json,gzip,sys,random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from expanded_counter import count,nonzeros
from packed_polynomial_burden import digits
for bits in [4,8,16,32,64,128]:
    rng=random.Random(bits)
    for _ in range(1000):
        coeffs=[rng.randrange(-(1<<(bits-1))+1,1<<(bits-1)) if rng.randrange(3) else 0 for i in range(20)]
        p=sum(c<<(bits*i) for i,c in enumerate(coeffs))
        assert nonzeros(p,bits)==sum(c!=0 for c in coeffs)
rows=json.loads(gzip.decompress((ROOT/'research/burden_expanded_52_20261015/final.json.gz').read_bytes()))['records'];results=[]
for row in rows:
    p,s=count(row['selected_spec'])
    from structural_burden import U
    assert U.encode(p)==row['polynomial']
    assert s['native_scalar_updates']==row['selected_stats']['scalar_updates']
    results.append({'diagram':row['diagram'],'core_power':row['core_power'],**s})
print(json.dumps({'digit_count_trials':6000,'exact_reference_cases':20,'records':results}),flush=True)
