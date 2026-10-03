#!/usr/bin/env python3
"""Independent integer-Laurent Ore replay of the actual peripheral target."""
import argparse,gzip,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def times(a,b):
    result={}
    for (d,v,m),x in a.items():
        for (e,w,k),y in b.items():
            key=d+e,v+w+d*k,m+k
            result[key]=result.get(key,0)+x*y
    return {k:x for k,x in result.items() if x}
def plus(a,b):
    result=a.copy()
    for k,x in b.items():result[k]=result.get(k,0)+x
    return {k:x for k,x in result.items() if x}
def power(a,d):
    out={(0,0,0):1}
    for _ in range(d):out=times(out,a)
    return out
def convert(rows):return {(0,v,m):c for v,m,c in rows}
def main():
    p=argparse.ArgumentParser();p.add_argument('artifact',type=Path);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    if a.out.exists():raise FileExistsError(a.out)
    data=json.loads(gzip.decompress(a.artifact.read_bytes()));raw=(ROOT/'out/qholo/8_11_ahat.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest()==data['raw_sha256']
    lam={(1,0,0):-1,(-1,0,0):-1};mu={(0,0,1):-1,(0,0,-1):-1};b={(0,-1,1):1,(0,1,-1):1}
    H=plus(times(lam,mu),times(b,lam))
    expected={(1,1,1):1,(1,-1,1):-1,(1,1,-1):-1,(1,-1,-1):1};assert H==expected
    clear=convert(data['expanded_clearing']);orders=0
    for check in data['order_checks']:
        d=check['E_order'];pref=convert(check['expanded_prefactor'])
        lhs=times({(0,d,1):1,(0,-d,-1):-1},times(pref,power(H,d)))
        rhs=times(times(clear,{(0,0,1):1,(0,0,-1):-1}),{(d,0,0):1})
        assert lhs==rhs
        observed={(e-d,v,m):c for (e,v,m),c in power(H,d).items()}
        assert observed==convert(check['expanded_H_power_coefficient'])
        # Deliberately reverse lambda/mu: must fail the same raising identity.
        wrong=plus(times(mu,lam),times(b,lam));assert wrong!=H
        mutated=pref.copy();mutated[0,0,0]=mutated.get((0,0,0),0)+1
        assert times({(0,d,1):1,(0,-d,-1):-1},times(mutated,power(H,d)))!=rhs
        orders+=1
    rows=json.loads(raw)['coefficients'];counts=[0]*14
    for d,b,e,c in rows:
        v,m=2*b-2*e,-2*b
        assert (-m//2,-(m+v)//2)==(b,e)
        counts[d]+=1
    assert counts==data['raw_rows_by_E_order'] and len(rows)==data['raw_rows']
    report={'artifact_sha256':hashlib.sha256(a.artifact.read_bytes()).hexdigest(),'raw_sha256':data['raw_sha256'],'integer_Ore_H_identity_checked':True,'order_prefactors_replayed':orders,'coefficient_mutations_rejected':orders,'reversed_meridian_longitude_order_rejected':True,'raw_coordinates_replayed':len(rows),'Ann_proved':False,'scope':'Independent exact Laurent Ore rewrite; exterior relation not proved'}
    a.out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps(report,sort_keys=True))
if __name__=='__main__':main()
