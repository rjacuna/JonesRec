#!/usr/bin/env python3
"""Exact factored Ore rewrite of unchanged raw Ahat into raising coupons.

H=lambda*mu+b*lambda=(v-v^-1)(M-M^-1)E, b=v^-1 M+v M^-1.
The actual geometric H readout is proved by K811RaisingReadoutAll; this
artifact constructs the target relation, but does NOT prove it vanishes.
No exterior ideal membership or internal-DAG/peripheral equality is assumed.
"""
from __future__ import annotations
import argparse,gzip,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'

def mul(a,b):
    out={}
    for (i,j),c in a.items():
        for (k,l),d in b.items():
            key=i+k,j+l;out[key]=out.get(key,0)+c*d
    return {k:v for k,v in out.items() if v}

def power(a,n):
    out={(0,0):1}
    for _ in range(n):out=mul(out,a)
    return out

def z(j):return {(j,1):1,(-j,-1):-1}
def product(indices):
    out={(0,0):1}
    for j in indices:out=mul(out,z(j))
    return out

def rows(a):return [[i,j,c] for (i,j),c in sorted(a.items())]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True);args=ap.parse_args()
    if args.out.exists():raise FileExistsError(args.out)
    blob=(ROOT/'out/qholo/8_11_ahat.json').read_bytes()
    assert hashlib.sha256(blob).hexdigest()==RAW_SHA
    source=json.loads(blob);r=source['order'];assert r==13
    vv={(1,0):1,(-1,0):-1};clear=mul(power(vv,r),product(range(r+1)))
    checks=[]
    for d in range(r+1):
        # Prefactor of p_d H^d: Z0*(v-v^-1)^(r-d)*Z_(d+1)...Z_r.
        a=mul(mul(z(0),power(vv,r-d)),product(range(d+1,r+1)))
        hd=mul(power(vv,d),product(range(d)))
        # Clear the unreduced-conjugation denominator Z_d exactly.
        lhs=mul(mul(a,hd),z(d));rhs=mul(clear,z(0));assert lhs==rhs
        # H^d recurrence uses E f(M)=f(v M) E; this is a separate replay.
        actual={(0,0):1}
        h=mul(vv,z(0))
        for j in range(d):
            shifted={(ve+j*me,me):c for (ve,me),c in h.items()}
            actual=mul(actual,shifted)
        assert actual==hd
        checks.append({'E_order':d,'prefactor_factored':{'Z0':True,'v_minus_v_inv_power':r-d,'Z_indices':list(range(d+1,r+1))},
                       'expanded_prefactor':rows(a),'expanded_H_power_coefficient':rows(hd),'cross_multiplication_exact':True,'Ore_power_replay_exact':True})
    count=0;byorder=[0]*(r+1)
    # Replay every raw monomial's invertible convention map; keep the
    # coefficients as a hash-bound input rather than duplicating/exploding them.
    for d,b,e,c in source['coefficients']:
        ve,me=2*b-2*e,-2*b
        assert me%2==ve%2==0
        assert (d,-me//2,-me//2-ve//2,c)==(d,b,e,c)
        assert 0<=d<=r and c
        count+=1;byorder[d]+=1
    data={'schema':'811-actual-peripheral-raising-target-v1','raw_sha256':RAW_SHA,'raw_rows':count,'raw_rows_by_E_order':byorder,'raw_order':r,
      'coefficient_conversion':'p_d(v^2*M^-2,v^-2); raw row [d,b,e,c] -> c*v^(2*b-2*e)*M^(-2*b)',
      'sequence':'S_c=[c+1]_v*J_reduced(c+1); actual zero-framed TL readout=(-1)^c*S_c',
      'mu':'-(M+M^-1)','lambda':'-(E+E^-1)','b':'v^-1*M+v*M^-1',
      'H':'lambda*mu+b*lambda=(v-v^-1)*(M-M^-1)*E',
      'Ore_rule':'E*f(v,M)=f(v,v*M)*E','Z_j':'v^j*M-v^-j*M^-1',
      'P_S':'sum_d p_d(v^2*M^-2,v^-2)*(Z_0/Z_d)*E^d',
      'clearing':'C=(v-v^-1)^13*product_{j=0..13} Z_j',
      'target':'C*P_S=sum_d p_d(v^2*M^-2,v^-2)*Z_0*(v-v^-1)^(13-d)*product_{j=d+1..13}Z_j*H^d',
      'expanded_clearing':rows(clear),'order_checks':checks,
      'nonzero_guard':'For M=v^(c+1), c>=0, each Z_j=v^(c+j+1)-v^-(c+j+1) is nonzero at formal transcendental v; v-v^-1 also nonzero.',
      'actual_H_readout_Lean':'JonesRec.Skein.formal_actual811_raising_readout_all; multiply actual TL readout by (-1)^c to obtain H*S at color c',
      'remaining_relation':'Prove the displayed target polynomial vanishes in the actual knot exterior peripheral module. The fixed-color internal38-node DAG is not yet such a relation.',
      'exterior_relation_generators':None,'exterior_membership_proved':False,'Ann_proved':False,'Lean_checked':False}
    packed=(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
    with args.out.open('wb') as f:
        with gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0) as g:g.write(packed)
    report={'artifact':str(args.out),'sha256':hashlib.sha256(args.out.read_bytes()).hexdigest(),'bytes':args.out.stat().st_size,'raw_rows_replayed':count,'exact_order_checks':r+1,'clearing_terms':len(clear),'Ann_proved':False,'scope':'Exact ordered peripheral target rewrite only; no exterior zero certificate'}
    args.out.with_suffix('.report.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps(report,sort_keys=True))
if __name__=='__main__':main()
