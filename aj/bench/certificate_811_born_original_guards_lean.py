"""Kernel export exact reachable original Born denominators, not canceled domains."""
import json,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def polynomial(ts):
 terms=[]
 for e,c in ts:
  c=int(c);fs=[] if c==1 else [f'({c})']
  fs += [v if k==1 else f'{v}^{k}' for v,k in zip(['v','N','Y'],e) if k]
  terms.append('*'.join(fs) or '1')
 return '('+' + '.join(terms)+')' if terms else '(0)'
def main():
 p=OUT/'actual_physical_offset1_born_coordinate0_original_leaf_factors.json';x=json.loads(p.read_text());ls=['import JonesRec.Holonomic.ThirdSourceGuard811','namespace JonesRec.Holonomic.PhysicalReductionOffset1BornOriginalGuards811','noncomputable section','variable {K : Type*} [Field K]'];invent=[]
 for pp in x['packets']:
  pkt=json.load(open(pp['path']));kind=pkt['report']['kind'];seen=set()
  def walk(i):
   if i in seen:return
   seen.add(i);n=pkt['nodes'][i]
   if n['op']!='rational_leaf':walk(n['left']);walk(n['right'])
  walk(pkt['output'])
  for t in pp['leaves']:
   if t['node'] not in seen:continue
   name=f'{kind}Denominator{t["node"]}';prod='*'.join([f'({t["unit"]})']+[f'{polynomial(f["polynomial"])}^{f["power"]}' for f in t['factors']])
   ls += [f'def {name} (v N Y : K) : K := {polynomial(t["original_denominator"])}',f'theorem {name}_factor (v N Y : K) : {name} v N Y = {prod} := by','  unfold '+name,'  ring']
   hs=[];branches=[]
   for k,f in enumerate(t['factors']):
    poly=polynomial(f['polynomial']);mon=f['polynomial']
    if len(mon)==1 and mon[0][1]=='1':
     e=mon[0][0]
     if e==[1,0,0]:proof='exact hp.v_ne'
     elif e==[0,1,0]:proof='exact hp.N_ne'
     else:raise ValueError('unsupported monomial factor')
    else:
     m=[(e,c) for e,c in mon if e!=[0,0,0]];ct=[c for e,c in mon if e==[0,0,0]]
     if len(m)!=1 or m[0][1]!='1' or len(ct)!=1:raise ValueError('unsupported nonmonomial')
     a,b,d=m[0][0]
     if d not in [0,1]:raise ValueError('Y exponent')
     proof=f'simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv {a} {b} {2*d} (by decide) ({ct[0]}) n k'
    hs += [f'  have hf{k} : {poly.replace("N", "(v^n)").replace("Y", "(v^(2*k))")} ≠ 0 := by',f'    {proof}'];branches.append(f'exact hf{k}')
   ls += [f'theorem {name}_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :',f'    {name} v (v^n) (v^(2*k)) ≠ 0 := by','  have hp := ThirdSourceGuard811.projection_regular_at v hv n k']+hs+[f'  rw [{name}_factor]',"  repeat' first | apply mul_ne_zero | apply pow_ne_zero | "+' | '.join(branches+['norm_num']),f'#print axioms {name}_ne_at']
   invent.append(dict(kind=kind,node=t['node'],definition=name))
 ls += ['end','end JonesRec.Holonomic.PhysicalReductionOffset1BornOriginalGuards811'];dest=ROOT/'lean/JonesRec/Holonomic/PhysicalReductionOffset1BornOriginalGuards811.lean';dest.write_text('\n'.join(ls)+'\n');print(json.dumps(dict(path=str(dest),leaf_definitions=invent,factor_packet_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),kernel_checked=False)))
if __name__=='__main__':main()
