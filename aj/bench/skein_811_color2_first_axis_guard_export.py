"""Original127 denominator factor identities and actual-domain guard banks.
Each finite case changes to a single literal entry before polynomial expansion.
"""
from pathlib import Path
import json,re,hashlib
R=Path(__file__).resolve().parents[2];packet=R/'out/holonomic_source/parallel_811/skein_811_color2_first_axis_all_guard_factors.json';d=json.loads(packet.read_text());old=json.loads((packet.parent/'skein_811_color2_first_axis_guard_factors.json').read_text());assert d['factor_leaves']==old['factor_leaves'];records=[]
for c in [1,2,3]:
 mod='JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C'+str(c)+('Split.Data'if c==3 else'')
 ns='K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C'+str(c)+('Split'if c==3 else'')
 src=R/('lean/'+mod.replace('.','/')+'.lean');text=src.read_text();defs={n:t for n,t in re.findall(r'^def (\w+) : Expr 4 := (.*)$',text,re.M)}
 def deps(n,seen=None):
  seen=set()if seen is None else seen
  if n in seen:return seen
  seen.add(n)
  for child in re.findall(r'\bp\d+(?:_chunk\d+)?\b',defs[n]):deps(child,seen)
  return seen
 for kind in ['original','denominator','common']:
  rows=[r for r in d['original_guard_rows']if r['component']==c and r['kind']==kind];count=len(rows);assert [r['address']for r in rows]==list(range(count));assert all(r['unit'][1]=='1'and r['unit'][0]in ['1','-1']for r in rows)
  bank={'original':'originalSourceFactorGuards','denominator':'originalDenominatorCircuits','common':'originalCommon'}[kind]
  refs=[re.search(r'^def originalCommon : Expr 4 := (.*)$',text,re.M)[1]]if kind=='common'else re.search(r'^def '+bank+r' : Fin \d+ → Expr 4 := !\[(.*)\]$',text,re.M)[1].split(', ')
  assert len(refs)==count
  name=f'K811Color2FirstAxisC{c}{kind.title()}Guards811'
  def product(r):
   out=f'({r["unit"][0]} : K)'
   for i,k in r['factors']:out+=f' * (factorValue v N X Y {i})^{k}'
   return out
  prods=[product(r)for r in rows]
  L=[f'import {mod}','import JonesRec.Skein.K811Color2FirstAxisFactorDomain811',f'namespace JonesRec.Skein.{name}','open K811Color2FirstAxisFactorDomain811 Recon.PolynomialCircuit','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 2000000','set_option maxRecDepth 100000',f'def guardProduct (v N X Y : K) : Fin {count} → K := ![{", ".join(prods)}]']
  lhs=lambda r: f'eval ![v,N,X,Y] ({ns}.{bank} {r})'if kind!='common'else f'eval ![v,N,X,Y] {ns}.originalCommon'
  L +=[f'theorem factorization (v N X Y : K) (r : Fin {count}) :',f'    {lhs("r")} = guardProduct v N X Y r := by','  fin_cases r']
  for ref,prod in zip(refs,prods):
   ds=','.join(ns+'.'+n for n in sorted(deps(ref)))
   L +=[f'  · change eval ![v,N,X,Y] {ns}.{ref} = {prod}',f'    simp [{ds},eval,factorValue]','    all_goals ring']
  L +=[f'theorem original_nonzero (v N X Y : K)',f'    (hF : ∀ i, factorValue v N X Y i≠0) (r : Fin {count}) :',f'    {lhs("r")}≠0 := by',('  rw [factorization v N X Y r]' if kind=='common' else '  rw [factorization]'),'  fin_cases r']
  for r,prod in zip(rows,prods):
   proof='(by norm_num : ('+r['unit'][0]+' : K)≠0)'
   for i,k in r['factors']:proof=f'(mul_ne_zero {proof} (pow_ne_zero {k} (hF {i})))'
   L +=[f'  · change {prod}≠0',f'    exact {proof}']
  L +=[f'theorem actual_nonzero (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)',f'    (h1 : k1<n) (h2 : k2≤n) (r : Fin {count}) :',f'    {lhs("r").replace("v,N,X,Y","v,v^n,(v^k1)^2,(v^k2)^2")}≠0 :=',f'  original_nonzero _ _ _ _ (actual_factor_nonzero v n k1 k2 h1 h2) r','#print axioms factorization','#print axioms original_nonzero','#print axioms actual_nonzero','end',f'end JonesRec.Skein.{name}']
  out=R/f'lean/JonesRec/Skein/{name}.lean';s='\n'.join(L)+'\n'
  if out.exists():assert out.read_text()==s,'Existing guard source drift'
  else:out.write_text(s)
  records.append(dict(module=name,component=c,kind=kind,count=count,path=str(out.relative_to(R)),sha256=hashlib.sha256(s.encode()).hexdigest()))
p=R/'out/qholo/skein_811_color2_first_axis_guard_manifest.json';p.write_text(json.dumps(dict(schema='811.color2.first.axis.original.guard.kernel.input.v1',input_sha256=hashlib.sha256(packet.read_bytes()).hexdigest(),records=records,kernel_passed=False,ann_all_proved=False),indent=2)+'\n');print(json.dumps(dict(modules=len(records),addresses=sum(r['count']for r in records),manifest=str(p))))
