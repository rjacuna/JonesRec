"""Replay unchanged terminal12 four-role balances with all original denominator guards.
Source contractions and their physical matrix bindings remain separate obligations.
"""
import hashlib,json,math
from fractions import Fraction
from pathlib import Path
from skein_811_offset1_literal_lean_export import polynomial
from skein_811_lower_coefficients import one,variables,plus,times,power,scale,divide
ROOT=Path(__file__).resolve().parents[2]
PIN='02c5cf2df8776d3ed61a4ef0f822aeb305761f04c2cafe6a94723a7857e78b0c'
def main():
 p=ROOT/'out/holonomic_source/parallel_811/actual_physical_e0_second_terminal_coefficient12.json';blob=p.read_bytes();assert hashlib.sha256(blob).hexdigest()==PIN;d=json.loads(blob)
 upper=json.loads((ROOT/'out/qholo/skein_811_upper_all12_denominator_diagnostic.json').read_text());fac=[{tuple(e):Fraction(int(n),int(q)) for e,n,q in ts} for ts in upper['factors']]
 def project(ts):
  out={}
  for e,n,q in ts:
   assert e[2]==0
   t=(e[0],e[1],e[3]);out[t]=out.get(t,Fraction(0))+Fraction(int(n),int(q))
  return {e:c for e,c in out.items() if c}
 ps=list(map(project,d['integer_polynomial_catalog']));rows=lambda p:[[list(e),str(c.numerator),str(c.denominator)] for e,c in sorted(p.items())]
 def mass(p):assert all(c.denominator==1 for c in p.values());return sum(abs(c.numerator) for c in p.values())
 def deg(p):return [max((e[i] for e in p),default=0) for i in range(3)]
 lines=['import JonesRec.Skein.K811PhysicalColorUpperDomain','import JonesRec.Holonomic.FirstFluxCommonDenominator','namespace JonesRec.Skein.K811PhysicalTerminalBalances','open K811PhysicalColorUpperSharedFractions','set_option maxHeartbeats 0','set_option maxRecDepth 100000','set_option linter.unusedSimpArgs false','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K']
 E=lambda x:f'(Recon.PolynomialCircuit.eval ![v,N,Z] {x})';simp='Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two'+''.join(',factor'+str(i) for i in range(len(fac)))
 for i,p in enumerate(ps):lines.append(f'def p{i} : Recon.PolynomialCircuit.Expr 3 := {polynomial(rows(p))}')
 def guard(i):
  rem=ps[i];ex=[]
  for f in fac:
   n=0
   while (q:=divide(rem,f)) is not None:rem=q;n+=1
   ex.append(n)
  assert set(rem)=={(0,0,0)},('unaccounted terminal guard',i,rem)
  c=rem[(0,0,0)];prod=f'(({c.numerator} : K)/({c.denominator} : K))';proof=f'(by norm_num : ({c.numerator} : K)/({c.denominator} : K) ≠ 0)'
  for k,n in enumerate(ex):
   if n:prod+=f'*{E("factor"+str(k))}^{n}';proof=f'(mul_ne_zero {proof} (pow_ne_zero {n} h.f{k}))'
  lines.extend([f'theorem denominator_ne{i} (v N Z : K) (h : UpperRegular v N Z) : {E("p"+str(i))} ≠ 0 := by',f'  have he : {E("p"+str(i))} = {prod} := by simp only [p{i},{simp}] <;> ring','  rw [he]',f'  exact {proof}',f'#print axioms denominator_ne{i}'])
 guarded=set()
 for r in d['comparisons12']:
  j=r['column'];D=r['common_denominator'];expr='(.int 0)';total={};bound=0;ds=[0]*3;fracs=[]
  for k,t in enumerate(r['signed_contracted_roles4']):
   n,b,q=[t[x] for x in ['signed_numerator','denominator','common_quotient']]
   if b not in guarded:guard(b);guarded.add(b)
   prod=times(ps[b],ps[q]);assert prod==ps[D];diff=plus(prod,scale(ps[D],-1));L=1+max([x+y for x,y in zip(deg(ps[b]),deg(ps[q]))]+deg(ps[D]));B=2**((mass(ps[b])*mass(ps[q])+mass(ps[D])).bit_length()+20)
   cn=f'clearing{j}_{k}';lines += [f'def {cn} : Recon.PolynomialCircuit.Expr 3 := .add (.mul p{b} p{q}) (.mul (.int (-1)) p{D})',f'theorem {cn}_zero {{R : Type*}} [CommRing R] (xs : Fin 3 → R) : Recon.PolynomialCircuit.eval xs {cn} = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound {cn} {L} {B} [{B}] 0 (by decide +kernel) xs',f'theorem common_product{j}_{k} (v N Z : K) : {E("p"+str(b))}*{E("p"+str(q))}={E("p"+str(D))} := by','  apply sub_eq_zero.mp',f'  simpa only [{cn},Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using {cn}_zero ![v,N,Z]']
   expr=f'(.add {expr} (.mul p{n} p{q}))';total=plus(total,times(ps[n],ps[q]));bound+=mass(ps[n])*mass(ps[q]);ds=[max(x,a+b) for x,a,b in zip(ds,deg(ps[n]),deg(ps[q]))];fracs.append((n,b,q))
  assert not total
  if D not in guarded:guard(D);guarded.add(D)
  cn=f'combined{j}';L=1+max(ds);B=2**(bound.bit_length()+20);lines += [f'def {cn} : Recon.PolynomialCircuit.Expr 3 := {expr}',f'theorem {cn}_zero {{R : Type*}} [CommRing R] (xs : Fin 3 → R) : Recon.PolynomialCircuit.eval xs {cn} = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound {cn} {L} {B} [{B}] 0 (by decide +kernel) xs']
  sm='0'
  for n,b,q in fracs:sm=f'({sm}+{E("p"+str(n))}/{E("p"+str(b))})'
  lines += [f'theorem balance{j} (v N Z : K) (h : UpperRegular v N Z) : {sm} = 0 := by',f'  have hc := denominator_ne{D} v N Z h']
  for k,(n,b,q) in enumerate(fracs):lines.append(f'  have hs{k} := Holonomic.FirstFluxCommonDenominator.fraction {E("p"+str(n))} {E("p"+str(b))} {E("p"+str(q))} {E("p"+str(D))} (denominator_ne{b} v N Z h) hc (common_product{j}_{k} v N Z)')
  lines+=['  rw ['+','.join(f'hs{k}' for k in range(4) if fracs[k][:2] not in [x[:2] for x in fracs[:k]])+']','  calc',f'    _ = {E(cn)}/{E("p"+str(D))} := by simp only [{cn},Recon.PolynomialCircuit.eval] <;> ring',f'    _ = 0 := by rw [{cn}_zero,zero_div]',f'#print axioms balance{j}']
 lines+=['end','end JonesRec.Skein.K811PhysicalTerminalBalances'];dest=ROOT/'lean/JonesRec/Skein/K811PhysicalTerminalBalances.lean';dest.write_text('\n'.join(lines)+'\n');print(dest)
if __name__=='__main__':main()
