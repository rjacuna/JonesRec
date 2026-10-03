"""Field transport for exact upper polynomial identities; retains each leaf guard."""
import json
from fractions import Fraction
from pathlib import Path
from skein_811_offset1_literal_lean_export import polynomial
from skein_811_lower_coefficients import one,times,power,divide
ROOT=Path(__file__).resolve().parents[2]
def main():
 d=json.loads((ROOT/'out/qholo/skein_811_upper_all12_denominator_diagnostic.json').read_text());fac=[{tuple(e):Fraction(int(n),int(q)) for e,n,q in ts} for ts in d['factors']]
 lines=['import JonesRec.Skein.K811PhysicalColorUpperSharedPolynomial','import JonesRec.Holonomic.FirstFluxCommonDenominator','namespace JonesRec.Skein.K811PhysicalColorUpperSharedFractions','open K811PhysicalColorUpperSharedPolynomial','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K']
 E=lambda x:f'(Recon.PolynomialCircuit.eval ![v,N,Z] {x})'
 for i,f in enumerate(d['factors']):lines.append(f'def factor{i} : Recon.PolynomialCircuit.Expr 3 := {polynomial(f)}')
 lines+=['structure UpperRegular (v N Z : K) : Prop where']+[f'  f{i} : {E("factor"+str(i))} ≠ 0' for i in range(len(fac))]
 def product(unit,ps):
  c=Fraction(*map(int,unit));ex=f'(({c.numerator} : K)/({c.denominator} : K))';pr=f'(by norm_num : ({c.numerator} : K)/({c.denominator} : K) ≠ 0)'
  for i,n in enumerate(ps):
   if n:ex+=f'*{E("factor"+str(i))}^{n}';pr=f'(mul_ne_zero {pr} (pow_ne_zero {n} h.f{i}))'
  return ex,pr
 simp='Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two'+''.join(',factor'+str(i) for i in range(len(fac)))
 for r in d['relations']:
  j=r['upper_slot'];common={tuple(e):Fraction(int(n),int(q)) for e,n,q in r['common_denominator']};fp=one
  for f,n in zip(fac,r['factor_powers']):fp=times(fp,power(f,n))
  unit=divide(common,fp);assert set(unit)=={(0,0,0)};u=unit[(0,0,0)];ex,pr=product([str(u.numerator),str(u.denominator)],r['factor_powers']);cn=f'common{j}'
  lines += [f'theorem common_ne{j} (v N Z : K) (h : UpperRegular v N Z) : {E(cn)} ≠ 0 := by',f'  have he : {E(cn)} = {ex} := by',f'    simp only [{cn},{simp}] <;> ring','  rw [he]',f'  exact {pr}',f'#print axioms common_ne{j}']
  qs=[]
  for i,t in enumerate(r['terms']):
   dn=f'denominator{j}_{i}';nu=f'numerator{j}_{i}';mu=f'multiplier{j}_{i}';ex,pr=product(t['original_denominator_unit'],t['factor_powers']);qs.append(f'{E(nu)}/{E(dn)}')
   lines += [f'theorem denominator_ne{j}_{i} (v N Z : K) (h : UpperRegular v N Z) : {E(dn)} ≠ 0 := by',f'  have he : {E(dn)} = {ex} := by',f'    simp only [{dn},{simp}] <;> ring','  rw [he]',f'  exact {pr}',f'theorem common_product{j}_{i} (v N Z : K) : {E(dn)}*{E(mu)} = {E(cn)} := by',f'  have hh := clearing{j}_{i}_zero ![v,N,Z]','  apply sub_eq_zero.mp',f'  simpa only [clearing{j}_{i},Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh',f'#print axioms denominator_ne{j}_{i}',f'#print axioms common_product{j}_{i}']
  sm='0'
  for q in qs:sm=f'({sm}+{q})'
  lines += [f'theorem fraction_sum_zero{j} (v N Z : K) (h : UpperRegular v N Z) : {sm} = 0 := by',f'  have hc := common_ne{j} v N Z h']
  for i,t in enumerate(r['terms']):lines.append(f'  have hs{i} := Holonomic.FirstFluxCommonDenominator.fraction {E(f"numerator{j}_{i}")} {E(f"denominator{j}_{i}")} {E(f"multiplier{j}_{i}")} {E(cn)} (denominator_ne{j}_{i} v N Z h) hc (common_product{j}_{i} v N Z)')
  lines += ['  rw ['+','.join(f'hs{i}' for i in range(len(qs)))+']','  calc',f'    _ = {E(f"combined{j}")}/{E(cn)} := by',f'      simp only [combined{j},Recon.PolynomialCircuit.eval]','      ring',f'    _ = 0 := by rw [combined{j}_zero,zero_div]',f'#print axioms fraction_sum_zero{j}']
 lines+=['end','end JonesRec.Skein.K811PhysicalColorUpperSharedFractions'];p=ROOT/'lean/JonesRec/Skein/K811PhysicalColorUpperSharedFractions.lean';p.write_text('\n'.join(lines)+'\n');print(p)
if __name__=='__main__':main()
