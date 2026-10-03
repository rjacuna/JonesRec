"""Exact field transport of checked factor-lcm lower polynomial identities."""
import json,math
from fractions import Fraction
from pathlib import Path
from skein_811_lower_coefficients import one,variables,plus,times,power,scale,divide
ROOT=Path(__file__).resolve().parents[2]
def main():
 data=json.loads((ROOT/'out/qholo/skein_811_lower_shared_denominator_diagnostic.json').read_text());V,N,Z=(variables[x] for x in ['v','N','Z'])
 vsqN=times(power(V,2),N);v4N2=times(power(V,4),power(N,2));v3N2=times(power(V,3),power(N,2))
 factors=[N,V,plus(vsqN,scale(one,-1)),plus(vsqN,one),plus(times(v4N2,Z),scale(one,-1)),plus(scale(Z,2),scale(one,-1)),plus(v3N2,scale(one,-1)),plus(v3N2,one),plus(plus(one,scale(power(V,2),-1)),v4N2),plus(plus(plus(one,scale(power(N,2),-1)),scale(times(power(V,2),power(N,2)),-1)),times(power(V,4),power(N,4))),plus(v4N2,scale(one,-2)),plus(times(V,N),scale(one,-1)),plus(times(V,N),one)]
 faclean=['N','v','(-1+v^2*N)','(1+v^2*N)','(-1+v^4*N^2*Z)','(-1+2*Z)','(-1+v^3*N^2)','(1+v^3*N^2)','(1-v^2+v^4*N^2)','(1-N^2-v^2*N^2+v^4*N^4)','(-2+v^4*N^2)','(v*N-1)','(v*N+1)']
 lines=['import JonesRec.Skein.K811PhysicalColorLowerSharedPolynomial','import JonesRec.Skein.K811PhysicalColorLowerDomain','import JonesRec.Holonomic.FirstFluxCommonDenominator','namespace JonesRec.Skein.K811PhysicalColorLowerSharedFractions','open K811PhysicalColorLowerSharedPolynomial K811PhysicalColorLowerCoefficients K811PhysicalColorLowerDomain','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K']
 E=lambda x:f'(Recon.PolynomialCircuit.eval ![v,N,Z] {x})'
 def product(unit,ps):
  c=Fraction(*map(int,unit));expr=f'(({c.numerator} : K)/({c.denominator} : K))';proof=f'(by norm_num : ({c.numerator} : K)/({c.denominator} : K) ≠ 0)'
  for i,n in enumerate(ps):
   if n:expr+=f'*{faclean[i]}^{n}';proof=f'(mul_ne_zero {proof} (pow_ne_zero {n} (by simpa [sub_eq_add_neg] using h.f{i})))'
  return expr,proof
 for r in data['relations']:
  j=r['lower_slot'];common={tuple(e):Fraction(int(n),int(d)) for e,n,d in r['common_denominator']};fp=one
  for f,n in zip(factors,r['factor_powers']):fp=times(fp,power(f,n))
  unit=divide(common,fp)
  if unit is None or set(unit)!={(0,0,0)}:raise ValueError('bad common factor unit')
  unit=unit[(0,0,0)];expr,proof=product([str(unit.numerator),str(unit.denominator)],r['factor_powers']);cn=f'common{j}'
  lines += [f'theorem common_ne{j} (v N Z : K) (h : LowerRegular v N Z) : {E(cn)} ≠ 0 := by',f'  have he : {E(cn)} = {expr} := by',f'    simp only [{cn},Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring','  rw [he]',f'  exact {proof}',f'#print axioms common_ne{j}']
  quotients=[]
  for i,t in enumerate(r['terms']):
   dn=f'denominator{j}_{i}';nu=f'numerator{j}_{i}';mu=f'multiplier{j}_{i}';expr,proof=product(t['original_denominator_unit'],t['factor_powers'])
   lines += [f'theorem denominator_ne{j}_{i} (v N Z : K) (h : LowerRegular v N Z) : {E(dn)} ≠ 0 := by',f'  have he : {E(dn)} = {expr} := by',f'    simp only [{dn},Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring','  rw [he]',f'  exact {proof}',f'theorem common_product{j}_{i} (v N Z : K) : {E(dn)}*{E(mu)} = {E(cn)} := by',f'  have hh := clearing{j}_{i}_zero ![v,N,Z]',f'  apply sub_eq_zero.mp',f'  simpa only [clearing{j}_{i},Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hh',f'#print axioms denominator_ne{j}_{i}',f'#print axioms common_product{j}_{i}']
   quotients.append(f'{E(nu)}/{E(dn)}')
  sumexpr='0'
  for q in quotients:sumexpr=f'({sumexpr}+{q})'
  lines += [f'theorem fraction_sum_zero{j} (v N Z : K) (h : LowerRegular v N Z) : {sumexpr} = 0 := by',f'  have hc := common_ne{j} v N Z h']
  for i,t in enumerate(r['terms']):lines.append(f'  have hs{i} := Holonomic.FirstFluxCommonDenominator.fraction {E(f"numerator{j}_{i}")} {E(f"denominator{j}_{i}")} {E(f"multiplier{j}_{i}")} {E(cn)} (denominator_ne{j}_{i} v N Z h) hc (common_product{j}_{i} v N Z)')
  if quotients:
   lines.append('  rw ['+','.join(f'hs{i}' for i in range(len(quotients)))+']');lines += ['  calc',f'    _ = {E(f"combined{j}")}/{E(cn)} := by',f'      simp only [combined{j},Recon.PolynomialCircuit.eval]', '      ring',f'    _ = 0 := by rw [combined{j}_zero,zero_div]']
  else:lines.append('  rfl')
  lines.append(f'#print axioms fraction_sum_zero{j}')
 lines += ['end','end JonesRec.Skein.K811PhysicalColorLowerSharedFractions'];p=ROOT/'lean/JonesRec/Skein/K811PhysicalColorLowerSharedFractions.lean';p.write_text('\n'.join(lines)+'\n');print(p)
if __name__=='__main__':main()
