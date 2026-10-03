"""Literal term transport of actual upper12, preserving source quantum/recovery pieces."""
import json,re
from fractions import Fraction
from pathlib import Path
from skein_811_upper_shared_denominator import polynomial_defs,exprpoly
from skein_811_lower_coefficients import one,variables,plus,times,power,scale
from skein_811_offset1_literal_lean_export import polynomial
ROOT=Path(__file__).resolve().parents[2]
def main():
 d=json.loads((ROOT/'out/qholo/skein_811_upper_all12_denominator_diagnostic.json').read_text());src=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveTopCoefficients811/Data.lean';defs=polynomial_defs(src);raw=src.read_text();recipe=(ROOT/'lean/JonesRec/Holonomic/TerminalFirstRecipes811.lean').read_text();rd={n:exprpoly(x) for n,x in re.findall(r'^def (original(?:Numerator|Denominator)(?:66|67|68|69|70)) : Expr 3 := ([^\n]+)$',recipe,re.M)}
 V,N,Z=[variables[k] for k in ['v','N','Z']];v2=power(V,2);n2=power(N,2);odd=plus(times(power(V,6),power(N,4)),scale(one,-1))
 prim={'constantN':scale(odd,-1),'constantD':times(times(power(V,5),power(N,4)),plus(v2,scale(one,-1))),'mixedN':odd,'mixedD':times(power(V,9),power(N,6)),'childN':times(times(v2,n2),plus(v2,scale(one,-1))),'childD':odd,'faceN':scale(times(times(plus(v2,scale(one,-1)),plus(one,times(v2,n2))),plus(times(times(v2,n2),Z),scale(one,-1))),-1),'faceD':times(times(V,plus(times(power(V,4),n2),scale(one,-1))),plus(times(times(power(V,4),n2),Z),scale(one,-1)))}
 lines=['import JonesRec.Skein.K811PhysicalColorUpperModel','import JonesRec.Skein.K811PhysicalColorUpperDomain','import JonesRec.Skein.K811PhysicalOffset1Literals','namespace JonesRec.Skein.K811PhysicalColorUpperActualLiterals','open K811PhysicalColorUpperSharedPolynomial K811PhysicalColorUpperSharedFractions K811PhysicalColorUpperModel','open Holonomic.PhysicalSecondCreatedPrefix811 Holonomic.TerminalFirstRecipes811','open K811PhysicalOffset1Literals','set_option maxHeartbeats 0','set_option maxRecDepth 100000','set_option linter.unusedSimpArgs false','set_option linter.unnecessarySeqFocus false','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K']
 for n,p in prim.items():lines.append(f'def {n} : Recon.PolynomialCircuit.Expr 3 := {polynomial([[list(e),str(c.numerator),str(c.denominator)] for e,c in sorted(p.items())])}')
 E=lambda x:f'(Recon.PolynomialCircuit.eval ![v,N,Z] {x})'
 simp='Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two'
 lines += [f'theorem face_binding (v N Z : K) (hv : v ≠ 0) : {E("faceN")}/{E("faceD")} = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z := by','  have he : v-v⁻¹=(v^2-1)/v := by field_simp <;> ring',f'  have hN : {E("faceN")} = -((v^2-1)*(1+v^2*N^2)*(v^2*N^2*Z-1)) := by simp only [faceN,{simp}] <;> ring',f'  have hD : {E("faceD")} = v*((v^4*N^2-1)*(v^4*N^2*Z-1)) := by simp only [faceD,{simp}] <;> ring','  rw [hN,hD]','  unfold Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient','  rw [he]','  simp only [div_eq_mul_inv,mul_inv_rev]','  ring', '#print axioms face_binding']
 lines += [f'theorem child_binding (v N Z : K) (h : UpperRegular v N Z) : {E("childN")}/{E("childD")} = childRational v N := by',f'  have hv : v ≠ 0 := by convert h.f1 using 1 <;> simp only [factor1,{simp}] <;> ring',f'  have hn : N ≠ 0 := by convert h.f0 using 1 <;> simp only [factor0,{simp}] <;> ring',f'  have hm : v^3*N^2-1 ≠ 0 := by convert h.f6 using 1 <;> simp only [factor6,{simp}] <;> ring',f'  have hp : v^3*N^2+1 ≠ 0 := by convert h.f7 using 1 <;> simp only [factor7,{simp}] <;> ring','  have hd : v^6*N^4-1 ≠ 0 := by','    have he : v^6*N^4-1=(v^3*N^2-1)*(v^3*N^2+1) := by ring','    rw [he]; exact mul_ne_zero hm hp',f'  have eN : {E("childN")} = v^2*N^2*(v^2-1) := by simp only [childN,{simp}] <;> ring',f'  have eD : {E("childD")} = v^6*N^4-1 := by simp only [childD,{simp}] <;> ring','  rw [eN,eD]','  unfold childRational','  field_simp [hv,hn,hd] <;> ring', '#print axioms child_binding']
 for pre in ['constant','mixed']:
  lines += [f'theorem {pre}_binding (v N Z : K) : {E(pre+"N")}/{E(pre+"D")} = {pre}Coefficient v N := by',f'  unfold {pre}Coefficient','  apply congrArg₂ (fun x y : K => x/y)',f'  · simp only [{pre}N,{simp}] <;> ring',f'  · simp only [{pre}D,{simp}] <;> ring']
 # The large terms bind via polynomial equality, before any rational cancellation.
 for r in d['relations']:
  j=r['upper_slot'];source_terms=[]
  for i,t in enumerate(r['terms']):
   role=t['role'];nu=f'numerator{j}_{i}';de=f'denominator{j}_{i}'
   if role=='canonical':
    a,b=re.search(rf'^def targetValue{j} \(v N Z : K\) : K := (poly\d+) v N 1 Z/(poly\d+) v N 1 Z',raw,re.M).groups();s=f'Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue{j} v N Z';names=[n for n in defs if n==a or n==b or n.startswith(a+'part') or n.startswith(b+'part')]
    proof=[f'  simp only [{nu},{de},Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue{j},'+','.join('Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.'+n for n in names)+f',{simp},div_eq_mul_inv]','  apply congrArg₂ (fun x y : K => x*y)','  · ring','  · apply congrArg (fun x : K => x⁻¹)','    ring']
   elif role=='literal':
    fid=r['literal_fraction'];s=f'-(Recon.RationalCircuit.eval ![v,N,Z] (originalInput {162+j}))'
    proof=[f'  change {E(nu)}/{E(de)} = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction{fid})',f'  have hN : {E(nu)} = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator{fid}) := by',f'    simp only [{nu},K811PhysicalOffset1Literals.numerator{fid},Recon.RationalCircuit.eval,{simp}] <;> ring',f'  have hD : {E(de)} = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator{fid} := by',f'    simp only [{de},K811PhysicalOffset1Literals.denominator{fid},Recon.RationalCircuit.eval,{simp}] <;> ring','  rw [hN,hD]',f'  simp only [K811PhysicalOffset1Literals.fraction{fid},Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]']

   else:
    base='mixedCoefficient v N' if role=='mixed' else 'childRational v N' if role=='child' else f'-(constantCoefficient v N)*originalValue v N 1 {role[8:]}'
    s=f'Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*({base})'
    if role=='mixed':bn,bd='mixedN','mixedD'
    elif role=='child':bn,bd='childN','childD'
    else:
     k=role[8:];bn=f'(.mul (.int (-1)) (.mul constantN originalNumerator{k}))';bd=f'(.mul constantD originalDenominator{k})'
    # Recovery recipes use v,N,1, so their polynomial circuits are embedded at X=1.
    if role.startswith('recovery'):
     k=role[8:]
     for kind in ['Numerator','Denominator']:
      name=f'recipe{kind}{j}_{i}';p=rd['original'+kind+k];lines.append(f'def {name} : Recon.PolynomialCircuit.Expr 3 := {polynomial([[list(e),str(c.numerator),str(c.denominator)] for e,c in sorted(p.items())])}')
     bn=f'(.mul (.int (-1)) (.mul constantN recipeNumerator{j}_{i}))';bd=f'(.mul constantD recipeDenominator{j}_{i})'
    lines += [f'theorem leafN{j}_{i} (v N Z : K) : {E(nu)} = {E("faceN")}*{E(bn)} := by',f'  simp only [{nu},faceN,{bn.split()[0][1:] if False else "constantN"},mixedN,childN'+(f',recipeNumerator{j}_{i}' if role.startswith('recovery') else '')+f',{simp}] <;> ring',f'theorem leafD{j}_{i} (v N Z : K) : {E(de)} = {E("faceD")}*{E(bd)} := by',f'  simp only [{de},faceD,constantD,mixedD,childD'+(f',recipeDenominator{j}_{i}' if role.startswith('recovery') else '')+f',{simp}] <;> ring']
    proof=[f'  rw [leafN{j}_{i},leafD{j}_{i},mul_div_mul_comm,face_binding v N Z hv]','  congr 1']
    if role=='child':proof+=['  exact child_binding v N Z h']
    elif role=='mixed':proof += ['  exact mixed_binding v N Z']
    else:
     k=role[8:];proof += [f'  have eR : originalValue v N 1 {k} = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator{k} / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator{k} := by rfl',f'  have eN : {E(f"recipeNumerator{j}_{i}")} = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator{k} := by',f'    simp only [recipeNumerator{j}_{i},originalNumerator{k},{simp}] <;> ring',f'  have eD : {E(f"recipeDenominator{j}_{i}")} = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator{k} := by',f'    simp only [recipeDenominator{j}_{i},originalDenominator{k},{simp}] <;> ring',f'  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]',f'  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]', '  ring']

   lines += [f'theorem term_binding{j}_{i} (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : {E(nu)}/{E(de)} = {s} := by']+proof+[f'#print axioms term_binding{j}_{i}'];source_terms.append(s)
  sm='0'
  for x in source_terms:sm=f'({sm}+{x})'
  core=['mixedCoefficient v N-constantCoefficient v N*originalValue v N 1 66','0','mixedCoefficient v N-constantCoefficient v N*originalValue v N 1 66','-(constantCoefficient v N)*(originalValue v N 1 67+originalValue v N 1 69)','0','childRational v N-constantCoefficient v N*(originalValue v N 1 68+originalValue v N 1 70)'][j//2]
  expr=f'Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue{j} v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*({core})'
  rhs=f'Recon.RationalCircuit.eval ![v,N,Z] (originalInput {162+j})'
  lines += [f'theorem upper_literal{j} (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z {j} = {rhs} := by',f'  have hh := fraction_sum_zero{j} v N Z h','  rw ['+','.join(f'term_binding{j}_{i} v N Z h hv' for i in range(len(source_terms)))+'] at hh']
  if r['literal_fraction'] is None:
   lines += [f'  have hi : originalInput {162+j} = .int 0 := rfl','  rw [hi]','  simp only [Recon.RationalCircuit.eval,Int.cast_zero]'];rhs='0'
  lines += ['  apply sub_eq_zero.mp',f'  change ({expr}) - ({rhs}) = 0','  convert hh using 1 <;> ring',f'#print axioms upper_literal{j}']
 lines+=['end','end JonesRec.Skein.K811PhysicalColorUpperActualLiterals'];p=ROOT/'lean/JonesRec/Skein/K811PhysicalColorUpperActualLiterals.lean';p.write_text('\n'.join(lines)+'\n');print(p)
if __name__=='__main__':main()
