import json, hashlib
from pathlib import Path
root=Path(__file__).resolve().parents[2]
base=root/'out/holonomic_source/parallel_811'
paths=['actual_integrated_lower_symmetry_char0_recipe.json','actual_lower_symmetry_primitive_future_factor_recipe.json','actual_lower_symmetry_primitive_regularized_future_readout.json']
expected=['9ce001413134a3c449707c60e224cbb96cb4f877edce026bdc484f65f8c06e85','4cdc0ce4f5a9f350f65a5e8ab71d3369c6447266eda7c2ca3ba6b029e551b421','a45dc9ea650b1a9c778dd256804f786d8b350b164c317533cb7ea18fb1c299df']
for p,h in zip(paths,expected):
 assert hashlib.sha256((base/p).read_bytes()).hexdigest()==h, p
src,factor,future=[json.loads((base/p).read_text()) for p in paths]
rows=[0,1,4,5,8,9,14,15,18,19,20,21]
recipes=[r for r in src['recipes'] if r['row'] in rows]
assert [r['row'] for r in recipes]==rows
ids=sorted({fid for r in recipes for _,fid in r['original_second_primitive44']})
records={r['original_fraction_id']:r for r in factor['original_fraction_future_factor_records']}
lookup={i:j for j,i in enumerate(ids)}
zeros=[r['original_fraction_id'] for r in future['original_future_quotient_fractions2'] if not r['quotient_at_future_fraction2']['numerator'] and r['original_fraction_id'] in ids]
closed=[2,3,6,7,12,13,18,19,22,23,26,27,32,33]

def poly(p):
 terms=[]
 for ex,num,den in p:
  assert den=='1'
  terms.append(f'(({num} : ℤ) : K)*v^{ex[0]}*N^{ex[1]}*Y^{ex[2]}')
 return '+'.join(terms) if terms else '0'

def vector(xs): return '!['+','.join(map(str,xs))+']'
L=['import JonesRec.Holonomic.LowerSymmetryFutureSource811','', '/-! Original primitive coefficients for the twelve lower symmetry rows with','empty stored upper12. Each raw numerator and denominator is retained literally.','The future quotient is formed before its actual finite-source boundary is tested.']
for p in paths:L.append(f'{p}: SHA256 {hashlib.sha256((base/p).read_bytes()).hexdigest()}.')
L+=['-/','namespace JonesRec.Holonomic.LowerSymmetryFuturePrimitive811','open scoped BigOperators','open LowerSymmetryFutureSource811','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 2000000','',f'def originalRowID : Fin {len(rows)} → ℕ := {vector(rows)}',f'def originalFractionID : Fin {len(ids)} → ℕ := {vector(ids)}','']
for fid in ids:
 r=records[fid]
 original=src['literal_fraction_catalog'][fid]
 assert original['numerator']==r['original_numerator3'] and original['denominator']==r['original_denominator3']
 for name,key in [('literalNumerator','original_numerator3'),('literalDenominator','original_denominator3'),('literalQuotientNumerator','integral_future_factor_quotient_numerator3')]:
  L.append(f'def {name}{fid} (v N Y : K) : K := {poly(r[key])}')
L+=['']
for name,lit in [('originalNumerator','literalNumerator'),('originalDenominator','literalDenominator'),('quotientNumerator','literalQuotientNumerator')]:
 L.append(f'def {name} (v N Y : K) : Fin {len(ids)} → K := '+vector([f'{lit}{i} v N Y' for i in ids]))
L +=[f'def originalValue (v N Y : K) (i : Fin {len(ids)}) : K := originalNumerator v N Y i/originalDenominator v N Y i',f'def quotientValue (v N Y : K) (i : Fin {len(ids)}) : K := quotientNumerator v N Y i/originalDenominator v N Y i','']
for name,which in [('originalRow','originalValue'),('quotientRow','quotientValue')]:
 vals=[]
 for r in recipes:
  vals.append('fun c => '+'+'.join(f'(if c=({c} : Fin 44) then {which} v N Y {lookup[fid]} else 0)' for c,fid in r['original_second_primitive44']))
 L.append(f'def {name} (v N Y : K) : Fin 12 → Fin 44 → K := '+vector(vals))
L +=['',f'theorem original_numerator_factor (v N Y : K) (i : Fin {len(ids)}) :', '    originalNumerator v N Y i=(Y-v^2*N^2)*quotientNumerator v N Y i := by', '  fin_cases i <;> simp [originalNumerator,quotientNumerator,'+','.join(f'{x}{i}' for i in ids for x in ['literalNumerator','literalQuotientNumerator'])+'] <;> ring','',f'theorem original_value_factor (v N Y : K) (i : Fin {len(ids)}) :', '    originalValue v N Y i=(Y-v^2*N^2)*quotientValue v N Y i := by', '  unfold originalValue quotientValue','  rw [original_numerator_factor,mul_div_assoc]','', 'theorem original_row_factor (v N Y : K) (r : Fin 12) (c : Fin 44) :', '    originalRow v N Y r c=(Y-v^2*N^2)*quotientRow v N Y r c := by','  fin_cases r <;> simp [originalRow,quotientRow,original_value_factor,mul_add,mul_ite]','',f'def futureZeroFraction : Fin {len(zeros)} → Fin {len(ids)} := '+vector([lookup[x] for x in zeros]),'',f'theorem future_zero_value (v N : K) (i : Fin {len(zeros)}) :','    quotientValue v N (v^2*N^2) (futureZeroFraction i)=0 := by','  have hz : quotientNumerator v N (v^2*N^2) (futureZeroFraction i)=0 := by','    fin_cases i <;> simp [futureZeroFraction,quotientNumerator,'+','.join(f'literalQuotientNumerator{i}' for i in zeros)+'] <;> ring','  unfold quotientValue','  rw [hz,zero_div]','', 'def actualPrimitive (v : K) (n k2 k3 : ℕ) (r : Fin 12) : K :=','  dotProduct (originalRow v (v^n) ((v^k2)^2) r)','    (ThirdEndpointSource811.serializedSource44 v n k2 k3)','', 'def regularizedPrimitive (v : K) (n k2 k3 : ℕ) (r : Fin 12) : K :=','  dotProduct (quotientRow v (v^n) ((v^k2)^2) r)','    (regularizedSource44 v n k2 k3)','', 'theorem actual_primitive_in_box (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)','    (hk : k2 ≤ n) (r : Fin 12) :','    actualPrimitive v n k2 k3 r=regularizedPrimitive v n k2 k3 r := by','  unfold actualPrimitive regularizedPrimitive dotProduct','  apply Finset.sum_congr rfl','  intro c _','  rw [original_row_factor]', '  calc', '    _ = quotientRow v (v^n) ((v^k2)^2) r c*', '      (((v^k2)^2-v^2*(v^n)^2)*ThirdEndpointSource811.serializedSource44 v n k2 k3 c) := by ring', '    _ = _ := by rw [actual_regularized_source v n k2 k3 hk c]','', 'theorem actual_regularized_future_zero (v : K) (n k3 : ℕ) (r : Fin 12) :','    regularizedPrimitive v n (n+1) k3 r=0 := by']
# All finite support is kept in the original rows. No dense 44-case expansion.
for j,z in enumerate(zeros):
 L.append(f'  have hz{z} : quotientValue v (v^n) (v^2*(v^n)^2) {lookup[z]}=0 := future_zero_value v (v^n) {j}')
for j,c in enumerate(closed):
 L.append(f'  have hs{c} : regularizedSource44 v n (n+1) k3 {c}=0 := actual_regularized_future_closed v n k3 {j}')
L +=['  have hp : (v^(n+1))^2=v^2*(v^n)^2 := by rw [pow_succ]; ring','  unfold regularizedPrimitive dotProduct','  rw [hp]','  fin_cases r']
L.append('  all_goals simp [quotientRow,add_mul,Finset.sum_add_distrib,ite_mul,'+','.join('hz'+str(z) for z in zeros)+','+','.join('hs'+str(c) for c in closed)+',zero_mul,mul_zero,zero_add,add_zero]')
L+=['','#print axioms original_numerator_factor','#print axioms original_value_factor','#print axioms original_row_factor','#print axioms future_zero_value','#print axioms actual_primitive_in_box','#print axioms actual_regularized_future_zero','end','end JonesRec.Holonomic.LowerSymmetryFuturePrimitive811','']
p=root/'lean/JonesRec/Holonomic/LowerSymmetryFuturePrimitive811.lean'
p.write_text('\n'.join(L))
print(p,len(p.read_bytes()),'rows',len(rows),'fractions',len(ids),'zeros',len(zeros))
