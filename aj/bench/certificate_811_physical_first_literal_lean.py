"""Emit/check literal original firstC44 bindings from the frozen nested artifact.

Only eleven bounded algebra/source proofs are generated. Run Lean through
aj/memory_guard.py separately; this script does not launch a compiler.
"""
from pathlib import Path
import json,hashlib
root=Path(__file__).resolve().parents[2];source=root/'out/holonomic_source/parallel_811/actual_physical_first_C44_original_compact_comparison.json';b=source.read_bytes();assert hashlib.sha256(b).hexdigest()=='d17e774d81c46551ef348cd25410d6bc05e1d0cc70d32533d0cae4b0746f90a5';r=json.loads(b)
full_path=root/'out/holonomic_source/parallel_811/actual_physical_e0_pullback_char0_recipe.json'
full_bytes=full_path.read_bytes()
assert hashlib.sha256(full_bytes).hexdigest()=='2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff'
full=json.loads(full_bytes)
assert r['original_first_C44_sparse36']==full['original_first_C44_row0_nested']
expected_outer=[
 {'integrated_index_power':0,'coefficient':{'numerator':[[[0,0,0],'-1','1']],'denominator':[[[4,2,0],'1','1']]}},
 {'integrated_index_power':1,'coefficient':{'numerator':[[[0,0,0],'1','1']],'denominator':[[[0,0,0],'1','1']]}}]
for comparison in r['comparisons3']:
 assert comparison['original_nested_fraction']['denominator']==expected_outer
pattern=[0,1,0,1,0,1,None,0,1,None,2]
expected=[[i,pattern[i//4]] for i in range(44) if pattern[i//4] is not None]
assert r['exact_original36_to_compact3_map']==expected
old=dict(r['original_first_C44_sparse36'])
assert len(old)==36
reps={c['kind']:c['original_nested_fraction'] for c in r['comparisons3']}
assert len(reps)==3
for i,k in expected:assert old[i]==reps[k]
def poly(xs):
 ts=[]
 for e,a,d in xs:
  assert d=='1'
  ms=[f'{x}^{n}' for x,n in zip(['v','N','Z'],e) if n];m='*'.join(ms) or '1';ts.append(f'({a} : K)*{m}')
 return ' + '.join(ts) or '0'
s='''import JonesRec.Holonomic.PhysicalColorCompact811

/-! Literal nested firstC44 physical fractions. The three distinct original
expressions and their36-coordinate pattern are retained; all coefficient
cancellations are proved in the kernel before applying actual source laws. -/
namespace JonesRec.Holonomic.PhysicalFirstLiteral811
open QSeries QSeries.RacahNewton FirstAxisColorOne811 PhysicalColorCompact811 ChannelState811Rational
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
'''
for c in r['comparisons3']:
 k=c['kind'];o=c['original_nested_fraction'];assert len(o['numerator'])==2
 for j,t in enumerate(o['numerator']):
  assert t['integrated_index_power']==j
  for tag in ['numerator','denominator']:
   s+=f'\ndef {tag}{k}_{j} (v N Z : K) : K :=\n  {poly(t["coefficient"][tag])}\n'
 for j in [0,1]:
  a,b=[(8,6),(12,8),(3,2)][k];a+=2*j;b+=2*j
  factor=f'v^{a}*N^{b}*(v^4*N^2-1)*'+('(v^6*N^4-1)*' if k==2 else '')+'(v^4*N^2*Z-1)'
  s+=f'\ntheorem denominator{k}_{j}_factor (v N Z : K) :\n  denominator{k}_{j} v N Z = {factor} := by\n  unfold denominator{k}_{j}\n  ring\n'
 # Outer denominator exactly -1/(v4N2)+Y (assert original JSON)
 assert o['denominator']==r['comparisons3'][0]['original_nested_fraction']['denominator']
 s+=f'\ndef original{k} (v N Y Z : K) : K :=\n  (numerator{k}_0 v N Z / denominator{k}_0 v N Z +\n    (numerator{k}_1 v N Z / denominator{k}_1 v N Z)*Y)/(-1/(v^4*N^2)+Y)\n'
 target=['remainingColor v N Y Z * c0 v N','remainingColor v N Y Z * c1 v N','commonChild v N Y Z'][k]
 s+=f'''\ntheorem original{k}_eq (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hT : v^4*N^2-1 ≠ 0) (hC : v^6*N^4-1 ≠ 0)
    (hY : v^4*N^2*Y-1 ≠ 0) (hZ : v^4*N^2*Z-1 ≠ 0) :
    original{k} v N Y Z = {target} := by
  have ha : v^4*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  have hd : Y-(v^4*N^2)⁻¹ ≠ 0 := by
    intro h
    apply hY
    rw [sub_eq_zero.mp h,mul_inv_cancel₀ ha,sub_self]
  have hd' : -(v^4*N^2)⁻¹+Y ≠ 0 := by convert hd using 1 <;> ring
  have hYZ : 1-v^4*N^2*Z-v^4*N^2*Y+v^8*N^4*Z*Y ≠ 0 := by
    convert mul_ne_zero hZ hY using 1 <;> ring
  unfold original{k}
  rw [denominator{k}_0_factor,denominator{k}_1_factor]
'''
 if k==1:s+='  rw [residue_exported v N hv hN]\n'
 s+=f'  unfold numerator{k}_0 numerator{k}_1 '+('commonChild colorEdge' if k==2 else 'remainingColor colorEdge'+(' c0' if k==0 else ''))+'\n  simp only [zpow_neg,zpow_ofNat]\n  field_simp [hv,hN,hT,hC,hY,hZ,ha,hd,hd\',hYZ]\n  all_goals ring_nf at hYZ hY hZ hT hC ⊢\n  all_goals field_simp [hYZ,hY,hZ,hT,hC]\n  all_goals ring\n'
s+='''
def originalRow (v N Y Z : K) (it : Fin 11 × Fin 4) : K :=
  match it.1.val with
  | 0 | 2 | 4 | 7 => original0 v N Y Z
  | 1 | 3 | 5 | 8 => original1 v N Y Z
  | 10 => original2 v N Y Z
  | _ => 0

theorem actual_row_coefficients (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    originalRow v (v^n) ((v^k2)^2) ((v^k3)^2) =
      firstRow v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hY := (ThirdEndpointSource811.original_shape_denominators v n k2).1
  have hZ := (ThirdEndpointSource811.original_shape_denominators v n k3).1
  have h0 := original0_eq v (v^n) ((v^k2)^2) ((v^k3)^2) hv hN hT hC hY hZ
  have h1 := original1_eq v (v^n) ((v^k2)^2) ((v^k3)^2) hv hN hT hC hY hZ
  have h2 := original2_eq v (v^n) ((v^k2)^2) ((v^k3)^2) hv hN hT hC hY hZ
  funext it
  rcases it with ⟨i,t⟩
  fin_cases i <;> simp [originalRow,firstRow,PhysicalFirstColor811.firstCoefficients,h0,h1,h2]

theorem actual_source_row (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2≤n) (h3 : k3≤n) :
    (∑ k1 ∈ Finset.range (n+2), TwistedSource811.scale v (n+1)*
      ChannelNetwork811.term v (n+1) k1 k2 k3) =
      dotProduct (originalRow v (v^n) ((v^k2)^2) ((v^k3)^2))
        (ThirdEndpointSource811.source44 v n k2 k3) := by
  rw [actual_row_coefficients]
  exact PhysicalColorCompact811.actual_first_source_row v n k2 k3 h2 h3
'''
for k in range(3):
 for j in range(2):s+=f'\n#print axioms denominator{k}_{j}_factor'
 s+=f'\n#print axioms original{k}_eq'
s+='\n#print axioms actual_row_coefficients\n#print axioms actual_source_row\nend\nend JonesRec.Holonomic.PhysicalFirstLiteral811\n'
import argparse
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
module=root/'lean/JonesRec/Holonomic/PhysicalFirstLiteral811.lean'
if args.check:assert module.read_text()==s,'generated literal module differs'
else:module.write_text(s)
print('literal nested binding module:',len(s),'bytes')
