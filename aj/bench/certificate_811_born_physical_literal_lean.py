"""Emit/check original nine bornC11 physical-row fractions and Lean bindings."""
import argparse
import hashlib
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
comparison=OUT/'actual_born_physical_C11_original_compact_comparison.json'
raw=comparison.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='ef24d5bc0f8824546ae450196a42afc72210377162a433728c473d13f379f677'
r=json.loads(raw)
full_path=OUT/'actual_physical_e0_pullback_char0_recipe.json';full_raw=full_path.read_bytes()
assert hashlib.sha256(full_raw).hexdigest()=='2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff'
full=json.loads(full_raw)
assert r['original_signed_row0_pairs']==full['original_bare_born_C11_row0_pairs']
assert r['variables']==['v','N','Y']
pattern=[0,1,0,1,0,1,None,0,1,None,2]
assert r['exact_original9_to_compact3_map']==[[i,k] for i,k in enumerate(pattern) if k is not None]
reps={c['kind']:c['original_signed_pair'] for c in r['comparisons3']}
assert len(reps)==3
original={p['column']:p for p in r['original_signed_row0_pairs']}
assert len(original)==9
for i,k in r['exact_original9_to_compact3_map']:
 p=original[i];q=reps[k];assert p['row']==0
 assert p['numerator']==q['numerator'] and p['denominator']==q['denominator']
def poly(rows):
 terms=[]
 for ex,a,b in rows:
  assert len(ex)==3 and all(type(x)is int and x>=0 for x in ex) and b=='1'
  m='*'.join(f'{v}^{e}' for v,e in zip(['v','N','Y'],ex) if e) or '1'
  terms.append(f'({a} : K)*{m}')
 return ' + '.join(terms) or '0'
factors={'v':'v','N':'N','B':'(v^2-1)','A':'(v^2*N^2-1)','T':'(v^4*N^2-1)',
 'C':'(v^6*N^4-1)','Tplus':'(v^4*N^2+1)','J':'(v^10*N^4-1)',
 'L':'(v^2*N^2-Y)','P':'(v^4*N^2-Y)'}
def recipe(o):
 assert o['unit_denominator']=='1'
 return '*'.join([f"({o['unit_numerator']} : K)"]+[f"{factors[k]}^{p}" for k,p in o['factors']])
s='''import JonesRec.Holonomic.BornColorCompact811

/-! The original literal bornC11 physical row, including all signed raw
polynomial pairs. Exact products and rational cancellation are kernel proved
before binding the row to the actual defining finite born source. -/
namespace JonesRec.Holonomic.BornPhysicalLiteral811
open QSeries QSeries.RacahNewton BornColorCompact811 FirstAxisColorOne811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
'''
for c in r['comparisons3']:
 k=c['kind'];o=c['original_signed_pair']
 for tag in ['numerator','denominator']:
  s+=f'\ndef {tag}{k} (v N Y : K) : K :=\n  {poly(o[tag])}\n'
  fact=c[f'original_{tag}_factor_recipe'];assert fact['polynomial']==o[tag]
  s+=f'\ntheorem {tag}{k}_factor (v N Y : K) :\n  {tag}{k} v N Y = {recipe(fact)} := by\n  unfold {tag}{k}\n  ring\n'
 s+=f'\ndef original{k} (v N Y : K) : K := numerator{k} v N Y / denominator{k} v N Y\n'
 target=['outside v N Y * v * c0 v N','outside v N Y * v * c1 v N','outside v N Y * (v^2*N^2*(v^2-1)/(v^6*N^4-1))'][k]
 s+=f'''\ntheorem original{k}_eq (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hT : v^4*N^2-1 ≠ 0) (hC : v^6*N^4-1 ≠ 0)
    (hP : v^4*N^2-Y ≠ 0) : original{k} v N Y = {target} := by
  unfold original{k}
  rw [numerator{k}_factor,denominator{k}_factor]
'''
 if k==1:s+='  rw [residue_exported v N hv hN]\n'
 s+='  unfold outside'+(' c0' if k==0 else '')+'\n  simp only [pow_one,zpow_neg,zpow_ofNat]\n  field_simp [hv,hN,hT,hC,hP] <;> ring\n'
s+='''
def originalRow (v N Y : K) (i : Fin 11) : K :=
  match i.val with
  | 0 | 2 | 4 | 7 => original0 v N Y
  | 1 | 3 | 5 | 8 => original1 v N Y
  | 10 => original2 v N Y
  | _ => 0

theorem actual_row_coefficients (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    originalRow v (v^n) ((v^k)^2) = row v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hP : v^4*(v^n)^2-(v^k)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  have h0 := original0_eq v (v^n) ((v^k)^2) hv hN hT hC hP
  have h1 := original1_eq v (v^n) ((v^k)^2) hv hN hT hC hP
  have h2 := original2_eq v (v^n) ((v^k)^2) hv hN hT hC hP
  funext i
  fin_cases i <;> simp [originalRow,row,PhysicalFirstColor811.firstCoefficients,h0,h1,h2]

theorem actual_source_row (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    ThirdEndpointSource811.born3Source v (n+1) k 0 =
      dotProduct (originalRow v (v^n) ((v^k)^2)) (ThirdEndpointSource811.born3Source v n k) := by
  rw [actual_row_coefficients v n k hk]
  exact BornColorCompact811.actual_source_row v n k hk
'''
for k in range(3):
 for name in [f'numerator{k}_factor',f'denominator{k}_factor',f'original{k}_eq']:s+=f'\n#print axioms {name}'
s+='\n#print axioms actual_row_coefficients\n#print axioms actual_source_row\nend\nend JonesRec.Holonomic.BornPhysicalLiteral811\n'
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
p=ROOT/'lean/JonesRec/Holonomic/BornPhysicalLiteral811.lean'
if args.check:assert p.read_text()==s,'literal born module differs'
else:p.write_text(s)
print('literal original born physical binding:',len(s),'bytes')
