"""Emit literal saved coefficients and their guarded actual-source row aliases."""
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
x=json.loads((ROOT/'out/holonomic_source/parallel_811/actual_integrated_third_saved_odd54_alias.json').read_text())
def pol(ts):
 terms=[]
 for e,c in ts:
  fs=[f'({c} : K)']+[f'{s}^{n}' for s,n in zip(['v','N','Z'],e) if n]
  terms.append('('+'*'.join(fs)+')')
 return '+'.join(terms) or '(0 : K)'
ns='JonesRec.Holonomic.ThirdSourceTensorSavedOdd174811'
ls=['import JonesRec.Holonomic.ThirdSourceTensorOddRowBank811',f'namespace {ns}','open ThirdSourceTensorOddTransport811 ThirdSourceTensorOddRowBank811','open ThirdSourceTensorOriginalBinding811 ThirdSourceIndex811','open ThirdSourceTensorMomentRows174811 ThirdCoupledSource811','open scoped Matrix BigOperators','noncomputable section','variable {K : Type*} [Field K]','set_option autoImplicit false','set_option maxHeartbeats 2000000']
for i,r in enumerate(x['shared_coefficients']):
 for role in ['numerator','denominator']:ls.append(f'def {role}{i} (v N Z : K) : K := {pol(r[role])}')
 ls.append(f'def coefficient{i} (v N Z : K) : K := numerator{i} v N Z/denominator{i} v N Z')
for i,factor in enumerate(['(N^2-Z)*(v^2*Z-1)^2','(v^6*N^4-1)*((N^2-Z)*(v^2*Z-1)^2)','N^2*v^2*((N^2-Z)*(v^2*Z-1)^2)']):
 ls.extend([f'theorem denominator{i}_factor (v N Z : K) : denominator{i} v N Z={factor} := by',f'  unfold denominator{i}', '  ring'])
for i,leaf in [(0,'normalizedLeaf v N Z 0 0*'),(1,'normalizedLeaf v N Z 0 1*'),(2,'')]:
 ls.extend([f'theorem coefficient{i}_binding (v N Z : K) (h : Regular v N 1 Z)',
 '    :',f'    coefficient{i} v N Z = {leaf}oddFactor v N Z := by',
 f'  unfold coefficient{i}', f'  rw [denominator{i}_factor]', f'  dsimp [numerator{i},normalizedLeaf,oddFactor,nodeFlat,leafFlat,ChannelState811.upper,indexFactor]',
 '  field_simp [h.N_ne,h.v_ne,h.x3_ne,h.quantum,h.self,h.interior,h.mixed,h.color3] <;> ring'])
ls += ['def savedRow (j : Fin 27) (v N Z : K) (e : Fin 2) : Fin 174 → K :=',
 '  if e=0 then coefficient0 v N Z • selectedBasis (selectedOdd j) 0+',
 '    coefficient1 v N Z • selectedBasis (selectedOdd j) 1',
 '  else coefficient2 v N Z • selectedBasis (selectedOdd j) 1',
 'theorem saved_row_binding (j : Fin 27) (v N Z : K) (e : Fin 2)',
 '    (h : Regular v N 1 Z) (hstep : v^2*N^2-Z ≠ 0) :',
 '    savedRow j v N Z e =',
 '      (normalizedLeaf v N Z e 0*oddFactor v N Z) • selectedBasis (selectedOdd j) 0+',
 '      (normalizedLeaf v N Z e 1*oddFactor v N Z) • selectedBasis (selectedOdd j) 1 := by',
 '  fin_cases e',
 '  · simp [savedRow,coefficient0_binding v N Z h,coefficient1_binding v N Z h]',
 '  · have hl : leafFlat v N Z 1 1 ≠ 0 := by',
 '      change (v^2*N^2-Z)*(v^4*N^2*Z-1)/(N^2*Z*v*(v^2-1)^2) ≠ 0',
 '      exact div_ne_zero (mul_ne_zero hstep h.mixed)',
 '        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.x3_ne) h.v_ne) (pow_ne_zero _ h.quantum))',
 '    have hz : normalizedLeaf v N Z 1 0 = 0 := by simp [normalizedLeaf,leafFlat,ChannelState811.upper]',
 '    have ho : normalizedLeaf v N Z 1 1 = 1 := by simp [normalizedLeaf,hl]',
 '    simp [savedRow,coefficient2_binding v N Z h,hz,ho]',
 'theorem actual_saved_row (j : Fin 27) (v : K) [Ore.QGeneric v]',
 '    (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :',
 '    actualCoupled174 v n (k3+1) ((finProdFinEquiv (selectedOdd j,e)).castAdd 44) =',
 '      dotProduct (savedRow j v (v^n) ((v^k3)^2) e) (actualCoupled174 v n k3) := by',
 '  have h : Regular v (v^n) 1 ((v^k3)^2) := by simpa using regular_at v n 0 k3 hk',
 '  have hs : v^2*(v^n)^2-(v^k3)^2 ≠ 0 := by',
 '    rw [← pow_mul,← pow_mul,← pow_add]',
 '    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)',
 '  rw [saved_row_binding j v (v^n) ((v^k3)^2) e h hs]',
 '  exact actual_future_bank j v n k3 hk e',
 '#print axioms coefficient0_binding','#print axioms coefficient1_binding','#print axioms coefficient2_binding','#print axioms saved_row_binding','#print axioms actual_saved_row','end',f'end {ns}']
(ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorSavedOdd174811.lean').write_text('\n'.join(ls)+'\n')
