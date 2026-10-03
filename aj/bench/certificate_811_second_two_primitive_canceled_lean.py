from pathlib import Path
import re
src=Path('lean/JonesRec/Holonomic/FirstK2CoefficientRecipes811.lean').read_text()
s='''import JonesRec.Holonomic.SecondSourceTwoPrimitiveChild811

/-! Canonical second-axis scalar cancellation. The interior pole is canceled
before endpoint substitution, retaining the original strict matrix identity. -/
namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
open FirstK2CoefficientRecipes811 SecondSourceTwoPrimitive811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
'''
for i in range(15):
 d=re.search(rf'def factorDenominator{i} .*?: K :=\n  (.*?)\n',src).group(1).replace('*(Y-N^2)','')
 s+=f'''\ndef reducedDenominator{i} (v N Y : K) : K := {d}
def weightedCoefficient{i} (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator{i} v N Y/reducedDenominator{i} v N Y,
    -numerator{i} v N Y/(v^2*Y*N^2*reducedDenominator{i} v N Y)] kind
theorem weighted_binding{i} (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient{i} kind v N Y=primitive kind v N (v^2*Y)*coefficient{i} v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator{i} v N Y ≠ 0 := by
    unfold reducedDenominator{i}
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator{i} v N Y=(Y-N^2)*reducedDenominator{i} v N Y := by
    rw [denominator_binding{i}]
    unfold factorDenominator{i} reducedDenominator{i}
    ring
  fin_cases kind <;> simp [weightedCoefficient{i},primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient{i},he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring
'''
s+='''
def weightedIndex (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*N^2*Y^2*(v^2-1)^4/((v^2*Y-1)^2*(v^4*N^2*Y-1)),
    -Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))] kind

theorem weighted_index_binding (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedIndex kind v N Y=primitive kind v N (v^2*Y)*ThirdSourceIndex811.indexFactor v N Y := by
  fin_cases kind <;> simp [weightedIndex,primitive,ThirdSourceIndex811.indexFactor]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.interior,h.self,h.mixed]
  all_goals ring

#print axioms weighted_binding0
#print axioms weighted_binding14
#print axioms weighted_index_binding
end
end JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
'''
Path('lean/JonesRec/Holonomic/SecondSourceTwoPrimitiveCanceled811.lean').write_text(s)
