import JonesRec.Holonomic.SelectedThirdRow3Recipes811
import JonesRec.Holonomic.ThirdSourceOriginalConnection811
import JonesRec.Holonomic.ThirdCoupledSource811
import JonesRec.Holonomic.SecondSourceLowerBinding811
import JonesRec.Holonomic.SecondSourceTerminalBinding811

/-! The selected moment row3 is the genuine source44 coordinate5. Its two
literal original third44 fractions bind directly to the actual strict
third-index source law, at every natural second index including the terminal.
No second-index primitive, finite-source constraint or annihilation is assumed. -/
namespace JonesRec.Holonomic.SelectedThirdRow3Source811
open Recon.PolynomialCircuit SelectedThirdRow3Recipes811
open ThirdEndpointSource811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem pair_zero_binding (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) n126 = -ThirdSourceOriginalConnection811.literalNumerator v N Y Z 4 ∧
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d126 = -ThirdSourceOriginalConnection811.literalDenominator v N Y Z 4 := by
  constructor <;> simp only [n126,d126,eval,SelectedThirdRow3Recipes811.point,
    ThirdSourceOriginalConnection811.literalNumerator,ThirdSourceOriginalConnection811.literalDenominator,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val,Matrix.head_cons,Matrix.tail_cons,Int.cast_neg,Int.cast_one] <;> ring

private theorem pair_one_binding (v N Y Z : K) :
    eval (SelectedThirdRow3Recipes811.point v N Y Z) n127 = ThirdSourceOriginalConnection811.literalNumerator v N Y Z 5 ∧
    eval (SelectedThirdRow3Recipes811.point v N Y Z) d127 = ThirdSourceOriginalConnection811.literalDenominator v N Y Z 5 := by
  constructor <;> simp only [n127,d127,eval,SelectedThirdRow3Recipes811.point,
    ThirdSourceOriginalConnection811.literalNumerator,ThirdSourceOriginalConnection811.literalDenominator,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val,Matrix.head_cons,Matrix.tail_cons,Int.cast_neg,Int.cast_one] <;> ring

theorem fraction_zero_binding (v N Y Z : K) :
    literalCoefficient v N Y Z 0=ThirdSourceOriginalConnection811.literalFraction v N Y Z 4 := by
  change eval (SelectedThirdRow3Recipes811.point v N Y Z) n126/eval (SelectedThirdRow3Recipes811.point v N Y Z) d126=_
  rw [(pair_zero_binding v N Y Z).1,(pair_zero_binding v N Y Z).2]
  simp only [neg_div_neg_eq,ThirdSourceOriginalConnection811.literalFraction]

theorem fraction_one_binding (v N Y Z : K) :
    literalCoefficient v N Y Z 1=ThirdSourceOriginalConnection811.literalFraction v N Y Z 5 := by
  change eval (SelectedThirdRow3Recipes811.point v N Y Z) n127/eval (SelectedThirdRow3Recipes811.point v N Y Z) d127=_
  rw [(pair_one_binding v N Y Z).1,(pair_one_binding v N Y Z).2]
  rfl

theorem source_row_binding (v N Y Z : K) (j : Fin 44) :
    sourceRow v N Y Z j=ThirdSourceOriginalConnection811.originalConnection44 v N Y Z 5 j := by
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact fraction_zero_binding v N Y Z
  · rfl
  · exact fraction_one_binding v N Y Z
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem transport_row_independent_y (v N Y Z : K) (r : Fin 130) :
    transportRow v N Y Z r=transportRow v N 1 Z r := by
  fin_cases r <;> rfl

theorem actual_row_three_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h3 : k3 < n) :
    serializedSource44 v n k2 (k3+1) 5=
      dotProduct (sourceRow v (v^n) ((v^k2)^2) ((v^k3)^2))
        (serializedSource44 v n k2 k3) := by
  rw [ThirdSourceOriginalConnection811.actual_original_source_k3 v n k2 k3 h3]
  simp only [Matrix.mulVec,dotProduct,source_row_binding]

theorem actual_quotient_row_three (v : K) (n k3 : ℕ) :
    actualQuotient130 v n k3 3=
      ∑ k2 ∈ Finset.range (n+1), serializedSource44 v n k2 k3 5 := by
  rw [actual_quotient_component]
  have hc : ThirdSourceMoments811.momentCoordinates 3=(0,5) := rfl
  simp [hc,ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,
    ThirdSourceMoments811.literalDenominator]

#print axioms fraction_zero_binding
#print axioms fraction_one_binding
#print axioms source_row_binding
#print axioms actual_row_three_k3
#print axioms actual_quotient_row_three
end
end JonesRec.Holonomic.SelectedThirdRow3Source811
