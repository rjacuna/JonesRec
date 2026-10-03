import JonesRec.Ore.Check.K811.Jones113Prelude
import JonesRec.Ore.Check.K811.Window
import JonesRec.Ore.Check.LaurentFiniteWitness

/-! The actual finite residual window as an integer Laurent polynomial.
Reduction compatibility is independent of any recurrence assumption.
Concrete nonzero evaluation still requires the actual engine sample gates. -/
namespace JonesRec.Ore.Check.K811.Jones113
open JonesRec.Ore JonesRec.Ore.ListPoly LaurentPolynomial

noncomputable def actualSequence (n : ℕ) : LaurentPolynomial ℤ :=
  Recon.jonesQP PlatSources.p811 n

noncomputable def residual : LaurentPolynomial ℤ :=
  ∑ i ∈ Finset.range 13, C (hornerI (Rl i) 1) * actualSequence i

theorem rat_residual_eq_window :
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) (by norm_num)) residual =
    vseq (fAt 2 actualSequence) 0 := by
  simp only [residual, map_sum, map_mul, LaurentPolynomial.eval₂_C,
    vseq, pow_zero, Nat.zero_add, fAt_of_ne (by norm_num : (2 : ℚ) ≠ 0)]
  rfl

theorem modular_residual_eq_engine :
    LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 113))
      (Units.mk0 (2 : ZMod 113) two_ne_zero) residual =
    ∑ i ∈ Finset.range 13, (Int.castRingHom (ZMod 113)) (hornerI (Rl i) 1) *
      Engine.Plat.EngineP.jones (12 : ZMod 113) PlatSources.p811 i := by
  simp only [residual, map_sum, map_mul, LaurentPolynomial.eval₂_C]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 13 := Finset.mem_range.mp hi
  rw [actualSequence, actual_eval i (by omega)]

theorem actual_window_ne_zero_of_modular_residual
    (h : LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 113))
      (Units.mk0 (2 : ZMod 113) two_ne_zero) residual ≠ 0) :
    vseq (fAt 2 actualSequence) 0 ≠ 0 := by
  rw [← rat_residual_eq_window]
  exact eval_two_rat_ne_zero_of_field_ne_zero two_ne_zero residual h

#print axioms rat_residual_eq_window
#print axioms modular_residual_eq_engine
#print axioms actual_window_ne_zero_of_modular_residual
end JonesRec.Ore.Check.K811.Jones113
