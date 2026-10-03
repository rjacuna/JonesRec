import JonesRec.Skein.K811RelativePeripheralZero

/-! All-Nat forward raising readout, including its separately proved
color-zero endpoint. This is an actual cut/seam diagram evaluation, not
membership of an operator in the knot's peripheral ideal. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual811_raising_readout_positive (T : TLCat.{u} K) (A : K) (n : ℕ) :
    raisingFilteredReadout811 T A (n+1) = relativeUpperReadout811 T A n := by
  rw [actual811_relative_upper_linear_combination]
  unfold raisingFilteredReadout811 mixedFundamentalReadout811
    relativeMixedMeridianReadout811 wholeBundleMeridianCoupon811
    relativeFundamentalReadout811 fundamentalClosingCoupon811
    zeroFramed811ParallelReadout
  have he : A^((2*(n+1) : ℕ) : ℤ)+A^(-((2*(n+1) : ℕ) : ℤ)) = Engine.casimir A n := by
    unfold Engine.casimir
    rw [show 2*(n+1)=2*n+2 by omega]
  rw [he]

/-- The bottom spectral gap, with its actual nonzero-parameter guard. -/
theorem actual811_raising_zero_gap (A : K) (hA : A ≠ 0) :
    2-Engine.casimir A 1 = -(A^(2 : ℤ)-A^(-2 : ℤ))^2 := by
  norm_num [Engine.casimir, zpow_neg, zpow_ofNat]
  field_simp [hA]
  ring

/-- Actual forward-color readout for every Nat, without an assumed
annihilation, peripheral embedding, or zero residual. -/
theorem formal_actual811_raising_readout_all (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) (c : ℕ) :
    raisingFilteredReadout811 T RatFunc.X c =
      -((RatFunc.X : RatFunc ℚ)^(2 : ℤ)-(RatFunc.X : RatFunc ℚ)^(-2 : ℤ)) *
      ((RatFunc.X : RatFunc ℚ)^((2*c+2 : ℕ) : ℤ)-
        (RatFunc.X : RatFunc ℚ)^(-((2*c+2 : ℕ) : ℤ))) *
      JW.Δ T.δ (c+1) * Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (c+1) := by
  cases c with
  | zero =>
    rw [formal_actual811_raising_readout_zero T D hδ,
      actual811_raising_zero_gap RatFunc.X RatFunc.X_ne_zero]
    norm_num
    ring
  | succ n =>
    rw [actual811_raising_readout_positive,
      formal_actual811_relative_upper_jones T D hδ n,
      actual811_spectral_gap_quantum_torus_coordinate RatFunc.X RatFunc.X_ne_zero n]
    rw [show 2*(n+1)+2=2*n+4 by omega]

#print axioms actual811_raising_readout_positive
#print axioms actual811_raising_zero_gap
#print axioms formal_actual811_raising_readout_all
end JonesRec.Skein
