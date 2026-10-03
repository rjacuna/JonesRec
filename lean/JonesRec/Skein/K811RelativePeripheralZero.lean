import JonesRec.Skein.K811RelativePeripheralCoupons

/-! Actual color-zero endpoint for the relative fundamental seam. The
lower channel is absent; it is not extrapolated from positive colors. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def mixedFundamentalReadout811 (T : TLCat.{u} K) (A : K)
    (c : ℕ) : K :=
  T.tr (c+1) (T.comp (raw811Cut T A (c+1))
    (T.comp (negativeBundleTwist T A c 1 ^ 4)
      (T.comp (bareEncircling T A (c+1)) (T.ff (c+1) c 1))))

noncomputable def raisingFilteredReadout811 (T : TLCat.{u} K) (A : K)
    (c : ℕ) : K :=
  mixedFundamentalReadout811 T A c +
    (A^((2*c : ℕ) : ℤ)+A^(-((2*c : ℕ) : ℤ))) *
      zeroFramed811ParallelReadout T A c 1

theorem actual811_mixed_fundamental_zero (T : TLCat.{u} K) (A : K)
    (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0)
    (hΔ : ∀ k ≤ 2, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ 3 → Engine.qint A i ≠ 0) :
    mixedFundamentalReadout811 T A 0 =
      -Engine.casimir A 1 * zeroFramed811ParallelReadout T A 0 1 := by
  have hf : T.f 1 1 = T.id 1 := by
    change (1 : T.End 1)=T.id 1
    exact T.one_def 1
  have he := bareEncircling_project T A 1
  rw [hf, T.comp_id, encirclingDiagram_eq_all T A hA h4 hδ hδ0 1 hΔ hq, hf] at he
  have hff : T.ff 1 0 1 = T.id 1 := by
    change (1 : T.End 1)*1=T.id 1
    rw [mul_one, T.one_def]
  unfold mixedFundamentalReadout811 zeroFramed811ParallelReadout
  simp only [Nat.zero_add, hff, he, T.comp_id, T.comp_smul_right, map_smul,
    smul_eq_mul]

/-- Exact normalized Jones source at the bottom endpoint of the annular
parallel action. No negative-color value or continuation assumption is used. -/
theorem formal_actual811_fundamental_parallel_zero (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) :
    zeroFramed811ParallelReadout T RatFunc.X 0 1 =
      JW.Δ T.δ 1 * Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 1 := by
  rw [actual811_zero_framed_color_zero]
  have hf : T.f 1 1 = T.id 1 := by change (1 : T.End 1)=T.id 1; exact T.one_def 1
  have h := formal_jones_actual_raw_cut T D hδ 1
  rw [hf, T.comp_id] at h
  have hm : (-1)^1 * (RatFunc.X : RatFunc ℚ)^(1^2+2*1) =
      ribbonScalar RatFunc.X 1 := by norm_num [ribbonScalar]
  rw [hm] at h
  have hd := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero hδ 1
    (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk)
  have he := (eq_div_iff (hd 1 le_rfl)).mp h
  have hp : (ribbonScalar (RatFunc.X : RatFunc ℚ) 1)^(-4 : ℤ) =
      ((ribbonScalar RatFunc.X 1)⁻¹)^4 := by simp only [zpow_neg,zpow_ofNat,inv_pow]
  rw [hp] at he
  simpa only [mul_comm] using he.symm

/-- Spectral raising readout at color zero. This is the actual local
geometric endpoint needed before a quantum-torus E conversion at every Nat. -/
theorem formal_actual811_raising_readout_zero (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) :
    raisingFilteredReadout811 T RatFunc.X 0 =
      (2-Engine.casimir RatFunc.X 1) * JW.Δ T.δ 1 *
        Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 1 := by
  have hq1 := Recon.Specialise.qint_X_ne (K := ℚ) 1 (by omega)
  have hq2 := Recon.Specialise.qint_X_ne (K := ℚ) 2 (by omega)
  have h4 := h4_of_qint (RatFunc.X : RatFunc ℚ) hq1
  have hδ0 := δ_ne_of_qint (RatFunc.X : RatFunc ℚ) hδ hq1 hq2
  have hΔ := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero hδ 2
    (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk)
  unfold raisingFilteredReadout811
  rw [actual811_mixed_fundamental_zero T RatFunc.X RatFunc.X_ne_zero h4 hδ hδ0
    hΔ (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk),
    formal_actual811_fundamental_parallel_zero T D hδ]
  norm_num
  ring

#print axioms actual811_mixed_fundamental_zero
#print axioms formal_actual811_fundamental_parallel_zero
#print axioms formal_actual811_raising_readout_zero
end JonesRec.Skein
