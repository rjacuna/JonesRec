import JonesRec.Skein.EncirclingNaturality
import JonesRec.Skein.K811ParallelCut
import JonesRec.Skein.K811CutClosure

/-! Actual relative coupons on the split (n+1,1) cut bundle. The added
fundamental ribbon has its seam at the cut; the meridian loop surrounds
the entire bundle. No internal central puncture parameter is substituted.

These definitions do not assert a preferred-torus embedding or an ordered
peripheral product identity. They retain actual TL diagrams and writhe-four
full-bundle correction for that next geometric binding. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def fundamentalClosingCoupon811 (T : TLCat.{u} K) (A : K)
    (n : ℕ) : T.End (n+2) :=
  T.comp (negativeBundleTwist T A (n+1) 1 ^ 4) (T.ff (n+2) (n+1) 1)

noncomputable def wholeBundleMeridianCoupon811 (T : TLCat.{u} K) (A : K)
    (n : ℕ) : T.End (n+2) :=
  T.comp (negativeBundleTwist T A (n+1) 1 ^ 4)
    (T.comp (bareEncircling T A (n+2)) (T.ff (n+2) (n+1) 1))

/-- Polynomial spectral filter: it kills the lower channel before division
by the spectral gap. The entire enclosed block remains unprojected. -/
noncomputable def upperChannelFilter811 (T : TLCat.{u} K) (A : K)
    (n : ℕ) : T.End (n+2) :=
  T.comp (bareEncircling T A (n+2) + Engine.casimir A n • T.id (n+2))
    (T.ff (n+2) (n+1) 1)

noncomputable def upperChannelClosingCoupon811 (T : TLCat.{u} K) (A : K)
    (n : ℕ) : T.End (n+2) :=
  T.comp (negativeBundleTwist T A (n+1) 1 ^ 4) (upperChannelFilter811 T A n)

noncomputable def relativeFundamentalReadout811 (T : TLCat.{u} K) (A : K)
    (n : ℕ) : K :=
  T.tr (n+2) (T.comp (raw811Cut T A (n+2)) (fundamentalClosingCoupon811 T A n))

noncomputable def relativeMixedMeridianReadout811 (T : TLCat.{u} K) (A : K)
    (n : ℕ) : K :=
  T.tr (n+2) (T.comp (raw811Cut T A (n+2)) (wholeBundleMeridianCoupon811 T A n))

noncomputable def relativeUpperReadout811 (T : TLCat.{u} K) (A : K)
    (n : ℕ) : K :=
  T.tr (n+2) (T.comp (raw811Cut T A (n+2)) (upperChannelClosingCoupon811 T A n))

theorem actual811_relative_fundamental_is_bundle (T : TLCat.{u} K) (A : K)
    (n : ℕ) :
    relativeFundamentalReadout811 T A n = zeroFramed811ParallelReadout T A (n+1) 1 := rfl

theorem actual811_relative_upper_linear_combination (T : TLCat.{u} K) (A : K)
    (n : ℕ) :
    relativeUpperReadout811 T A n = relativeMixedMeridianReadout811 T A n +
      Engine.casimir A n * relativeFundamentalReadout811 T A n := by
  unfold relativeUpperReadout811 relativeMixedMeridianReadout811
    relativeFundamentalReadout811 upperChannelClosingCoupon811 upperChannelFilter811
    wholeBundleMeridianCoupon811 fundamentalClosingCoupon811
  rw [T.comp_add_left, T.comp_smul_left, T.id_comp, T.comp_add_right,
    T.comp_smul_right, T.comp_add_right, T.comp_smul_right, map_add, map_smul]
  rfl

theorem actual811_split_ff_vertex (T : TLCat.{u} K) (n c : ℕ)
    (hΔ : ∀ k ≤ n+2, JW.Δ T.δ k ≠ 0) :
    T.comp (T.ff (n+2) (n+1) 1) (T.Vg (n+1) 1 c) = T.Vg (n+1) 1 c := by
  change T.comp (T.ff ((n+1)+1) (n+1) 1) (T.VgM ((n+1)+1) (n+1) 1 c) = _
  exact T.ff_VgM (fun k hk => hΔ k (by omega))

/-- Exact spectral action on every admissible source channel. -/
theorem actual811_upper_filter_vertex (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n c : ℕ)
    (hΔ : ∀ k ≤ n+2, JW.Δ T.δ k ≠ 0)
    (hcΔ : ∀ k ≤ c+1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ c+2 → Engine.qint A i ≠ 0) :
    T.comp (upperChannelFilter811 T A n) (T.Vg (n+1) 1 c) =
      (Engine.casimir A n - Engine.casimir A c) • T.Vg (n+1) 1 c := by
  unfold upperChannelFilter811
  rw [T.comp_assoc, actual811_split_ff_vertex T n c hΔ,
    T.comp_add_left, T.comp_smul_left, T.id_comp,
    bareEncircling_Vg T D A hA h4 hδ hδ0 (n+1) 1 c hcΔ hq]
  module

theorem actual811_upper_filter_kills_lower (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n+2, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ n+2 → Engine.qint A i ≠ 0) :
    T.comp (upperChannelFilter811 T A n) (T.Vg (n+1) 1 n) = 0 := by
  rw [actual811_upper_filter_vertex T D A hA h4 hδ hδ0 n n hΔ
    (fun k hk => hΔ k (by omega)) hq, sub_self, zero_smul]

/-- The top channel is the actual whole-bundle JW projector. -/
theorem actual811_top_vertex_projector (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ k < n+2, JW.Δ T.δ k ≠ 0) :
    T.Vg (n+1) 1 (n+2) = T.f (n+2) (n+2) := by
  have h := T.VgM_of_adm 0 1 (n+1)
    (by omega : 1+(n+1)=n+2)
    (by omega : 1+(n+1)+2*0=(n+1)+1)
    (by omega : n+1=(n+1)+0) (by omega : 1=1+0)
  rw [T.castV_zero 1 (n+1) (by omega) (by omega) hΔ] at h
  exact h

/-- Exact upper-channel isolation for an arbitrary genuine cut morphism.
This does not use knot naturality or a lower-color evaluation premise. -/
theorem actual811_upper_filter_readout (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n+3, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ n+4 → Engine.qint A i ≠ 0) (Z : T.End (n+2)) :
    T.tr (n+2) (T.comp Z (upperChannelFilter811 T A n)) =
      (Engine.casimir A n - Engine.casimir A (n+2)) *
        T.tr (n+2) (T.comp Z (T.f (n+2) (n+2))) := by
  let L := bareEncircling T A (n+2) + Engine.casimir A n • T.id (n+2)
  have hl : T.comp L (T.Vg (n+1) 1 n) = 0 := by
    have h := actual811_upper_filter_kills_lower T D A hA h4 hδ hδ0 n
      (fun k hk => hΔ k (by omega)) (fun i hi hib => hq i hi (by omega))
    simpa only [upperChannelFilter811, T.comp_assoc,
      actual811_split_ff_vertex T n n (fun k hk => hΔ k (by omega)), L] using h
  have hu : T.comp L (T.Vg (n+1) 1 (n+2)) =
      (Engine.casimir A n - Engine.casimir A (n+2)) • T.Vg (n+1) 1 (n+2) := by
    have h := actual811_upper_filter_vertex T D A hA h4 hδ hδ0 n (n+2)
      (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k hk)
      (fun i hi hib => hq i hi hib)
    simpa only [upperChannelFilter811, T.comp_assoc,
      actual811_split_ff_vertex T n (n+2) (fun k hk => hΔ k (by omega)), L] using h
  have hv := actual811_top_vertex_projector T n (fun k hk => hΔ k (by omega))
  have hs := congrArg (fun z => D.dag z) hv
  rw [D.dag_VgM, D.dag_f] at hs
  change T.Vsg (n+1) 1 (n+2) = T.f (n+2) (n+2) at hs
  have hf := JW.idem (T.tl (n+2)) (n+2) le_rfl
    (fun k hk => hΔ k (by omega))
  have htf := T.tr_f (n+2) (n+2) hδ0 le_rfl (fun k hk => hΔ k (by omega))
  simp only [Nat.sub_self, pow_zero, one_mul] at htf
  have ht : T.θg (n+1) 1 (n+2) = JW.Δ T.δ (n+2) := by
    unfold TLCat.θg
    rw [hv, hs, ← T.mul_def, hf, htf]
  have hc : T.tr (n+2) (T.comp (T.f (n+2) (n+2))
      (T.comp Z (T.f (n+2) (n+2)))) =
      T.tr (n+2) (T.comp Z (T.f (n+2) (n+2))) := by
    rw [T.tr_comp, T.comp_assoc,
      ← T.mul_def (T.f (n+2) (n+2)) (T.f (n+2) (n+2)), hf]
  have h := actual_fundamental_parallel_readout T hδ0 n
    (fun k hk => hΔ k (by omega)) (T.comp Z L)
  simp only [T.comp_assoc] at h
  rw [hl, T.comp_zero, T.comp_zero, map_zero, mul_zero, zero_add,
    hu, T.comp_smul_right, T.comp_smul_right, map_smul,
    hv, hs, ht, hc, div_self (hΔ (n+2) (by omega)), one_mul] at h
  simpa only [upperChannelFilter811, T.comp_assoc, smul_eq_mul, L] using h

/-- Literal framed higher-color cut readout. The lower channel was removed
by a proved diagram filter rather than assumed to equal a Jones value. -/
theorem actual811_relative_upper_framed_cut (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n+3, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ n+4 → Engine.qint A i ≠ 0) :
    relativeUpperReadout811 T A n =
      (Engine.casimir A n - Engine.casimir A (n+2)) *
        ((ribbonScalar A (n+2))⁻¹)^4 *
        T.tr (n+2) (T.comp (raw811Cut T A (n+2)) (T.f (n+2) (n+2))) := by
  have h := actual811_upper_filter_readout T D A hA h4 hδ hδ0 n hΔ hq
    (T.comp (raw811Cut T A (n+2)) (negativeBundleTwist T A (n+1) 1 ^ 4))
  have hp := actual_negative_bundle_framing_pow T A hA hδ
    (n+1) 1 (n+2) 4 (by unfold TLCat.Adm; omega)
    (fun k hk => hΔ k (by omega))
  change T.comp (negativeBundleTwist T A (n+1) 1 ^ 4) (T.Vg (n+1) 1 (n+2)) =
    _ • T.Vg (n+1) 1 (n+2) at hp
  rw [actual811_top_vertex_projector T n (fun k hk => hΔ k (by omega))] at hp
  simp only [T.comp_assoc] at h
  rw [hp, T.comp_smul_right, map_smul] at h
  simpa only [relativeUpperReadout811, upperChannelClosingCoupon811,
    T.comp_assoc, mul_assoc, smul_eq_mul] using h

/-- Explicit all-color higher-Jones readout of the relative filter.
All formal quantum-integer guards are discharged internally. This is a
cut/seam diagram equality, not a claim that an internal sphere loop is E. -/
theorem formal_actual811_relative_upper_jones (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) +
      (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))) (n : ℕ) :
    relativeUpperReadout811 T RatFunc.X n =
      (Engine.casimir RatFunc.X n - Engine.casimir RatFunc.X (n+2)) *
        JW.Δ T.δ (n+2) * Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+2) := by
  have hq1 := Recon.Specialise.qint_X_ne (K := ℚ) 1 (by omega)
  have hq2 := Recon.Specialise.qint_X_ne (K := ℚ) 2 (by omega)
  have h4 := h4_of_qint (RatFunc.X : RatFunc ℚ) hq1
  have hδ0 := δ_ne_of_qint (RatFunc.X : RatFunc ℚ) hδ hq1 hq2
  have hΔ := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero hδ (n+3)
    (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk)
  rw [actual811_relative_upper_framed_cut T D RatFunc.X RatFunc.X_ne_zero h4 hδ hδ0
    n hΔ (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk)]
  have hj := formal_jones_actual_raw_cut T D hδ (n+2)
  have hm : (-1)^(n+2) * (RatFunc.X : RatFunc ℚ)^((n+2)^2+2*(n+2)) =
      ribbonScalar RatFunc.X (n+2) := by
    unfold ribbonScalar
    rw [show (n+2)^2+2*(n+2)=(n+2)*(n+2+2) by ring]
  rw [hm] at hj
  have he := (eq_div_iff (hΔ (n+2) (by omega))).mp hj
  have hp : (ribbonScalar (RatFunc.X : RatFunc ℚ) (n+2))^(-4 : ℤ) =
      ((ribbonScalar RatFunc.X (n+2))⁻¹)^4 := by
    simp only [zpow_neg, zpow_ofNat, inv_pow]
  rw [hp] at he
  calc
    _ = (Engine.casimir RatFunc.X n - Engine.casimir RatFunc.X (n+2)) *
        (((ribbonScalar RatFunc.X (n+2))⁻¹)^4 *
          T.tr (n+2) (T.comp (raw811Cut T RatFunc.X (n+2)) (T.f (n+2) (n+2)))) := by ring
    _ = (Engine.casimir RatFunc.X n - Engine.casimir RatFunc.X (n+2)) *
        (Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+2) * JW.Δ T.δ (n+2)) := by rw [← he]
    _ = _ := by ring

/-- The relative spectral gap is exactly the denominator of the raising
operator in the quantum-torus coordinate M=A^(2n+4). This is an algebraic
convention check; it does not assume a peripheral embedding. -/
theorem actual811_spectral_gap_quantum_torus_coordinate (A : K) (hA : A ≠ 0)
    (n : ℕ) :
    Engine.casimir A n - Engine.casimir A (n+2) =
      -(A^(2 : ℤ)-A^(-2 : ℤ)) *
        (A^((2*n+4 : ℕ) : ℤ)-A^(-((2*n+4 : ℕ) : ℤ))) := by
  have h1 : A^(2 : ℤ) * A^((2*n+4 : ℕ) : ℤ) =
      A^((2*(n+2)+2 : ℕ) : ℤ) := by
    rw [← zpow_add₀ hA]; congr 1 <;> omega
  have h2 : A^(2 : ℤ) * A^(-((2*n+4 : ℕ) : ℤ)) =
      A^(-((2*n+2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hA]; congr 1 <;> omega
  have h3 : A^(-2 : ℤ) * A^((2*n+4 : ℕ) : ℤ) =
      A^((2*n+2 : ℕ) : ℤ) := by
    rw [← zpow_add₀ hA]; congr 1 <;> omega
  have h4 : A^(-2 : ℤ) * A^(-((2*n+4 : ℕ) : ℤ)) =
      A^(-((2*(n+2)+2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hA]; congr 1 <;> omega
  unfold Engine.casimir
  rw [neg_mul, sub_mul, mul_sub, mul_sub, h1, h2, h3, h4]
  ring

#print axioms actual811_spectral_gap_quantum_torus_coordinate
#print axioms actual811_relative_upper_linear_combination
#print axioms actual811_upper_filter_kills_lower
#print axioms actual811_upper_filter_readout
#print axioms actual811_relative_upper_framed_cut
#print axioms formal_actual811_relative_upper_jones
end JonesRec.Skein
