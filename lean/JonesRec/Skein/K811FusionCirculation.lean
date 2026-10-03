import JonesRec.Skein.K811CupCirculation
import JonesRec.Skein.K811CapCirculation
import JonesRec.Skein.K811RelativePeripheralCoupons

/-! Concrete fusion-coupon circulation for the literal stored cut. The
cup and cap tours are proved on its unchanged word, rather than supplied
as a naturality assumption. This closes the lower channel needed by the
fundamental preferred parallel. No annihilation premise occurs. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual811_cut_e_comm (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < N) :
    raw811Cut T A N * T.e N j = T.e N j * raw811Cut T A N := by
  cases N with
  | zero => omega
  | succ N =>
    cases N with
    | zero => omega
    | succ n =>
      rw [T.e_succ n j hj1 (by omega), T.mul_def, T.mul_def,
        ← T.comp_assoc, actual811_cut_cup_naturality T D A hA hδ n (j-1) (by omega),
        T.comp_assoc, actual811_cut_cap_naturality T D A hA hδ n (j-1) (by omega),
        ← T.comp_assoc]

theorem actual811_cut_fsh_comm (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N k c : ℕ) (hc : k+c ≤ N) :
    raw811Cut T A N * T.fsh N k c = T.fsh N k c * raw811Cut T A N := by
  apply JW.f_rel (T.tlShift N k) (T.tlShift N k) rfl
    (fun x y => raw811Cut T A N * x = y * raw811Cut T A N) (by simp)
    (fun x x' y y' hx hy => by
      rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc])
    (fun r x x' y y' hx hy => by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy])
  intro j hj1 hj2
  change raw811Cut T A N * T.e N (k+j) = T.e N (k+j) * raw811Cut T A N
  exact actual811_cut_e_comm T D A hA hδ N (k+j) (by omega) (by omega)

theorem actual811_cut_ff_comm (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N a b : ℕ) (hab : a+b ≤ N) :
    raw811Cut T A N * T.ff N a b = T.ff N a b * raw811Cut T A N := by
  unfold TLCat.ff
  rw [T.f_eq_fsh_zero, ← mul_assoc,
    actual811_cut_fsh_comm T D A hA hδ N 0 a (by omega), mul_assoc,
    actual811_cut_fsh_comm T D A hA hδ N a b hab, ← mul_assoc]

theorem actual811_cut_cup_stack_naturality (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (C p : ℕ) (hp : p ≤ C) :
    ∀ m : ℕ, T.comp (raw811Cut T A (C+2*m)) (T.cupsG C p m) =
      T.comp (T.cupsG C p m) (raw811Cut T A C) := by
  intro m; induction m with
  | zero => simp only [Nat.mul_zero, Nat.add_zero, TLCat.cupsG_zero,
      T.comp_id, T.id_comp]
  | succ m ih =>
    change T.comp (raw811Cut T A (C+2*m+2))
      (T.comp (T.cup (C+2*m) (p+m)) (T.cupsG C p m)) =
      T.comp (T.comp (T.cup (C+2*m) (p+m)) (T.cupsG C p m)) (raw811Cut T A C)
    rw [← T.comp_assoc, actual811_cut_cup_naturality T D A hA hδ
      (C+2*m) (p+m) (by omega), T.comp_assoc, ih, ← T.comp_assoc]

theorem actual811_cut_PV_naturality (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (C p m a b c : ℕ) (hp : p ≤ C) (hab : a+b ≤ C+2*m) (hc : c ≤ C) :
    T.comp (raw811Cut T A (C+2*m)) (T.PV C p m a b c) =
      T.comp (T.PV C p m a b c) (raw811Cut T A C) := by
  unfold TLCat.PV
  rw [← T.comp_assoc, ← T.mul_def,
    actual811_cut_ff_comm T D A hA hδ (C+2*m) a b hab,
    T.mul_def, T.comp_assoc, ← T.comp_assoc (raw811Cut T A (C+2*m)),
    actual811_cut_cup_stack_naturality T D A hA hδ C p hp m,
    T.comp_assoc, ← T.mul_def,
    T.f_eq_fsh_zero, actual811_cut_fsh_comm T D A hA hδ C 0 c (by omega)]
  simp only [T.mul_def, T.comp_assoc]

/-- The genuine lower fusion vertex, not a hypothesized lower-color scalar. -/
theorem actual811_cut_lower_vertex_naturality (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (n : ℕ) :
    T.comp (raw811Cut T A (n+2)) (T.Vg (n+1) 1 n) =
      T.comp (T.Vg (n+1) 1 n) (raw811Cut T A n) := by
  have hv : T.Vg (n+1) 1 n = T.PV n n 1 (n+1) 1 n := by
    show T.VgM ((n+1)+1) (n+1) 1 n = _
    rw [T.VgM_of_adm 1 0 n (by omega) (by omega) (by omega) (by omega),
      T.castV_PV (x := n+1) (y := 1) _ _ (by omega) (by omega)]
    simp only [Nat.mul_one, Nat.zero_add, T.eqH_self, T.id_comp]
  rw [hv]
  simpa only [Nat.mul_one] using actual811_cut_PV_naturality T D A hA hδ
    n n 1 (n+1) 1 n le_rfl (by omega) le_rfl

/-- Exact lower contribution after transporting the genuine vertex around
all three cable passes. The theta premise is only a scalar denominator guard. -/
theorem actual811_lower_parallel_contribution (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0)
    (n : ℕ) (hΔ : ∀ k ≤ n+2, JW.Δ T.δ k ≠ 0)
    (hθ : T.θg (n+1) 1 n ≠ 0) :
    (JW.Δ T.δ n / T.θg (n+1) 1 n) *
      T.tr n (T.comp (T.Vsg (n+1) 1 n)
        (T.comp (raw811Cut T A (n+2)) (T.Vg (n+1) 1 n))) =
      T.tr n (T.comp (raw811Cut T A n) (T.f n n)) := by
  rw [actual811_cut_lower_vertex_naturality T D A hA hδ n,
    ← T.comp_assoc, T.bubbleM hδ0 (fun k hk => hΔ k (by omega)),
    T.comp_smul_left, map_smul, T.tr_comp, smul_eq_mul]
  field_simp [hθ, hΔ n (by omega)]

/-- Actual positive-color fundamental parallel after full-bundle framing.
This is the two adjacent Jones cut readouts. No longitude=E premise occurs. -/
theorem actual811_fundamental_parallel_closed_cuts (T : TLCat.{u} K)
    (D : TLCat.Dagger T) (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) (n : ℕ) (hΔ : ∀ k ≤ n+2, JW.Δ T.δ k ≠ 0)
    (hθ : T.θg (n+1) 1 n ≠ 0) :
    zeroFramed811ParallelReadout T A (n+1) 1 =
      ((ribbonScalar A n)⁻¹)^4 * T.tr n
        (T.comp (raw811Cut T A n) (T.f n n)) +
      ((ribbonScalar A (n+2))⁻¹)^4 * T.tr (n+2)
        (T.comp (raw811Cut T A (n+2)) (T.f (n+2) (n+2))) := by
  rw [actual811_zero_framed_channels T A hA hδ hδ0 n hΔ]
  have hl := actual811_lower_parallel_contribution T D A hA hδ hδ0 n hΔ hθ
  have hv := actual811_top_vertex_projector T n (fun k hk => hΔ k (by omega))
  have hs := congrArg (fun z => D.dag z) hv
  rw [D.dag_VgM, D.dag_f] at hs
  change T.Vsg (n+1) 1 (n+2) = T.f (n+2) (n+2) at hs
  have hf := JW.idem (T.tl (n+2)) (n+2) le_rfl (fun k hk => hΔ k (by omega))
  have ht : T.θg (n+1) 1 (n+2) = JW.Δ T.δ (n+2) := by
    unfold TLCat.θg
    rw [hv, hs, ← T.mul_def, hf,
      T.tr_f (n+2) (n+2) hδ0 le_rfl (fun k hk => hΔ k (by omega))]
    simp only [Nat.sub_self, pow_zero, one_mul]
  have hu : T.tr (n+2) (T.comp (T.Vsg (n+1) 1 (n+2))
      (T.comp (raw811Cut T A (n+2)) (T.Vg (n+1) 1 (n+2)))) =
      T.tr (n+2) (T.comp (raw811Cut T A (n+2)) (T.f (n+2) (n+2))) := by
    rw [hv, hs, T.tr_comp, T.comp_assoc,
      ← T.mul_def (T.f (n+2) (n+2)) (T.f (n+2) (n+2)), hf]
  rw [ht, hu, div_self (hΔ (n+2) (by omega)), one_mul]
  calc
    _ = ((ribbonScalar A n)⁻¹)^4 *
      ((JW.Δ T.δ n / T.θg (n+1) 1 n) *
        T.tr n (T.comp (T.Vsg (n+1) 1 n)
          (T.comp (raw811Cut T A (n+2)) (T.Vg (n+1) 1 n)))) +
      ((ribbonScalar A (n+2))⁻¹)^4 * T.tr (n+2)
        (T.comp (raw811Cut T A (n+2)) (T.f (n+2) (n+2))) := by ring
    _ = _ := by rw [hl]

/-- The actual full-bundle parallel has the two adjacent all-color Jones
readouts, with the TL signs retained through Δ. Formal guards are discharged. -/
theorem formal_actual811_fundamental_parallel (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) (n : ℕ) :
    zeroFramed811ParallelReadout T RatFunc.X (n+1) 1 =
      JW.Δ T.δ n * Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 n +
      JW.Δ T.δ (n+2) * Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+2) := by
  have hq1 := Recon.Specialise.qint_X_ne (K := ℚ) 1 (by omega)
  have hq2 := Recon.Specialise.qint_X_ne (K := ℚ) 2 (by omega)
  have h4 := h4_of_qint (RatFunc.X : RatFunc ℚ) hq1
  have hδ0 := δ_ne_of_qint (RatFunc.X : RatFunc ℚ) hδ hq1 hq2
  have hΔ := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero hδ (n+2)
    (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk)
  have hθ : T.θg (n+1) 1 n ≠ 0 := by
    rw [T.θg_engine RatFunc.X RatFunc.X_ne_zero h4 hδ hδ0
      (by unfold TLCat.Adm; omega) (fun k hk => hΔ k (by omega))]
    apply Recon.Specialise.theta_ne_of (L := n+3)
      (Recon.Specialise.qfact_ne_of (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk))
    · simp only [Engine.adm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    · omega
  rw [actual811_fundamental_parallel_closed_cuts T D RatFunc.X RatFunc.X_ne_zero
    hδ hδ0 n hΔ hθ]
  have hc (c : ℕ) :
      ((ribbonScalar (RatFunc.X : RatFunc ℚ) c)⁻¹)^4 *
        T.tr c (T.comp (raw811Cut T RatFunc.X c) (T.f c c)) =
      JW.Δ T.δ c * Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 c := by
    have h := formal_jones_actual_raw_cut T D hδ c
    have hm : (-1)^c * (RatFunc.X : RatFunc ℚ)^(c^2+2*c) = ribbonScalar RatFunc.X c := by
      unfold ribbonScalar; rw [show c^2+2*c=c*(c+2) by ring]
    rw [hm] at h
    have hd := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero hδ c
      (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk)
    have he := (eq_div_iff (hd c le_rfl)).mp h
    have hp : (ribbonScalar (RatFunc.X : RatFunc ℚ) c)^(-4 : ℤ) =
        ((ribbonScalar RatFunc.X c)⁻¹)^4 := by simp only [zpow_neg,zpow_ofNat,inv_pow]
    rw [hp] at he
    simpa only [mul_comm] using he.symm
  rw [hc n, hc (n+2)]

/-- Actual ordered whole-bundle meridian/fundamental readout. The two
coefficients belong to the output colors, as required for λμ. -/
theorem formal_actual811_relative_mixed_jones (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) (n : ℕ) :
    relativeMixedMeridianReadout811 T RatFunc.X n =
      -Engine.casimir RatFunc.X n * JW.Δ T.δ n *
        Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 n +
      -Engine.casimir RatFunc.X (n+2) * JW.Δ T.δ (n+2) *
        Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+2) := by
  have hu := formal_actual811_relative_upper_jones T D hδ n
  have hf := formal_actual811_fundamental_parallel T D hδ n
  rw [actual811_relative_upper_linear_combination,
    actual811_relative_fundamental_is_bundle, hf] at hu
  linear_combination hu

#print axioms formal_actual811_fundamental_parallel
#print axioms formal_actual811_relative_mixed_jones
#print axioms actual811_cut_lower_vertex_naturality
#print axioms actual811_fundamental_parallel_closed_cuts
end JonesRec.Skein
