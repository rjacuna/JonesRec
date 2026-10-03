import JonesRec.Skein.HalfTwistActual
import JonesRec.Skein.BoundaryGenerators
import JonesRec.Skein.LoopMatrixAction

/-! The checked local polynomial is transported to genuine colored TL
loop diagrams. The crossing inverses, the first loop, and the last loop
are bound by their existing geometric readouts, not candidate matrices. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K] [DecidableEq K]

theorem actual_pairLoop_halfTwist_vY (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) {L : ℕ}
    (hg : QSeries.Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    let Cp := T.compL (T.cross A n 1)
    let Cm := T.compL (T.cross A n (-1))
    let X := T.compL (firstPairLoop T A n)
    let Y := T.compL (lastPairLoop T hδ0 A n)
    ∀ i : Fin (Engine.dim n n),
      (Cp.comp ((Cp.comp (Y.comp Cm)).comp Cm))
          (T.vY n n n ((Engine.channels n n).get i)) =
        ((A ^ 2)⁻¹ • (X.comp (Cp.comp (Y.comp Cm))) - ((A ^ 2)⁻¹ ^ 2) • Y -
          (2 * (A ^ 2)⁻¹ * (-Engine.casimir A n) ^ 2) •
            (LinearMap.id : Module.End K (T.Hom n (n + n + n))))
          (T.vY n n n ((Engine.channels n n).get i)) := by
  dsimp only
  let w := fun i : Fin (Engine.dim n n) => T.vY n n n ((Engine.channels n n).get i)
  let t := fun i : Fin (Engine.dim n n) => Engine.twist A n n ((Engine.channels n n).get i) true
  let x := fun i : Fin (Engine.dim n n) => -Engine.casimir A ((Engine.channels n n).get i)
  have hi (i : Fin (Engine.dim n n)) : i.val ≤ n := by
    have h := i.isLt; have hd := dim_self n; omega
  have ht (i : Fin (Engine.dim n n)) : t i ≠ 0 := by
    dsimp only [t]
    rw [channels_self]
    exact twist_even_ne A hA n i.val (hi i)
  have hc (i : Fin (Engine.dim n n)) : T.comp (T.cross A n 1) (w i) = t i • w i := by
    simpa only [TLCat.cross, show (0 : ℤ) < 1 by decide, if_true,
      show Int.natAbs (1) ≠ 2 by decide, if_false, w, t] using
      T.sigma1_vY hA hδ n n ((Engine.channels n n).get i)
        (fun k hk => hΔ k (by omega))
  have hCp := LoopRowAction.diagonal (T.compL (T.cross A n 1)) t w hc
  have hCm : LoopRowAction (T.compL (T.cross A n (-1)))
      (Matrix.diagonal (fun i => (t i)⁻¹)) w := by
    apply LoopRowAction.diagonal
    intro i
    have h := congrArg (fun C => T.comp C (w i)) (T.cross_inv A hA hδ n 1 (by decide))
    rw [T.mul_def, T.comp_assoc, hc i, T.comp_smul_right, T.one_def, T.id_comp] at h
    change T.comp (T.cross A n (-1)) (w i) = (t i)⁻¹ • w i
    calc
      _ = (t i)⁻¹ • (t i • T.comp (T.cross A n (-1)) (w i)) := by
        rw [smul_smul, inv_mul_cancel₀ (ht i), one_smul]
      _ = (t i)⁻¹ • w i := by rw [h]
  have hX : LoopRowAction (T.compL (firstPairLoop T A n)) (Matrix.diagonal x) w := by
    apply LoopRowAction.diagonal
    intro i
    have hcBound : (Engine.channels n n).get i ≤ 2 * n := by
      have hib := hi i
      rw [channels_self]
      omega
    exact firstPairLoop_vY T D A hA h4 hδ hδ0 n n _
      (fun k hk => hΔ k (by omega)) (fun k hk hb => hq k hk (by omega))
  have hY : LoopRowAction (T.compL (lastPairLoop T hδ0 A n)) (loopSigma A n) w :=
    lastPairLoop_vY T D hδ0 A hA h4 hδ hg n n (by omega) (by omega) hΔ hq
  exact halfTwist_map_readout w _ _ _ _ t x (A ^ 2) (-Engine.casimir A n)
    hCp hCm hX (loopSigma A n) hY (actual_halfTwist_generic A hA hg n hL)

#print axioms actual_pairLoop_halfTwist_vY

/-- The genuine local polynomial identity on the full projected generated
colored boundary space, which is preserved by the braid operations. -/
theorem actual_pairLoop_halfTwist_Vsand (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) {L : ℕ}
    (hg : QSeries.Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    (w : T.Hom n (n + n + n)) (hw : w ∈ T.Vsand n n n) :
    let Cp := T.compL (T.cross A n 1)
    let Cm := T.compL (T.cross A n (-1))
    let X := T.compL (firstPairLoop T A n)
    let Y := T.compL (lastPairLoop T hδ0 A n)
    (Cp.comp ((Cp.comp (Y.comp Cm)).comp Cm)) w =
      ((A ^ 2)⁻¹ • (X.comp (Cp.comp (Y.comp Cm))) - ((A ^ 2)⁻¹ ^ 2) • Y -
        (2 * (A ^ 2)⁻¹ * (-Engine.casimir A n) ^ 2) •
          (LinearMap.id : Module.End K (T.Hom n (n + n + n)))) w := by
  dsimp only
  let Cp : Module.End K (T.Hom n (n + n + n)) := T.compL (T.cross A n 1)
  let Cm : Module.End K (T.Hom n (n + n + n)) := T.compL (T.cross A n (-1))
  let X : Module.End K (T.Hom n (n + n + n)) := T.compL (firstPairLoop T A n)
  let Y : Module.End K (T.Hom n (n + n + n)) := T.compL (lastPairLoop T hδ0 A n)
  let f := Cp.comp ((Cp.comp (Y.comp Cm)).comp Cm)
  let g := (A ^ 2)⁻¹ • (X.comp (Cp.comp (Y.comp Cm))) - ((A ^ 2)⁻¹ ^ 2) • Y -
    (2 * (A ^ 2)⁻¹ * (-Engine.casimir A n) ^ 2) •
      (LinearMap.id : Module.End K (T.Hom n (n + n + n)))
  change f w = g w
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨c, hc⟩ := T.spanY_core hδ0 n n n (fun k hk => hΔ k (by omega)) hu
  rw [hc, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [map_smul, map_smul]
  congr 1
  by_cases hm : y ∈ Engine.channels n n
  · have hm' : y ∈ (List.range (n + 1)).map (2 * ·) := List.mem_of_mem_filter hm
    simp only [List.mem_map, List.mem_range] at hm'
    obtain ⟨a, ha, rfl⟩ := hm'
    have hi : a < Engine.dim n n := by rw [dim_self]; exact ha
    have he := actual_pairLoop_halfTwist_vY T D A hA h4 hδ hδ0 hg n hL hΔ hq ⟨a, hi⟩
    simpa only [channels_self] using he
  · rw [T.vY_chan_zero n n y hm, map_zero, map_zero]

#print axioms actual_pairLoop_halfTwist_Vsand
end JonesRec.Skein
