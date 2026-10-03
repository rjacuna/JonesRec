import JonesRec.Skein.BoundaryGenerators
import JonesRec.Skein.BraidLoopConjugacy
import JonesRec.Skein.EvenChannelSpectrum

/-! The spectral polynomial is bound to the actual pair-loop diagrams on
their actual colored fusion trees. This is the geometric seed for using
Reidemeister III to transport the second-generator half-twist relation. -/
namespace JonesRec.Skein
open JonesRec.TLC Polynomial
universe u
variable {K : Type*} [Field K]

theorem actual_loop_spectrum_polynomial (A : K) (hA : A ≠ 0)
    [Ore.QGeneric (A ^ 2)] (n : ℕ) :
    ∃ p : K[X], ∀ i : Fin (n + 1),
      p.eval (Engine.twist A n n (2 * i.val) true) = -Engine.casimir A (2 * i.val) := by
  exact loop_spectrum_polynomial _ _ (twist_even_injective A hA n)

theorem firstPairLoop_polynomial_vY (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n j : ℕ)
    (hΔ : ∀ k ≤ 2 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    (p : K[X]) (hp : ∀ i : Fin (n + 1),
      p.eval (Engine.twist A n n (2 * i.val) true) = -Engine.casimir A (2 * i.val))
    (i : Fin (n + 1)) :
    aeval (T.compL (T.cross A n 1)) p (T.vY n n j (2 * i.val)) =
      T.comp (firstPairLoop T A n) (T.vY n n j (2 * i.val)) := by
  have hc : (T.compL (T.cross A n 1)) (T.vY n n j (2 * i.val)) =
      Engine.twist A n n (2 * i.val) true • T.vY n n j (2 * i.val) := by
    change T.comp (T.cross A n 1) _ = _
    simpa only [TLCat.cross, show (0 : ℤ) < 1 by decide, if_true,
      show Int.natAbs (1) ≠ 2 by decide, if_false] using
      T.sigma1_vY hA hδ n j (2 * i.val) (fun k hk => hΔ k (by omega))
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hc, hp]
  exact (firstPairLoop_vY T D A hA h4 hδ hδ0 n j (2 * i.val)
    (fun k hk => hΔ k (by omega)) (fun k hk hb => hq k hk (by omega))).symm

theorem lastPairLoop_polynomial_vE (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n j : ℕ)
    (hΔ : ∀ k ≤ 2 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    (p : K[X]) (hp : ∀ i : Fin (n + 1),
      p.eval (Engine.twist A n n (2 * i.val) true) = -Engine.casimir A (2 * i.val))
    (i : Fin (n + 1)) :
    aeval (T.compL (T.cross A n 2)) p (T.vE hδ0 n n j (2 * i.val)) =
      T.comp (lastPairLoop T hδ0 A n) (T.vE hδ0 n n j (2 * i.val)) := by
  have hc : (T.compL (T.cross A n 2)) (T.vE hδ0 n n j (2 * i.val)) =
      Engine.twist A n n (2 * i.val) true • T.vE hδ0 n n j (2 * i.val) := by
    change T.comp (T.cross A n 2) _ = _
    simpa only [TLCat.cross, show (0 : ℤ) < 2 by decide, if_true,
      show Int.natAbs (2) = 2 by decide] using
      T.sigma2_vE hA hδ hδ0 n j (2 * i.val) (fun k hk => hΔ k (by omega))
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hc, hp]
  exact (lastPairLoop_vE T D hδ0 A hA h4 hδ n j (2 * i.val)
    (fun k hk => hΔ k (by omega)) (fun k hk hb => hq k hk (by omega))).symm

/-- Actual generated, projected tangles are spanned by the fusion trees.
Consequently the spectral identity holds on the entire colored boundary
space, not merely on sampled eigenvectors. -/
theorem firstPairLoop_polynomial_sw (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    (p : K[X]) (hp : ∀ i : Fin (n + 1),
      p.eval (Engine.twist A n n (2 * i.val) true) = -Engine.casimir A (2 * i.val))
    (w : T.Hom n (n + n + n)) (hw : w ∈ T.Gen n (n + n + n)) :
    aeval (T.compL (T.cross A n 1)) p (T.sw n n n w) =
      T.comp (firstPairLoop T A n) (T.sw n n n w) := by
  obtain ⟨c, hc⟩ := T.spanY_core hδ0 n n n (fun k hk => hΔ k (by omega)) hw
  change aeval (T.compL (T.cross A n 1)) p (T.sw n n n w) =
    (T.compL (firstPairLoop T A n)) (T.sw n n n w)
  rw [hc, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [map_smul, map_smul]
  congr 1
  by_cases hm : y ∈ Engine.channels n n
  · have hm' : y ∈ (List.range (n + 1)).map (2 * ·) := List.mem_of_mem_filter hm
    simp only [List.mem_map, List.mem_range] at hm'
    obtain ⟨a, ha, rfl⟩ := hm'
    exact firstPairLoop_polynomial_vY T D A hA h4 hδ hδ0 n n
      (fun k hk => hΔ k (by omega)) hq p hp ⟨a, ha⟩
  · rw [T.vY_chan_zero n n y hm, map_zero, map_zero]

theorem lastPairLoop_polynomial_sw (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    (p : K[X]) (hp : ∀ i : Fin (n + 1),
      p.eval (Engine.twist A n n (2 * i.val) true) = -Engine.casimir A (2 * i.val))
    (w : T.Hom n (n + n + n)) (hw : w ∈ T.Gen n (n + n + n)) :
    aeval (T.compL (T.cross A n 2)) p (T.sw n n n w) =
      T.comp (lastPairLoop T hδ0 A n) (T.sw n n n w) := by
  obtain ⟨c, hc⟩ := T.spanE_core hδ0 n n n (fun k hk => hΔ k (by omega)) hw
  change aeval (T.compL (T.cross A n 2)) p (T.sw n n n w) =
    (T.compL (lastPairLoop T hδ0 A n)) (T.sw n n n w)
  rw [hc, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [map_smul, map_smul]
  congr 1
  by_cases hm : y ∈ Engine.channels n n
  · have hm' : y ∈ (List.range (n + 1)).map (2 * ·) := List.mem_of_mem_filter hm
    simp only [List.mem_map, List.mem_range] at hm'
    obtain ⟨a, ha, rfl⟩ := hm'
    exact lastPairLoop_polynomial_vE T D A hA h4 hδ hδ0 n n
      (fun k hk => hΔ k (by omega)) hq p hp ⟨a, ha⟩
  · rw [T.vE_chan_zero hδ0 n n y hm, map_zero, map_zero]

#print axioms firstPairLoop_polynomial_vY
#print axioms lastPairLoop_polynomial_vE
#print axioms firstPairLoop_polynomial_sw
#print axioms lastPairLoop_polynomial_sw
end JonesRec.Skein
