import JonesRec.Skein.PhysicalLoopConjugacy
import JonesRec.Skein.InverseBraidLoopConjugacy

/-! The second mixed loop conjugacy, on the actual projected colored
boundary space. Together with the independently proved first local
half-twist polynomial, it yields the positive second-generator DAG image. -/
namespace JonesRec.Skein
open JonesRec.TLC Polynomial
universe u
variable {K : Type*} [Field K]

theorem physical_inverse_pairLoop_conjugacy (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) [Ore.QGeneric (A ^ 2)]
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    (w : T.Hom n (n + n + n)) (hw : w ∈ T.Vsand n n n) :
    T.comp (T.cross A n (-1))
      (T.comp (lastPairLoop T hδ0 A n) (T.comp (T.cross A n 1) w)) =
    T.comp (T.cross A n 2)
      (T.comp (firstPairLoop T A n) (T.comp (T.cross A n (-2)) w)) := by
  obtain ⟨p, hp⟩ := actual_loop_spectrum_polynomial A hA n
  have hfirst (u : T.Hom n (n + n + n)) (hu : u ∈ T.Vsand n n n) :
      Polynomial.aeval (T.compL (T.cross A n 1)) p u =
        T.comp (firstPairLoop T A n) u := by
    obtain ⟨z, hz, rfl⟩ := hu
    exact firstPairLoop_polynomial_sw T D A hA h4 hδ hδ0 n hΔ hq p hp z hz
  have hlast (u : T.Hom n (n + n + n)) (hu : u ∈ T.Vsand n n n) :
      Polynomial.aeval (T.compL (T.cross A n 2)) p u =
        T.comp (lastPairLoop T hδ0 A n) u := by
    obtain ⟨z, hz, rfl⟩ := hu
    exact lastPairLoop_polynomial_sw T D A hA h4 hδ hδ0 n hΔ hq p hp z hz
  have hpos : T.comp (T.cross A n 1) w ∈ T.Vsand n n n := by
    simpa only [TLCat.cross, show (0 : ℤ) < 1 by decide, if_true,
      show Int.natAbs (1) ≠ 2 by decide, if_false] using
      firstCross_mem_Vsand T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) hw
  have hneg : T.comp (T.cross A n (-2)) w ∈ T.Vsand n n n := by
    simpa only [TLCat.cross, show ¬ (0 : ℤ) < -2 by decide, if_false, if_true,
      show Int.natAbs (-2) = 2 by decide] using
      lastCross_mem_Vsand T A⁻¹ (inv_ne_zero hA) hδ.inv hδ0 n
        (fun k hk => hΔ k (by omega)) hw
  have hc := inverse_braid_polynomial_conjugacy
    (blockCrossEquiv T A hA hδ n n 1 (by decide))
    (blockCrossEquiv T A hA hδ n n 2 (by decide))
    (blockCrossEquiv_braid T A hA hδ n n) p
  have he := congrArg (fun f : Module.End K (T.Hom n (n + n + n)) => f w) hc
  change T.comp (T.cross A n (-1))
      (Polynomial.aeval (T.compL (T.cross A n 2)) p (T.comp (T.cross A n 1) w)) =
    T.comp (T.cross A n 2)
      (Polynomial.aeval (T.compL (T.cross A n 1)) p (T.comp (T.cross A n (-2)) w)) at he
  rw [hlast _ hpos, hfirst _ hneg] at he
  exact he

#print axioms physical_inverse_pairLoop_conjugacy
end JonesRec.Skein
