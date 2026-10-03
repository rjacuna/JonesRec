import JonesRec.Recon.Plat.Integrality
import Mathlib.RingTheory.Algebraic.Basic

/-! Faithful evaluation at a transcendental parameter transports symbolic
identities back to integral Laurent polynomials without numerical samples. -/
namespace JonesRec.Recon
open LaurentPolynomial

theorem eval₂_transcendental_injective {K : Type*} [Field K] [Algebra ℚ K]
    (u : Kˣ) (hu : Transcendental ℚ (u : K)) :
    Function.Injective (eval₂ (Int.castRingHom K) u) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨N,g,hg⟩ := f.exists_T_pow
  have h1 : eval₂ (Int.castRingHom K) u (Polynomial.toLaurent g) = 0 := by
    rw [hg,map_mul,hf,zero_mul]
  rw [eval₂_toLaurent] at h1
  have heval : Polynomial.aeval (u : K) (g.map (Int.castRingHom ℚ)) =
      Polynomial.eval₂ (Int.castRingHom K) (u : K) g := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have hzero : g.map (Int.castRingHom ℚ) = 0 := by
    apply (transcendental_iff_injective.mp hu)
    rw [heval,h1,map_zero]
  have hg0 : g = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    simpa only [Polynomial.map_zero] using hzero
  have h3 : f * T (N : ℤ) = 0 := by rw [← hg,hg0,map_zero]
  have h4 := congrArg (fun z => z * T (-(N : ℤ))) h3
  simpa only [mul_assoc,← T_add,add_neg_cancel,T_zero,mul_one,zero_mul] using h4

end JonesRec.Recon
#print axioms JonesRec.Recon.eval₂_transcendental_injective
