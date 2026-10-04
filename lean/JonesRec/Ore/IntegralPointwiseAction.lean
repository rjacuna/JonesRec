import JonesRec.Ore.ListPoly
import JonesRec.Recon.LaurentTranscendental

/-! Integral polynomial residuals represent the pointwise Ore action. This
interface concerns the same sequence at every index and assumes no recurrence. -/
namespace JonesRec.Ore
open Polynomial JonesRec.Ore.DCurv

 theorem coeffAt_integral {A : Dq} (i N : ℕ) (a : ℤ[X][X])
    (ha : A.coeff i = ιZ a) :
    coeffAt RatFunc.X A i N =
      algebraMap ℚ[X] (RatFunc ℚ) ((zToQ a).eval (X ^ N)) := by
  have hr' : ((1 : ℚ[X][X]).map (algebraMap ℚ[X] (RatFunc ℚ))).eval
      (RatFunc.X ^ N) ≠ 0 := by simp
  rw [coeffAt, ha, ιZ_eq, RingEquiv.symm_apply_apply]
  simp only [evq]
  rw [ιq_apply, ιq_apply, eval_div_of_ne hr', eval_map_pow, eval_map_pow]
  simp

 theorem integral_eval_map (a : ℤ[X][X]) (N : ℕ) :
    (a.eval (X ^ N)).map (Int.castRingHom ℚ) = (zToQ a).eval (X ^ N) := by
  change (a.eval (X ^ N)).map (Int.castRingHom ℚ) =
    (a.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).eval (X ^ N)
  rw [eval_map]
  simpa only [coe_mapRingHom, map_pow, map_X] using
    (eval₂_at_apply (p := a) (Polynomial.mapRingHom (Int.castRingHom ℚ))
      ((X : ℤ[X]) ^ N)).symm

 theorem coeffAt_integral_laurent {A : Dq} (i N : ℕ) (a : ℤ[X][X])
    (ha : A.coeff i = ιZ a) :
    coeffAt RatFunc.X A i N = ofLaurent (toLaurent (a.eval (X ^ N))) := by
  rw [coeffAt_integral i N a ha, ofLaurent_toLaurent, integral_eval_map]

 theorem eval_integral_at_power {K : Type*} [Field K] (q : K)
    (a : ℤ[X][X]) (N : ℕ) :
    (a.eval (X ^ N)).eval₂ (Int.castRingHom K) q =
      a.eval₂ (eval₂RingHom (Int.castRingHom K) q) (q ^ N) := by
  simpa only [coe_eval₂RingHom, eval₂_pow, eval₂_X] using
    (eval₂_at_apply (p := a) (eval₂RingHom (Int.castRingHom K) q)
      ((X : ℤ[X]) ^ N)).symm


/-- The residual is an integral Laurent polynomial, before any specialization. -/
noncomputable def integralResidual (a : ℕ → ℤ[X][X])
    (F : ℕ → LaurentPolynomial ℤ) (m N : ℕ) : LaurentPolynomial ℤ :=
  ∑ i ∈ Finset.range m, toLaurent ((a i).eval (X ^ N)) * F (N + i)

theorem ofLaurent_integralResidual (A : Dq) (a : ℕ → ℤ[X][X])
    (F : ℕ → LaurentPolynomial ℤ) (m N : ℕ)
    (ha : ∀ i < m, A.coeff i = ιZ (a i)) :
    ofLaurent (integralResidual a F m N) =
      ∑ i ∈ Finset.range m, coeffAt RatFunc.X A i N * ofLaurent (F (N + i)) := by
  simp only [integralResidual, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← coeffAt_integral_laurent i N (a i) (ha i (Finset.mem_range.mp hi))]

theorem eval_integralResidual {K : Type*} [Field K] (u : Kˣ)
    (a : ℕ → ℤ[X][X]) (F : ℕ → LaurentPolynomial ℤ) (m N : ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) u (integralResidual a F m N) =
      ∑ i ∈ Finset.range m,
        (a i).eval₂ (eval₂RingHom (Int.castRingHom K) (u : K)) ((u : K) ^ N) *
        LaurentPolynomial.eval₂ (Int.castRingHom K) u (F (N + i)) := by
  simp only [integralResidual, map_sum, map_mul, LaurentPolynomial.eval₂_toLaurent,
    eval_integral_at_power]


/-- A symbolic action identity at a transcendental parameter is faithful.
This is transport of a separately proved identity, not a finite-window test. -/
theorem pointwise_of_transcendental_action {K : Type*} [Field K] [Algebra ℚ K]
    (u : Kˣ) (hu : Transcendental ℚ (u : K))
    (A : Dq) (a : ℕ → ℤ[X][X]) (F : ℕ → LaurentPolynomial ℤ) (m N : ℕ)
    (ha : ∀ i < m, A.coeff i = ιZ (a i))
    (h : (∑ i ∈ Finset.range m,
      (a i).eval₂ (eval₂RingHom (Int.castRingHom K) (u : K)) ((u : K) ^ N) *
        LaurentPolynomial.eval₂ (Int.castRingHom K) u (F (N + i))) = 0) :
    (∑ i ∈ Finset.range m, coeffAt RatFunc.X A i N * ofLaurent (F (N + i))) = 0 := by
  have hz : integralResidual a F m N = 0 := by
    apply Recon.eval₂_transcendental_injective u hu
    rw [eval_integralResidual, map_zero, h]
  rw [← ofLaurent_integralResidual A a F m N ha, hz, map_zero]

end JonesRec.Ore
#print axioms JonesRec.Ore.coeffAt_integral_laurent
#print axioms JonesRec.Ore.eval_integral_at_power

#print axioms JonesRec.Ore.ofLaurent_integralResidual
#print axioms JonesRec.Ore.eval_integralResidual

#print axioms JonesRec.Ore.pointwise_of_transcendental_action
