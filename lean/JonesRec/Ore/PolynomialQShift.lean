import JonesRec.Holonomic.ReciprocalBaseSemantics

/-! External-index shifts of operator coefficients. Outer variable is the
base parameter v; inner variable Q acts by v^n. -/
namespace JonesRec.Ore
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

/-- Substitute Q by v^j Q, leaving the base parameter v unchanged. -/
def polynomialQShift (j : ℕ) : R[X][X] →+* R[X][X] :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
      (Polynomial.C Polynomial.X * Polynomial.X^j)) Polynomial.X

theorem polynomialQShift_expansion (j : ℕ) (p : R[X][X]) :
    polynomialQShift j p = ∑ k ∈ p.support, ∑ l ∈ (p.coeff k).support,
      monomial (k+j*l) (monomial l ((p.coeff k).coeff l)) := by
  simp only [polynomialQShift, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def,
    Finset.sum_mul, RingHom.comp_apply, ← C_mul_X_pow_eq_monomial]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  simp only [mul_pow, ← map_pow, ← pow_mul]
  rw [map_mul, pow_add]
  ring

/-- The extra base degree is bounded by shift times Q-degree. -/
theorem polynomialQShift_degree (j : ℕ) (p : R[X][X]) (a b : ℕ)
    (ha : p.natDegree ≤ a) (hb : ∀ k, (p.coeff k).natDegree ≤ b) :
    (polynomialQShift j p).natDegree ≤ a+j*b := by
  rw [polynomialQShift_expansion]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro l hl
  apply (Polynomial.natDegree_monomial_le _).trans
  exact Nat.add_le_add ((Polynomial.le_natDegree_of_mem_supp k hk).trans ha)
    (Nat.mul_le_mul_left j ((Polynomial.le_natDegree_of_mem_supp l hl).trans (hb k)))

theorem polynomialQShift_eval {K : Type*} [Field K] (f : ℚ →+* K)
    (v : K) (hv : v ≠ 0) (n : ℤ) (j : ℕ) (p : ℚ[X][X]) :
    Holonomic.ReciprocalProduct.coefficientEval f v n (polynomialQShift j p) =
      Holonomic.ReciprocalProduct.coefficientEval f v (n+j) p := by
  have h : (Holonomic.ReciprocalProduct.coefficientEval f v n).comp (polynomialQShift j) =
      Holonomic.ReciprocalProduct.coefficientEval f v (n+j) := by
    apply Polynomial.ringHom_ext
    · intro c
      have hc :
          (Holonomic.ReciprocalProduct.coefficientEval f v n).comp
            (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
              (Polynomial.C Polynomial.X * Polynomial.X^j)) =
          Polynomial.eval₂RingHom f (v^(n+j)) := by
        apply Polynomial.ringHom_ext
        · intro a; simp [Holonomic.ReciprocalProduct.coefficientEval]
        · simp [Holonomic.ReciprocalProduct.coefficientEval, zpow_add₀ hv]
      simpa [polynomialQShift, Holonomic.ReciprocalProduct.coefficientEval] using
        DFunLike.congr_fun hc c
    · simp [polynomialQShift, Holonomic.ReciprocalProduct.coefficientEval]
  exact DFunLike.congr_fun h p

end
end JonesRec.Ore
