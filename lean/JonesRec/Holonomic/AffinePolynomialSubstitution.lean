import JonesRec.Holonomic.AffineSourceSubstitution

namespace JonesRec.Holonomic.AffinePolynomialSubstitution
open MvPolynomial
variable {K : Type*} [Field K] {r s : ℕ}

def exponent (e : Fin r →₀ ℕ) (b : Fin r → AffineIndex s) : AffineIndex s :=
  AffineIndex.substitute ⟨0, fun i => (e i : ℤ)⟩ b

noncomputable def clearingExponent (p : MvPolynomial (Fin r) K)
    (b : Fin r → AffineIndex s) (j : Fin s) : ℕ :=
  ∑ e ∈ p.support, (-(exponent e b).coeff j).toNat

theorem clearing_bound (p : MvPolynomial (Fin r) K) (b : Fin r → AffineIndex s)
    (e : Fin r →₀ ℕ) (he : e ∈ p.support) (j : Fin s) :
    -(clearingExponent p b j : ℤ) ≤ (exponent e b).coeff j := by
  have h : (-(exponent e b).coeff j).toNat ≤ clearingExponent p b j :=
    Finset.single_le_sum (f := fun e => (-(exponent e b).coeff j).toNat) (fun _ _ => Nat.zero_le _) he
  omega

noncomputable def polynomial (v : K) (p : MvPolynomial (Fin r) K)
    (b : Fin r → AffineIndex s) : MvPolynomial (Fin s) K :=
  ∑ e ∈ p.support, C (p.coeff e * v ^ (exponent e b).constant) *
    AffineMonomial.monomialOf (fun j =>
      ((clearingExponent p b j : ℤ) + (exponent e b).coeff j).toNat)

theorem monomial_eval (v : K) (hv : v ≠ 0) (b : Fin r → AffineIndex s)
    (e : Fin r →₀ ℕ) (n : Index s) :
    (∏ i, (v ^ (b i).eval n) ^ e i) = v ^ (exponent e b).eval n := by
  rw [show (exponent e b).eval n = ∑ i, (e i : ℤ) * (b i).eval n by
    rw [exponent, AffineIndex.substitute_eval]; simp [AffineIndex.eval, AffineIndex.linear]]
  exact AffineMonomial.product_powers v hv (fun i => (b i).eval n) (fun i => e i) Finset.univ

/-- Affine substitution of a polynomial is a polynomial divided by a single
explicit Laurent monomial. That monomial is absorbed by the geometric part
of the source, never by a potentially vanishing factorial. -/
theorem polynomial_eval (v : K) (hv : v ≠ 0) (p : MvPolynomial (Fin r) K)
    (b : Fin r → AffineIndex s) (n : Index s) :
    eval (fun j => v ^ n j) (polynomial v p b) =
      v ^ (∑ j, (clearingExponent p b j : ℤ) * n j) *
        eval (fun i => v ^ (b i).eval n) p := by
  classical
  rw [polynomial, map_sum, eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have ht : ∀ j, (((clearingExponent p b j : ℤ) + (exponent e b).coeff j).toNat : ℤ) =
      (clearingExponent p b j : ℤ) + (exponent e b).coeff j := by
    intro j
    have := clearing_bound p b e he j
    omega
  rw [eval_mul, eval_C, AffineMonomial.monomialOf_eval v hv, monomial_eval v hv]
  simp only [ht, add_mul, Finset.sum_add_distrib]
  simp only [AffineIndex.eval, AffineIndex.linear, zpow_add₀ hv]
  ring


end JonesRec.Holonomic.AffinePolynomialSubstitution
