import JonesRec.Ore.Ann
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Minimum Ore order equals the dimension of the cyclic image

This proves the dimension formula from right division. No recurrence order
or dimension equality is accepted as a literature axiom.
-/
namespace JonesRec.Ore
open SkewPolynomial Module
noncomputable section
variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

def coefficientMap (j : ℕ) : SkewPolynomial F →ₗ[F] F where
  toFun p := p.coeff j
  map_add' p q := SkewPolynomial.coeff_add p q j
  map_smul' _ _ := rfl

/-- Operators of order strictly less than `d`, in coefficient coordinates. -/
def truncatedOperator (d : ℕ) : (Fin d → F) →ₗ[F] SkewPolynomial F :=
  ∑ i : Fin d, (LinearMap.proj i).smulRight (monomial i 1)

omit [MulSemiringAction (Multiplicative ℕ) F] in
theorem coeff_truncatedOperator (d : ℕ) (v : Fin d → F) (j : ℕ) :
    (truncatedOperator d v).coeff j = if h : j < d then v ⟨j,h⟩ else 0 := by
  classical
  simp only [truncatedOperator, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  change (∑ i : Fin d, v i • monomial i 1).coeff j = _
  have hsum : (∑ i : Fin d, v i • monomial i 1).coeff j =
      ∑ i : Fin d, if (i : ℕ) = j then v i else 0 := by
    change coefficientMap j (∑ i : Fin d, v i • monomial i 1) = _
    rw [map_sum]
    simp only [map_smul]
    change (∑ i : Fin d, v i * (monomial i 1 : SkewPolynomial F).coeff j) = _
    simp only [coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [hsum]
  by_cases hj : j < d
  · rw [dif_pos hj, Finset.sum_eq_single ⟨j,hj⟩]
    · simp
    · intro i hi hne
      exact if_neg (fun he => hne (Fin.ext he))
    · simp
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (fun he : (i : ℕ) = j => hj (he ▸ i.isLt))

omit [MulSemiringAction (Multiplicative ℕ) F] in
theorem truncatedOperator_ordLT (d : ℕ) (v : Fin d → F) :
    OrdLT (truncatedOperator d v) d := by
  intro j hj
  rw [coeff_truncatedOperator, dif_neg (by omega)]

omit [MulSemiringAction (Multiplicative ℕ) F] in
theorem truncatedOperator_coeffs {d : ℕ} (p : SkewPolynomial F) (hp : OrdLT p d) :
    truncatedOperator d (fun i => p.coeff i) = p := by
  ext j
  rw [coeff_truncatedOperator]
  split_ifs with h
  · rfl
  · exact (hp j (by omega)).symm

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- `theta` is the generic action map onto the cyclic image. Multiples of
`A` are killed; no relation of smaller order is killed. -/
def cyclicImageEquiv (theta : SkewPolynomial F →ₗ[F] V)
    (hs : Function.Surjective theta) (A : SkewPolynomial F) (d : ℕ)
    (hA : ExactOrd A d) (hmul : ∀ p, theta (p*A) = 0)
    (hmin : ∀ p, OrdLT p d → theta p = 0 → p = 0) :
    (Fin d → F) ≃ₗ[F] V := by
  apply LinearEquiv.ofBijective (theta.comp (truncatedOperator d))
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hz : theta (truncatedOperator d v) = 0 := hv
    have hp := hmin _ (truncatedOperator_ordLT d v) hz
    funext i
    have hc := congrArg (fun p : SkewPolynomial F => p.coeff i) hp
    simpa [coeff_truncatedOperator, i.isLt] using hc
  · intro v
    obtain ⟨p, rfl⟩ := hs v
    obtain ⟨q,r,hqr,hr⟩ := exists_rightDiv A d hA p
    refine ⟨fun i => r.coeff i, ?_⟩
    change theta (truncatedOperator d (fun i => r.coeff i)) = theta p
    rw [truncatedOperator_coeffs r hr, hqr, map_add, hmul, zero_add]

theorem minimum_order_eq_finrank (theta : SkewPolynomial F →ₗ[F] V)
    (hs : Function.Surjective theta) (A : SkewPolynomial F) (d : ℕ)
    (hA : ExactOrd A d) (hmul : ∀ p, theta (p*A) = 0)
    (hmin : ∀ p, OrdLT p d → theta p = 0 → p = 0) :
    d = Module.finrank F V := by
  simpa using (cyclicImageEquiv theta hs A d hA hmul hmin).finrank_eq

end
end JonesRec.Ore
#print axioms JonesRec.Ore.minimum_order_eq_finrank
