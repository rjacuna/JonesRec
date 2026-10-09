import JonesRec.Ore.QShift

/-!
# Coefficient specialization of Ore operators

The residue meridian stays an indeterminate. `epsilon` specializes
coefficients and makes the twist trivial; it never evaluates a sequence.
The generic convention is E Q = q Q E. The inverse-q convention gives
Q E = q E Q, recorded explicitly below.
-/
namespace JonesRec.Ore
open Polynomial SkewPolynomial Multiplicative
noncomputable section
variable {R k : Type*} [CommRing R] [Field k]
    [MulSemiringAction (Multiplicative ℕ) R]

def classicalCoefficients (epsilon : R →+* k) (p : SkewPolynomial R) : k[X] :=
  toPoly (mapCoeffs epsilon p)

omit [MulSemiringAction (Multiplicative ℕ) R] in
@[simp] theorem coeff_classicalCoefficients (epsilon : R →+* k)
    (p : SkewPolynomial R) (j : ℕ) :
    (classicalCoefficients epsilon p).coeff j = epsilon (p.coeff j) := by
  simp [classicalCoefficients]

/-- At q=1 the twist disappears, so coefficient specialization is a ring map. -/
def classicalSpecialization (epsilon : R →+* k)
    (hsigma : ∀ (n : ℕ) (a : R), epsilon (ofAdd n • a) = epsilon a) :
    SkewPolynomial R →+* k[X] where
  toFun := classicalCoefficients epsilon
  map_one' := by ext j; simp [SkewPolynomial.coeff_one, Polynomial.coeff_one, eq_comm]
  map_zero' := by ext j; simp
  map_add' p q := by ext j; simp
  map_mul' p q := by
    ext j
    simp only [coeff_classicalCoefficients, Ore.coeff_mul, map_sum, map_mul,
      hsigma, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => epsilon (p.coeff i) * epsilon (q.coeff j))]

omit [MulSemiringAction (Multiplicative ℕ) R] in
/-- A monic regular Ore relation retains its order on specialization. -/
theorem classicalSpecialization_degree (epsilon : R →+* k)
    (p : SkewPolynomial R) (d : ℕ) (hbound : OrdLT p (d+1))
    (hmonic : p.coeff d = 1) :
    (classicalCoefficients epsilon p).Monic ∧
    (classicalCoefficients epsilon p).natDegree = d := by
  have hc : (classicalCoefficients epsilon p).coeff d = 1 := by simp [hmonic]
  have hd : (classicalCoefficients epsilon p).natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp only [coeff_classicalCoefficients, hbound j (by omega), map_zero]
    · rw [hc]; exact one_ne_zero
  refine ⟨?_, hd⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]

/-- The user's Q E = q E Q convention uses the inverse q-shift. -/
theorem QWeyl.Q_mul_E {K : Type*} [Field K] (q : K) (hq : q ≠ 0) :
    (SkewPolynomial.C (QRat.ofRat q⁻¹ RatFunc.X) : QWeyl K q⁻¹) *
      SkewPolynomial.monomial 1 1 =
    SkewPolynomial.C (QRat.ofRat q⁻¹ (RatFunc.C q)) *
      SkewPolynomial.monomial 1 1 *
      SkewPolynomial.C (QRat.ofRat q⁻¹ RatFunc.X) := by
  rw [mul_assoc, QWeyl.E_mul_X K (inv_ne_zero hq), ← mul_assoc,
    ← SkewPolynomial.C_mul]
  congr 1
  apply congrArg SkewPolynomial.C
  rw [← map_mul]
  congr 1
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]

end
end JonesRec.Ore
#print axioms JonesRec.Ore.classicalSpecialization
#print axioms JonesRec.Ore.classicalSpecialization_degree
#print axioms JonesRec.Ore.QWeyl.Q_mul_E
