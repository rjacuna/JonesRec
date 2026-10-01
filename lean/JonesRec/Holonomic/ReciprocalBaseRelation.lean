import JonesRec.Holonomic.ReciprocalBaseDegree
import JonesRec.Holonomic.ReciprocalRelation
import JonesRec.Ore.BasePolynomialMatrix

/-! Source-derived base-parameter bounds survive coefficient transposition and
bounded minors. Coefficients are represented as ℚ[Q][v], with v outermost. -/
namespace JonesRec.Holonomic.ReciprocalProduct
open Polynomial
noncomputable section
variable {α : Type*} {r : ℕ}

def rationalSplit : BaseCoefficientRing (r+1) →+*
    MvPolynomial (Fin r) (Polynomial ℚ) :=
  ExternalVariable.split.comp (MvPolynomial.map (Int.castRingHom ℚ))

def matrixPolynomial (I : Finset α) (a : α → AffineIndex (r+1))
    (i : ShiftLabels I a) : Polynomial (MvPolynomial (Fin r) (Polynomial ℚ)) :=
  (basePolynomial I a (relationBox I a) (relationShift I a i)).map rationalSplit

def baseRelationBound (I : Finset α) (a : α → AffineIndex (r+1)) : ℕ :=
  (relationExternalCount I a * relationInternalCount I a ^ r) *
    (2*(baseRadius I a (relationBox I a)).toNat)

lemma affine_degree_budget (I : Finset α) (a : α → AffineIndex (r+1))
    (j : Fin (r+1)) :
    (∑ t ∈ I, ((a t).shiftUpper (relationBox I a)-
        (a t).shiftLower (relationBox I a)).toNat * (2*((a t).coeff j).natAbs)) ≤
      slopeComplexity I a * relationExternalCount I a +
        slopeComplexity I a * relationInternalCount I a := by
  simp only [width_nat]
  rw [← Nat.mul_add, slopeComplexity, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  have hbound : ∀ l, relationBox I a l ≤ relationExternalCount I a + relationInternalCount I a := by
    intro l
    refine Fin.cases ?_ (fun _ => ?_) l <;> simp [relationBox]
  have hw := Finset.sum_le_sum (s := Finset.univ)
    (fun l _ => Nat.mul_le_mul_left (((a t).coeff l).natAbs) (hbound l))
  rw [← Finset.sum_mul] at hw
  have hj : ((a t).coeff j).natAbs ≤ ∑ l, ((a t).coeff l).natAbs :=
    Finset.single_le_sum (f := fun l => ((a t).coeff l).natAbs)
      (fun l _ => Nat.zero_le _) (Finset.mem_univ j)
  calc
    _ ≤ ((∑ l, ((a t).coeff l).natAbs) *
        (relationExternalCount I a + relationInternalCount I a)) *
        (2*(∑ l, ((a t).coeff l).natAbs)) :=
      Nat.mul_le_mul hw (Nat.mul_le_mul_left 2 hj)
    _ = _ := by ring

lemma matrixPolynomial_support (I : Finset α) (a : α → AffineIndex (r+1))
    (i : ShiftLabels I a) (k : ℕ) :
    ((matrixPolynomial I a i).coeff k).support ⊆
      monomialBox r (slopeComplexity I a * relationExternalCount I a +
        slopeComplexity I a * relationInternalCount I a) := by
  intro e he
  rw [matrixPolynomial, Polynomial.coeff_map] at he
  obtain ⟨l,hl⟩ := ExternalVariable.support_split
    (MvPolynomial.map (Int.castRingHom ℚ)
      ((basePolynomial I a (relationBox I a) (relationShift I a i)).coeff k)) e he
  have hsource := MvPolynomial.support_map_subset _ _ hl
  apply mem_monomialBox
  intro j
  have h := basePolynomial_support I a (relationBox I a) (relationShift I a i)
    (relationShift_mem_box I a i) k (e.cons l) hsource j.succ
  simpa using h.trans (affine_degree_budget I a j.succ)

/-- A nonzero polynomial coefficient relation with a base-v degree budget
computed from the source alone. This is the bounded-minor conclusion, not an
assumed recurrence or a bound on external Q-degree. -/
theorem exists_bounded_base_relation (I : Finset α) (a : α → AffineIndex (r+1)) :
    ∃ c : ShiftLabels I a → Polynomial (Polynomial ℚ),
      (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ baseRelationBound I a) ∧
      ∑ i, (c i).map MvPolynomial.C * matrixPolynomial I a i = 0 := by
  have hcard : (monomialBox r (slopeComplexity I a * relationExternalCount I a +
      slopeComplexity I a * relationInternalCount I a)).card < Fintype.card (ShiftLabels I a) := by
    apply lt_of_le_of_lt (monomialBox_card_le _ _)
    simpa [ShiftLabels, relationExternalCount, relationInternalCount,
      externalCount, internalCount] using
      rectangular_count r (slopeComplexity I a) (slopeComplexity I a) 0
  have h := JonesRec.Ore.BasePolynomialMatrix.exists_bounded_relation
    (algebraMap ℚ[X][X] (FractionRing ℚ[X][X])) (IsFractionRing.injective _ _)
    (matrixPolynomial I a)
    (monomialBox r (slopeComplexity I a * relationExternalCount I a +
      slopeComplexity I a * relationInternalCount I a))
    (matrixPolynomial_support I a) hcard
    (2*(baseRadius I a (relationBox I a)).toNat)
    (fun i => Polynomial.natDegree_map_le.trans (basePolynomial_degree I a _ _))
  simpa [baseRelationBound, ShiftLabels] using h

end
end JonesRec.Holonomic.ReciprocalProduct
