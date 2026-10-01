import JonesRec.Holonomic.ReciprocalBaseSupport
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Internal-monomial support of the universal base-parameter Laurent lift. -/
namespace JonesRec.Holonomic.ReciprocalProduct
open scoped LaurentPolynomial
open MvPolynomial
noncomputable section
variable {α : Type*} {r : ℕ}

def swapBase : (BaseCoefficientRing r)[T;T⁻¹] ≃+*
    MvPolynomial (Fin r) ℤ[T;T⁻¹] := AddMonoidAlgebra.commRingEquiv

@[simp] theorem swapBase_C (p : BaseCoefficientRing r) :
    swapBase (LaurentPolynomial.C p) = MvPolynomial.map LaurentPolynomial.C p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e c =>
    change AddMonoidAlgebra.commRingEquiv
      (AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single e c)) = _
    rw [AddMonoidAlgebra.commRingEquiv_single_single]
    simp only [MvPolynomial.map_monomial]
    rfl

@[simp] theorem swapBase_T (z : ℤ) :
    swapBase (r := r) (LaurentPolynomial.T z) = C (LaurentPolynomial.T z) := by
  change AddMonoidAlgebra.commRingEquiv (AddMonoidAlgebra.single z 1) = _
  rw [AddMonoidAlgebra.commRingEquiv_single_zero]
  rfl

theorem swapBase_coeff (p : (BaseCoefficientRing r)[T;T⁻¹]) (e : Fin r →₀ ℕ) (z : ℤ) :
    (MvPolynomial.coeff e (swapBase p)).coeff z = MvPolynomial.coeff e (p.coeff z) := by
  simp [swapBase, AddMonoidAlgebra.commRingEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.mapDomainRingEquiv, AddMonoidAlgebra.mapDomain,
    AddMonoidAlgebra.curryAddEquiv, Finsupp.curryAddEquiv,
    MvPolynomial.coeff]
  change (Finsupp.mapDomain Prod.swap _ ) (Prod.swap (z,e)) = _
  rw [Finsupp.mapDomain_apply (show Function.Injective
    (Prod.swap : ℤ × (Fin r →₀ ℕ) → (Fin r →₀ ℕ) × ℤ) from
      fun a b h => by simpa using congrArg Prod.swap h)]
  rfl

lemma degreeOf_map_le {A B σ : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (p : MvPolynomial σ A) (j : σ) :
    (MvPolynomial.map f p).degreeOf j ≤ p.degreeOf j := by
  rw [degreeOf_eq_sup, Finset.sup_le_iff]
  intro e he
  exact le_degreeOf_of_mem_support j (support_map_subset _ _ he)

lemma swapBase_atom_degree (P M : BaseCoefficientRing r) (c t : ℤ) (j : Fin r) :
    (swapBase (LaurentEnvelope.atom P M c t)).degreeOf j ≤
      2*max (P.degreeOf j) (M.degreeOf j) := by
  simp only [LaurentEnvelope.atom, map_sub, map_mul, swapBase_C, swapBase_T, map_pow]
  apply (degreeOf_sub_le j _ _).trans
  apply max_le
  · rw [mul_comm]
    exact ((degreeOf_C_mul_le _ j _).trans (degreeOf_pow_le j _ 2)).trans
      (Nat.mul_le_mul_left 2 ((degreeOf_map_le _ P j).trans (le_max_left _ _)))
  · rw [mul_comm]
    exact ((degreeOf_C_mul_le _ j _).trans (degreeOf_pow_le j _ 2)).trans
      (Nat.mul_le_mul_left 2 ((degreeOf_map_le _ M j).trans (le_max_right _ _)))

lemma swapBase_clearing_degree (P M : BaseCoefficientRing r) (c : ℤ) (j : Fin r) :
    (swapBase (LaurentEnvelope.clearingAtom P M c)).degreeOf j ≤
      2*max (P.degreeOf j) (M.degreeOf j) := by
  simp only [LaurentEnvelope.clearingAtom, map_sub, map_mul, swapBase_C, swapBase_T]
  apply (degreeOf_sub_le j _ _).trans
  have hprod : ((MvPolynomial.map LaurentPolynomial.C P)*
      MvPolynomial.map LaurentPolynomial.C M).degreeOf j ≤
      2*max (P.degreeOf j) (M.degreeOf j) := by
    have hp := degreeOf_map_le LaurentPolynomial.C P j
    have hm := degreeOf_map_le LaurentPolynomial.C M j
    have hmul := degreeOf_mul_le j
      (MvPolynomial.map LaurentPolynomial.C P) (MvPolynomial.map LaurentPolynomial.C M)
    have := le_max_left (P.degreeOf j) (M.degreeOf j)
    have := le_max_right (P.degreeOf j) (M.degreeOf j)
    omega
  apply max_le <;> rw [mul_comm] <;> exact (degreeOf_C_mul_le _ j _).trans hprod

lemma swapBase_common_degree (P M : BaseCoefficientRing r)
    (c lower offset upper : ℤ) (hl : lower ≤ offset) (hu : offset ≤ upper) (j : Fin r) :
    (swapBase (LaurentEnvelope.common P M c lower offset upper)).degreeOf j ≤
      (upper-lower).toNat*(2*max (P.degreeOf j) (M.degreeOf j)) := by
  simp only [LaurentEnvelope.common, LaurentEnvelope.multiplier, map_mul, map_pow, map_prod]
  apply (degreeOf_mul_le j _ _).trans
  have hp := (degreeOf_pow_le j _ (offset-lower).toNat).trans
    (Nat.mul_le_mul_left _ (swapBase_clearing_degree P M c j))
  have hm := (degreeOf_prod_le j (Finset.range (upper-offset).toNat)
    (fun i => swapBase (LaurentEnvelope.atom P M c (offset+(i:ℤ)+1)))).trans
    (Finset.sum_le_sum (fun i hi => swapBase_atom_degree P M c _ j))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hm
  have hw : (offset-lower).toNat+(upper-offset).toNat = (upper-lower).toNat := by omega
  norm_cast at hm
  exact (Nat.add_le_add hp hm).trans_eq (by rw [← add_mul, hw])

lemma baseMonomial_degree (e : Fin r → ℕ) (j : Fin r) :
    (baseMonomial e).degreeOf j = e j := by
  simp [baseMonomial, degreeOf_monomial_eq _ _ (one_ne_zero : (1:ℤ) ≠ 0)]

/-- The Laurent lift retains the source compiler's coordinate-degree budget,
before any field specialization or coefficient cancellation. -/
theorem baseNumerator_coordinate_degree (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (j : Fin r) :
    (swapBase (baseNumerator I a bound s)).degreeOf j ≤
      ∑ t ∈ I, ((a t).shiftUpper bound-(a t).shiftLower bound).toNat *
        (2*((a t).coeff j).natAbs) := by
  rw [baseNumerator, map_prod]
  apply (degreeOf_prod_le j _ _).trans
  apply Finset.sum_le_sum
  intro t ht
  apply (swapBase_common_degree _ _ _ _ _ _
    ((a t).linear_box_bounds bound s hs).1 ((a t).linear_box_bounds bound s hs).2 j).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rw [baseMonomial_degree, baseMonomial_degree]
  have := Int.toNat_add_toNat_neg_eq_natAbs ((a t).coeff j)
  omega

/-- Every Q monomial in every base-parameter coefficient obeys the same
coordinate bound. Thus clearing the Laurent base shift loses no Q-support data. -/
theorem baseNumerator_coeff_support (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ))
    (z : ℤ) (e : Fin r →₀ ℕ) (he : e ∈ ((baseNumerator I a bound s).coeff z).support)
    (j : Fin r) :
    e j ≤ ∑ t ∈ I, ((a t).shiftUpper bound-(a t).shiftLower bound).toNat *
      (2*((a t).coeff j).natAbs) := by
  have he' : e ∈ (swapBase (baseNumerator I a bound s)).support := by
    rw [MvPolynomial.mem_support_iff]
    intro hz
    have hzero := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff z) hz
    rw [swapBase_coeff] at hzero
    exact (MvPolynomial.mem_support_iff.mp he) (by simpa using hzero)
  exact (le_degreeOf_of_mem_support j he').trans
    (baseNumerator_coordinate_degree I a bound s hs j)

/-- The same base monomial clearing is used for every trial column. -/
def basePolynomial (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r) : Polynomial (BaseCoefficientRing r) :=
  JonesRec.Recon.bandPoly (baseNumerator I a bound s) (-baseRadius I a bound)
    (2*(baseRadius I a bound).toNat+1)

theorem basePolynomial_coeff (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r) (k : ℕ) :
    (basePolynomial I a bound s).coeff k =
      if k < 2*(baseRadius I a bound).toNat+1 then
        (baseNumerator I a bound s).coeff (-baseRadius I a bound+k) else 0 := by
  simp [basePolynomial, JonesRec.Recon.bandPoly, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem basePolynomial_degree (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r) :
    (basePolynomial I a bound s).natDegree ≤ 2*(baseRadius I a bound).toNat := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [basePolynomial_coeff, if_neg (by omega)]

theorem basePolynomial_support (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ))
    (k : ℕ) (e : Fin r →₀ ℕ) (he : e ∈ ((basePolynomial I a bound s).coeff k).support)
    (j : Fin r) :
    e j ≤ ∑ t ∈ I, ((a t).shiftUpper bound-(a t).shiftLower bound).toNat *
      (2*((a t).coeff j).natAbs) := by
  rw [basePolynomial_coeff] at he
  split_ifs at he with hk
  · exact baseNumerator_coeff_support I a bound s hs _ e he j
  · simpa using he

theorem basePolynomial_clears (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    baseNumerator I a bound s = LaurentPolynomial.T (-baseRadius I a bound) *
      Polynomial.toLaurent (basePolynomial I a bound s) := by
  have hb : JonesRec.Recon.InBand (baseNumerator I a bound s)
      (-baseRadius I a bound) (2*(baseRadius I a bound).toNat+1) := by
    have hn := baseRadius_nonneg I a bound
    have hcast := Int.toNat_of_nonneg hn
    have h := (baseNumerator_support I a bound s hs).inBand
    convert h using 1
    omega
  exact JonesRec.Recon.eq_T_mul_toLaurent_bandPoly hb

end
end JonesRec.Holonomic.ReciprocalProduct
