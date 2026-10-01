import JonesRec.Holonomic.GeneratingSpecialization
import Mathlib.Algebra.Polynomial.Laurent

/-! From pointwise shifted relations on the integer lattice to generating
polynomial identities. Laurent sources encode finite support exactly; signed
internal shifts become distinct ordinary monomials after a common translation.
-/
namespace JonesRec.Holonomic
open Polynomial
open scoped LaurentPolynomial
noncomputable section

/-- Group internal shifts while retaining the external-shift index. -/
def shiftCoefficient {R κ : Type*} [CommRing R] [Fintype κ]
    (shift : κ → ℤ) (L : ℤ) (c : κ → R) : R[X] :=
  ∑ l, monomial (L - shift l).toNat (c l)

/-- Grouping shifts introduces no new coefficient support: each coefficient
is an integer sum of members of the original additive band. -/
theorem shiftCoefficient_coeff_mem {R κ : Type*} [CommRing R] [Fintype κ]
    (B : AddSubgroup R) (shift : κ → ℤ) (L : ℤ) (c : κ → R)
    (hc : ∀ l, c l ∈ B) (k : ℕ) : (shiftCoefficient shift L c).coeff k ∈ B := by
  classical
  rw [shiftCoefficient, Polynomial.finsetSum_coeff]
  apply B.sum_mem
  intro l _
  rw [Polynomial.coeff_monomial]
  split_ifs
  · exact hc l
  · exact B.zero_mem

theorem shiftCoefficient_ne_zero {R κ : Type*} [CommRing R] [Fintype κ]
    (shift : κ → ℤ) (hinj : Function.Injective shift) (L : ℤ)
    (hL : ∀ l, shift l ≤ L) (c : κ → R) (l : κ) (hc : c l ≠ 0) :
    shiftCoefficient shift L c ≠ 0 := by
  classical
  have hexp : Function.Injective (fun l => (L - shift l).toNat) := by
    intro a b h
    apply hinj
    have he := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [Int.toNat_of_nonneg (by have := hL a; omega),
      Int.toNat_of_nonneg (by have := hL b; omega)] at he
    omega
  have hcoeff : (shiftCoefficient shift L c).coeff (L - shift l).toNat = c l := by
    unfold shiftCoefficient
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
    · simp
    · intro k _ hkl
      rw [Polynomial.coeff_monomial, if_neg (fun h => hkl (hexp h))]
    · simp
  intro hz
  exact hc (by simpa [hz] using hcoeff.symm)

/-- A pointwise relation on all integer indices implies a Laurent generating
identity. This step includes boundary indices; none are discarded. -/
theorem laurent_relation_of_shifted_relation
    {R K ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] [Fintype κ]
    (φ : R →+* K) (shift : κ → ℤ) (L : ℤ) (hL : ∀ l, shift l ≤ L)
    (c : ι → κ → R) (source : ι → K[T;T⁻¹])
    (hlocal : ∀ k : ℤ, ∑ i, ∑ l, φ (c i l) * (source i).coeff (k + shift l) = 0) :
    ∑ i, Polynomial.toLaurent ((shiftCoefficient shift L (c i)).map φ) * source i = 0 := by
  apply LaurentPolynomial.ext
  intro k
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have h := hlocal (k - L)
  convert h using 1
  simp only [shiftCoefficient, Polynomial.map_sum, Polynomial.map_monomial,
    map_sum, Polynomial.toLaurent_C_mul_T, Finset.sum_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single_mul_apply]
  congr 2
  rw [Int.toNat_of_nonneg (by have := hL l; omega)]
  omega

/-- A finite family of Laurent sources has one common translation to
ordinary polynomials. The translation may depend on the external sequence
index, but is shared by every shifted source in that relation. -/
theorem exists_common_polynomial_sources
    {K ι : Type*} [CommRing K] [Fintype ι] (source : ι → K[T;T⁻¹]) :
    ∃ M : ℕ, ∃ F : ι → K[X], ∀ i,
      Polynomial.toLaurent (F i) = source i * LaurentPolynomial.T M := by
  classical
  choose m P hm using fun i => LaurentPolynomial.exists_T_pow (source i)
  let M := ∑ i, m i
  have hi : ∀ i, m i ≤ M := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
  refine ⟨M, fun i => P i * X ^ (M - m i), ?_⟩
  intro i
  rw [map_mul, Polynomial.toLaurent_X_pow, hm i, LaurentPolynomial.mul_T_assoc]
  congr 2
  rw [← Nat.cast_add, Nat.add_sub_of_le (hi i)]

/-- Common translation preserves the value at the generating variable one. -/
theorem polynomial_source_eval_one
    {K : Type*} [CommRing K] (source : K[T;T⁻¹]) (F : K[X]) (M : ℕ)
    (h : Polynomial.toLaurent F = source * LaurentPolynomial.T M) :
    F.eval 1 = LaurentPolynomial.eval₂ (RingHom.id K) 1 source := by
  have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) 1) h
  simpa using he

/-- The pointwise shifted relation produces an ordinary generating identity.
Negative source and shift indices are handled by proved common translations. -/
theorem exists_polynomial_relation_of_shifted_relation
    {R K ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] [Fintype κ]
    (φ : R →+* K) (shift : κ → ℤ) (L : ℤ) (hL : ∀ l, shift l ≤ L)
    (c : ι → κ → R) (source : ι → K[T;T⁻¹])
    (hlocal : ∀ k : ℤ, ∑ i, ∑ l, φ (c i l) * (source i).coeff (k + shift l) = 0) :
    ∃ F : ι → K[X],
      (∀ i, (F i).eval 1 = LaurentPolynomial.eval₂ (RingHom.id K) 1 (source i)) ∧
      ∑ i, (shiftCoefficient shift L (c i)).map φ * F i = 0 := by
  classical
  obtain ⟨M, F, hF⟩ := exists_common_polynomial_sources source
  refine ⟨F, fun i => polynomial_source_eval_one _ _ _ (hF i), ?_⟩
  apply Polynomial.toLaurent_injective
  rw [map_zero, map_sum]
  simp only [map_mul, hF, ← mul_assoc, ← Finset.sum_mul]
  rw [laurent_relation_of_shifted_relation φ shift L hL c source hlocal, zero_mul]

/-- Evaluation at one is exactly the finite sum of source coefficients. -/
theorem laurent_eval_one_eq_sum {K : Type*} [CommRing K] (source : K[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (RingHom.id K) 1 source =
      source.coeff.sum (fun _ a => a) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single source]
  simp [Finsupp.sum, LaurentPolynomial.single_eq_C_mul_T]

theorem laurent_sum_eq_finsum {K : Type*} [CommRing K] (source : K[T;T⁻¹]) :
    source.coeff.sum (fun _ a => a) = ∑ᶠ k, source.coeff k := by
  symm
  apply finsum_eq_finsetSum_of_support_subset
  intro k hk
  exact Finsupp.mem_support_iff.mpr hk

/-- Uniform form: coefficients are grouped before any specialization, so
the same nonzero coefficient family works at all sequence indices. -/
theorem exists_uniform_polynomial_relation_of_shifted_relation
    {R K α ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] [Fintype κ]
    (φ : α → R →+* K) (shift : κ → ℤ) (hinj : Function.Injective shift)
    (L : ℤ) (hL : ∀ l, shift l ≤ L) (c : ι → κ → R)
    (source : α → ι → K[T;T⁻¹]) (hc : ∃ i l, c i l ≠ 0)
    (hlocal : ∀ n k, ∑ i, ∑ l, φ n (c i l) * (source n i).coeff (k + shift l) = 0) :
    ∃ F : α → ι → K[X],
      (∃ i, shiftCoefficient shift L (c i) ≠ 0) ∧
      (∀ n i, (F n i).eval 1 = (source n i).coeff.sum (fun _ a => a)) ∧
      ∀ n, ∑ i, (shiftCoefficient shift L (c i)).map (φ n) * F n i = 0 := by
  classical
  choose F hF hrel using fun n => exists_polynomial_relation_of_shifted_relation
    (φ n) shift L hL c (source n) (hlocal n)
  refine ⟨F, ?_, ?_, hrel⟩
  · obtain ⟨i, l, hc⟩ := hc
    exact ⟨i, shiftCoefficient_ne_zero shift hinj L hL (c i) l hc⟩
  · intro n i
    rw [hF n i, laurent_eval_one_eq_sum]

/-- Embed any finitely supported integer-indexed source, without assuming a
generating identity or restricting its support to nonnegative indices. -/
def finiteLaurentSource {K : Type*} [CommRing K] (T : ℤ → K)
    (hT : Function.HasFiniteSupport T) : K[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite T hT)

@[simp] theorem finiteLaurentSource_coeff {K : Type*} [CommRing K]
    (T : ℤ → K) (hT : Function.HasFiniteSupport T) (k : ℤ) :
    (finiteLaurentSource T hT).coeff k = T k := rfl

/-- Direct sequence interface: finite support and a pointwise shifted-source
relation produce a nonzero ordinary generating relation, with the correct
finite sum at one. No generating identity is assumed. -/
theorem exists_generating_relation_of_finite_source
    {R K α ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] [Fintype κ]
    (φ : α → R →+* K) (shift : κ → ℤ) (hinj : Function.Injective shift)
    (L : ℤ) (hL : ∀ l, shift l ≤ L) (c : ι → κ → R)
    (T : α → ι → ℤ → K) (hT : ∀ n i, Function.HasFiniteSupport (T n i))
    (hc : ∃ i l, c i l ≠ 0)
    (hlocal : ∀ n k, ∑ i, ∑ l, φ n (c i l) * T n i (k + shift l) = 0) :
    ∃ F : α → ι → K[X],
      (∃ i, shiftCoefficient shift L (c i) ≠ 0) ∧
      (∀ n i, (F n i).eval 1 = ∑ᶠ k, T n i k) ∧
      ∀ n, ∑ i, (shiftCoefficient shift L (c i)).map (φ n) * F n i = 0 := by
  obtain ⟨F, hp, hF, hrel⟩ := exists_uniform_polynomial_relation_of_shifted_relation
    φ shift hinj L hL c (fun n i => finiteLaurentSource (T n i) (hT n i)) hc hlocal
  refine ⟨F, hp, ?_, hrel⟩
  intro n i
  rw [hF n i, laurent_sum_eq_finsum]
  rfl

end
end JonesRec.Holonomic
