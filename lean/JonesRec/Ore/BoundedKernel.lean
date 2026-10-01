import JonesRec.Ore.MinorSupport
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Bounded polynomial relations with a designated nonzero output coefficient.

Given a polynomial matrix of auxiliary columns, a designated output column in
their span over an injective extension ring, and a nonsingular selected square
row block, Cramer's minors produce a polynomial relation. No bound on the
extension-ring spanning coefficients is assumed. In applications the extension
is the fraction field and the spanning condition is a rank condition.
-/
namespace JonesRec.Ore
open Polynomial Matrix

section
variable {R K α ι : Type*} [CommRing R] [CommRing K]
    [Fintype ι] [DecidableEq ι]

/-- Unbounded solutions are converted to determinant-scaled Cramer solutions. -/
theorem cramer_of_mulVec (A : Matrix ι ι K) (x b : ι → K)
    (h : A *ᵥ x = b) : A.cramer b = A.det • x := by
  rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Cramer's minors commute with a coefficient-ring homomorphism. -/
theorem map_cramer (f : R[X] →+* K) (A : Matrix ι ι R[X]) (b : ι → R[X])
    (j : ι) : f (A.cramer b j) = (A.map f).cramer (fun i => f (b i)) j := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, RingHom.map_det]
  congr 1
  ext i k
  simp only [Matrix.updateCol_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> rfl

/-- A relation between a designated column and auxiliary columns, whose
polynomial coefficients have a uniform degree bound. The coefficient `p` of
the designated column is nonzero, not merely the whole relation vector. -/
theorem exists_bounded_designated_relation
    (f : R[X] →+* K) (hf : Function.Injective f)
    (A : Matrix α ι R[X]) (b : α → R[X]) (rows : ι → α)
    (hminor : (A.submatrix rows id).det ≠ 0)
    (hspan : ∃ x : ι → K, ∀ i, ∑ j, f (A i j) * x j = f (b i))
    (w : ℕ) (hA : ∀ i j, (A i j).natDegree ≤ w)
    (hb : ∀ i, (b i).natDegree ≤ w) :
    ∃ p : R[X], ∃ c : ι → R[X], p ≠ 0 ∧
      p.natDegree ≤ Fintype.card ι * w ∧
      (∀ j, (c j).natDegree ≤ Fintype.card ι * w) ∧
      (∀ i, p * b i + ∑ j, A i j * c j = 0) := by
  classical
  let P := A.submatrix rows id
  let z := P.cramer (fun i => b (rows i))
  obtain ⟨x, hx⟩ := hspan
  have hPx : P.map f *ᵥ x = fun i => f (b (rows i)) := by
    ext i
    exact hx (rows i)
  have hz : ∀ j, f (z j) = f P.det * x j := by
    intro j
    change f (P.cramer (fun i => b (rows i)) j) = _
    rw [map_cramer]
    have h := congrFun (cramer_of_mulVec (P.map f) x _ hPx) j
    have hd : f P.det = (P.map f).det := f.map_det P
    simpa only [Pi.smul_apply, smul_eq_mul, ← hd] using h
  refine ⟨P.det, fun j => -z j, hminor,
    determinant_natDegree_le P w (fun i j => hA (rows i) j), ?_, ?_⟩
  · intro j
    rw [Polynomial.natDegree_neg]
    change (P.updateCol j (fun i => b (rows i))).det.natDegree ≤ _
    apply determinant_natDegree_le
    intro i k
    simp only [Matrix.updateCol_apply]
    split_ifs
    · exact hb (rows i)
    · exact hA (rows i) k
  · intro i
    apply hf
    simp only [map_add, map_mul, map_sum, map_neg, map_zero, hz]
    rw [show (∑ j, f (A i j) * -(f P.det * x j)) =
        -(f P.det * ∑ j, f (A i j) * x j) by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring]
    rw [hx i]
    exact add_neg_cancel _

end

/-- The spanning hypothesis can be supplied solely as a no-rank-increase
test for adjoining the designated output column. Together with a nonsingular
pivot minor this produces bounded coefficients without a spanning witness. -/
theorem exists_bounded_designated_relation_of_rank
    {R K α ι : Type*} [CommRing R] [Field K]
    [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : R[X] →+* K) (hf : Function.Injective f)
    (A : Matrix α ι R[X]) (b : α → R[X]) (rows : ι → α)
    (hminor : (A.submatrix rows id).det ≠ 0)
    (hrank : Module.finrank K (Submodule.span K
        (Set.range (fun j i => f (A i j)))) =
      Module.finrank K (Submodule.span K
        (insert (fun i => f (b i)) (Set.range (fun j i => f (A i j))))))
    (w : ℕ) (hA : ∀ i j, (A i j).natDegree ≤ w)
    (hb : ∀ i, (b i).natDegree ≤ w) :
    ∃ p : R[X], ∃ c : ι → R[X], p ≠ 0 ∧
      p.natDegree ≤ Fintype.card ι * w ∧
      (∀ j, (c j).natDegree ≤ Fintype.card ι * w) ∧
      (∀ i, p * b i + ∑ j, A i j * c j = 0) := by
  classical
  apply exists_bounded_designated_relation f hf A b rows hminor ?_ w hA hb
  have heq := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_mono (Set.subset_insert _ _)) hrank
  have hm : (fun i => f (b i)) ∈
      Submodule.span K (Set.range (fun j i => f (A i j))) := by
    rw [heq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  refine ⟨x, fun i => ?_⟩
  have hi := congrFun hx i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi

end JonesRec.Ore
