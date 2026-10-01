import JonesRec.Ore.BoundedKernel
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Extracting pivot minors from finite-dimensional rank, without requiring
the caller to supply pivot rows or independent auxiliary columns. -/
namespace JonesRec.Ore
open Polynomial Matrix

theorem exists_row_minor_of_independent_columns
    {K α : Type*} [Field K] [Fintype α] {r : ℕ}
    (A : Matrix α (Fin r) K) (hA : LinearIndependent K A.col) :
    ∃ rows : Fin r → α, (A.submatrix rows id).det ≠ 0 := by
  classical
  have hr : A.rank = r := by
    rw [← Matrix.rank_transpose]
    simpa only [Fintype.card_fin] using hA.rank_matrix
  have hd : Module.finrank K (Submodule.span K (Set.range A.row)) = r := by
    rw [← Matrix.rank_eq_finrank_span_row]
    exact hr
  have hex := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  rw [hd] at hex
  obtain ⟨v, hv, _, hli⟩ := hex
  choose rows hrows using hv
  refine ⟨rows, ?_⟩
  have hp : LinearIndependent K (A.submatrix rows id).row := by
    have heq : (A.submatrix rows id).row = v := by
      funext i
      exact hrows i
    rw [heq]
    exact hli
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hp))

/-- Select a column basis and a nonzero square minor of exactly its size. -/
theorem exists_spanning_minor {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    (A : Matrix α β K) :
    ∃ r ≤ Fintype.card β, ∃ rows : Fin r → α, ∃ cols : Fin r → β,
      (A.submatrix rows cols).det ≠ 0 ∧
      Submodule.span K (Set.range (fun j i => A i (cols j))) =
        Submodule.span K (Set.range A.col) := by
  classical
  let r := Module.finrank K (Submodule.span K (Set.range A.col))
  obtain ⟨v, hv, hs, hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  choose cols hcols using hv
  have heq : (fun j i => A i (cols j)) = v := by
    funext j
    exact hcols j
  have hc : LinearIndependent K (A.submatrix id cols).col := by
    change LinearIndependent K (fun j i => A i (cols j))
    rw [heq]
    exact hli
  obtain ⟨rows, hrows⟩ := exists_row_minor_of_independent_columns
    (A.submatrix id cols) hc
  refine ⟨r, ?_, rows, cols, ?_, ?_⟩
  · change Module.finrank K (Submodule.span K (Set.range A.col)) ≤ _
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact Matrix.rank_le_card_width A
  · simpa only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id] using hrows
  · rw [heq]
    exact hs

/-- No pivot or independent-column subset is an input: they are obtained
from the finite matrix. The relation is returned sparsely on the selected
columns, with every coefficient bounded by `r * w`. -/
theorem exists_sparse_bounded_relation_of_mem_span
    {R K α β : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
    (f : R[X] →+* K) (hf : Function.Injective f)
    (A : Matrix α β R[X]) (b : α → R[X])
    (hspan : (fun i => f (b i)) ∈
      Submodule.span K (Set.range (fun j i => f (A i j))))
    (w : ℕ) (hA : ∀ i j, (A i j).natDegree ≤ w)
    (hb : ∀ i, (b i).natDegree ≤ w) :
    ∃ r ≤ Fintype.card β, ∃ cols : Fin r → β,
      ∃ p : R[X], ∃ c : Fin r → R[X], p ≠ 0 ∧
        p.natDegree ≤ r * w ∧ (∀ j, (c j).natDegree ≤ r * w) ∧
        (∀ i, p * b i + ∑ j, A i (cols j) * c j = 0) := by
  classical
  obtain ⟨r, hr, rows, cols, hm, hs⟩ := exists_spanning_minor (A.map f)
  have hp : ((A.submatrix id cols).submatrix rows id).det ≠ 0 := by
    intro hz
    apply hm
    have hd := f.map_det ((A.submatrix id cols).submatrix rows id)
    rw [hz, map_zero] at hd
    exact hd.symm
  have hsp : ∃ x : Fin r → K, ∀ i,
      ∑ j, f ((A.submatrix id cols) i j) * x j = f (b i) := by
    have hmem : (fun i => f (b i)) ∈
        Submodule.span K (Set.range (fun j i => f (A i (cols j)))) := by
      change (fun i => f (b i)) ∈
        Submodule.span K (Set.range (fun j i => (A.map f) i (cols j)))
      rw [hs]
      exact hspan
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    refine ⟨x, fun i => ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm,
      Matrix.submatrix_apply, id_eq] using congrFun hx i
  obtain ⟨p, c, hp, hpd, hcd, hrel⟩ := exists_bounded_designated_relation
    f hf (A.submatrix id cols) b rows hp hsp w (fun i j => hA i (cols j)) hb
  exact ⟨r, hr, cols, p, c, hp, by simpa using hpd,
    by simpa using hcd, hrel⟩

/-- Full-column form of the bounded relation. The minor selection and sparse
support are internal to the proof, so the caller needs only span membership. -/
theorem exists_bounded_relation_of_mem_span
    {R K α β : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
    (f : R[X] →+* K) (hf : Function.Injective f)
    (A : Matrix α β R[X]) (b : α → R[X])
    (hspan : (fun i => f (b i)) ∈
      Submodule.span K (Set.range (fun j i => f (A i j))))
    (w : ℕ) (hA : ∀ i j, (A i j).natDegree ≤ w)
    (hb : ∀ i, (b i).natDegree ≤ w) :
    ∃ p : R[X], ∃ c : β → R[X], p ≠ 0 ∧
      p.natDegree ≤ Fintype.card β * w ∧
      (∀ j, (c j).natDegree ≤ Fintype.card β * w) ∧
      (∀ i, p * b i + ∑ j, A i j * c j = 0) := by
  classical
  obtain ⟨r, hr, cols, p, c, hp, hpd, hcd, hrel⟩ :=
    exists_sparse_bounded_relation_of_mem_span f hf A b hspan w hA hb
  let c' : β → R[X] := fun k => ∑ j, if cols j = k then c j else 0
  refine ⟨p, c', hp, hpd.trans (Nat.mul_le_mul_right w hr), ?_, ?_⟩
  · intro k
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    split_ifs
    · exact (hcd j).trans (Nat.mul_le_mul_right w hr)
    · simp
  · intro i
    have heq : (∑ k, A i k * c' k) = ∑ j, A i (cols j) * c j := by
      simp only [c', Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_ite]
    rw [heq]
    exact hrel i

/-- A rank test alone supplies the bounded designated-output relation.
No independent-column set, pivot selection, or spanning coefficients occur
among the hypotheses. -/
theorem exists_bounded_relation_of_rank
    {R K α β : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
    (f : R[X] →+* K) (hf : Function.Injective f)
    (A : Matrix α β R[X]) (b : α → R[X])
    (hrank : Module.finrank K (Submodule.span K
        (Set.range (fun j i => f (A i j)))) =
      Module.finrank K (Submodule.span K
        (insert (fun i => f (b i)) (Set.range (fun j i => f (A i j))))))
    (w : ℕ) (hA : ∀ i j, (A i j).natDegree ≤ w)
    (hb : ∀ i, (b i).natDegree ≤ w) :
    ∃ p : R[X], ∃ c : β → R[X], p ≠ 0 ∧
      p.natDegree ≤ Fintype.card β * w ∧
      (∀ j, (c j).natDegree ≤ Fintype.card β * w) ∧
      (∀ i, p * b i + ∑ j, A i j * c j = 0) := by
  classical
  apply exists_bounded_relation_of_mem_span f hf A b ?_ w hA hb
  have heq := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_mono (Set.subset_insert _ _)) hrank
  rw [heq]
  exact Submodule.subset_span (Set.mem_insert _ _)

end JonesRec.Ore
