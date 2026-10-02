import JonesRec.Holonomic.ChannelTensorState

/-! The function-indexed tensor construction preserves the order of matrix
multiplication. The coefficient semiring is commutative, the matrices need not be. -/
namespace JonesRec.Holonomic.ChannelTensorProduct
open ChannelTensorState
open scoped BigOperators
open scoped Matrix
noncomputable section
variable {K ι κ : Type*} [CommSemiring K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem tensor_one : tensorMatrix (fun _ : ι => (1 : Matrix κ κ K)) = 1 := by
  classical
  ext c d
  by_cases h : c = d
  · subst d
    simp [tensorMatrix]
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ d i := by
      by_contra hn
      apply h
      funext i
      exact not_not.mp (fun hi => hn ⟨i,hi⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply,hi])

theorem tensor_mul (M N : ι → Matrix κ κ K) :
    tensorMatrix (fun i => M i*N i) = tensorMatrix M*tensorMatrix N := by
  classical
  ext c d
  change (∏ i, ∑ j, M i (c i) j*N i j (d i)) =
    ∑ j : ι → κ, (∏ i, M i (c i) (j i))*(∏ i, N i (j i) (d i))
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset κ))
    (fun i j => M i (c i) j*N i j (d i))
  simpa only [Fintype.piFinset_univ,Finset.prod_mul_distrib] using h

/-- Lists retain their written multiplication order; no reversal is implicit. -/
theorem tensor_list_product (L : List (ι → Matrix κ κ K)) :
    tensorMatrix (fun i => (L.map (fun M => M i)).prod) = (L.map tensorMatrix).prod := by
  induction L with
  | nil => simpa using (tensor_one (K := K) (ι := ι) (κ := κ))
  | cons M L ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [tensor_mul,ih]
end
end JonesRec.Holonomic.ChannelTensorProduct
