import JonesRec.Ore.Sys.WitnessWeightedSum

/-! The finite-sum interface joins shared witness frames to packed sum checks. -/
namespace JonesRec.Ore.Sys
variable {K : Type*} [CommRing K]

theorem weightedMatrixSum_eq_range (m : ℕ) (weights : ℕ → K)
    (frames : ℕ → List (List K)) (fuel j : ℕ) :
    weightedMatrixSum m weights frames fuel j =
      ∑ s ∈ Finset.range fuel, weights (j+s) • toMat m (frames (j+s)) := by
  induction fuel generalizing j with
  | zero => simp [weightedMatrixSum]
  | succ fuel ih =>
      simp only [weightedMatrixSum, Finset.sum_range_succ', Nat.add_zero]
      rw [ih]
      have he : (∑ s ∈ Finset.range fuel,
          weights (j+1+s) • toMat m (frames (j+1+s))) =
        ∑ s ∈ Finset.range fuel, weights (j+(s+1)) • toMat m (frames (j+(s+1))) := by
        apply Finset.sum_congr rfl
        intro s _
        have hs : j+1+s = j+(s+1) := by omega
        rw [hs]
      rw [he, add_comm]

theorem weightedMatrixSum_eq_fin (m : ℕ) (weights : ℕ → K)
    (frames : ℕ → List (List K)) (total : ℕ) :
    weightedMatrixSum m weights frames total 0 =
      ∑ j : Fin total, weights j.val • toMat m (frames j.val) := by
  rw [weightedMatrixSum_eq_range]
  simpa only [Nat.zero_add] using
    (Fin.sum_univ_eq_sum_range (fun s => weights s • toMat m (frames s)) total).symm

end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.weightedMatrixSum_eq_range
#print axioms JonesRec.Ore.Sys.weightedMatrixSum_eq_fin
