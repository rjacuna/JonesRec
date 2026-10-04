import JonesRec.Ore.Sys.WitnessComp

/-! A witness accumulator from checked shared frames and scalar checkpoints.
No intermediate accumulator matrices are inputs. This does not assert source
coverage, invertibility, or sequence annihilation. -/
namespace JonesRec.Ore.Sys

variable {K : Type*} [CommRing K] [DecidableEq K]

def weightedMatrixSum (m : ℕ) (weights : ℕ → K)
    (frames : ℕ → List (List K)) : ℕ → ℕ → Matrix (Fin m) (Fin m) K
  | 0, _ => 0
  | fuel + 1, j => weights j • toMat m (frames j) +
      weightedMatrixSum m weights frames fuel (j + 1)

theorem witLoop_matrix_of_checked_frames
    (k' n : ℕ) (L : List (List ℕ)) (rv : ℕ → K → K)
    (numv denv Dv iv : K → K) (g D0i : K) (eL : List K)
    (total : ℕ) (xs ss : ℕ → K) (frames : ℕ → List (List K))
    (weights : ℕ → K)
    (hx : ∀ j < total, xs j * g = xs (j + 1))
    (hs : ∀ j < total, ss j * (denv (xs j) * iv (numv (xs j))) = ss (j + 1))
    (hv : ∀ j < total,
      mulL L.length (compL k' n L fun l => (lvec n rv iv (xs j)).getD l 0)
        (frames j) = frames (j + 1))
    (hw : ∀ j < total, eL.getD j 0 * ss j * (Dv (xs j) * D0i) = weights j)
    (hshape : ∀ j ≤ total, Shape L.length (frames j))
    (fuel j : ℕ) (acc : List (List K))
    (hbound : j + fuel ≤ total) (hacc : Shape L.length acc) :
    toMat L.length (witLoop k' n L rv numv denv Dv iv g D0i eL
      fuel j (xs j) (ss j) (frames j) acc) =
      toMat L.length acc + weightedMatrixSum L.length weights frames fuel j := by
  induction fuel generalizing j acc with
  | zero => simp only [witLoop, weightedMatrixSum, add_zero]
  | succ fuel ih =>
      have hj : j < total := by omega
      have hV := hshape j (by omega)
      rw [witLoop, hx j hj, hs j hj, hv j hj, hw j hj]
      rw [ih (j + 1) (addL acc (smulL (weights j) (frames j)))
        (by omega) (shape_addL hacc (shape_smulL _ hV))]
      rw [toMat_addL hacc (shape_smulL _ hV), toMat_smulL _ hV,
        weightedMatrixSum, add_assoc]

end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.witLoop_matrix_of_checked_frames
