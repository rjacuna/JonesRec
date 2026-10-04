import JonesRec.Ore.Sys.WitnessWeightedFinite

/-! Row polynomial identities bind a packed final sum to its actual matrix. -/
namespace JonesRec.Ore.Sys
open Polynomial
variable {K : Type*} [CommRing K]

/-- No intermediate accumulator rows occur. Each polynomial identity can come
from the carry-free packed sum checker; every input row remains source-bound. -/
theorem weighted_matrix_eq_of_row_polynomials (m t : ℕ) (weights : Fin t → K)
    (frames : Fin t → List (List K)) (output : List (List K))
    (hrows : ∀ i : Fin m,
      (∑ j : Fin t, C (weights j) * polyL ((frames j).getD i.val [])) =
        polyL (output.getD i.val [])) :
    (∑ j : Fin t, weights j • toMat m (frames j)) = toMat m output := by
  ext i k
  have hc := congrArg (fun P : K[X] => P.coeff k.val) (hrows i)
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, coeff_polyL,
    Matrix.sum_apply, toMat, lget] using hc

end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.weighted_matrix_eq_of_row_polynomials
