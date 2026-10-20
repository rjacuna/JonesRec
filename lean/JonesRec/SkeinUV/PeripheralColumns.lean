import JonesRec.SkeinUV.Columns

/-! The last algebraic bridge from independently evaluated insertion polynomials
and valid slide rows to U/V coordinates. The geometric input is a specified
basis equivalence and the meaning of each insertion diagram. Neither computed
matrix nor its correctness is assumed. The production orientation is (row i,
column j). Instantiating the geometric and diagram hypotheses remains separate.
-/
namespace JonesRec.SkeinUV.NormalizedSlides
open Polynomial
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable (R : NormalizedSlides K)

/-- Reducing an insertion polynomial and taking its coefficients computes the
coordinates of that insertion in the supplied Lê basis. -/
theorem insertion_column_coordinates
    (meaning : K[X] →ₗ[K] M)
    (basisCoordinates : (Fin R.rank → K) ≃ₗ[K] M)
    (hbasis : ∀ v, basisCoordinates v = meaning (R.reconstruct v))
    (hrows : ∀ d, R.rank ≤ d → d ≤ R.bound → meaning (R.row d) = 0)
    (input : Fin R.rank → K[X]) (insertion : M →ₗ[K] M)
    (hinput : ∀ j, meaning (input j) = insertion (basisCoordinates (Pi.single j 1)))
    (hdegree : ∀ j, (input j).natDegree ≤ R.bound) (j : Fin R.rank) :
    (fun i => R.assemble input i j) =
      basisCoordinates.symm (insertion (basisCoordinates (Pi.single j 1))) := by
  apply basisCoordinates.injective
  rw [basisCoordinates.apply_symm_apply, hbasis]
  exact (R.column_semantics meaning hrows input j (hdegree j)).trans (hinput j)

/-- The same proved reduction algorithm constructs both peripheral matrices;
the two lists of insertion diagrams must each have their own semantic proof. -/
theorem peripheral_UV_coordinates
    (meaning : K[X] →ₗ[K] M)
    (basisCoordinates : (Fin R.rank → K) ≃ₗ[K] M)
    (hbasis : ∀ v, basisCoordinates v = meaning (R.reconstruct v))
    (hrows : ∀ d, R.rank ≤ d → d ≤ R.bound → meaning (R.row d) = 0)
    (uInput vInput : Fin R.rank → K[X]) (uInsertion vInsertion : M →ₗ[K] M)
    (hu : ∀ j, meaning (uInput j) = uInsertion (basisCoordinates (Pi.single j 1)))
    (hv : ∀ j, meaning (vInput j) = vInsertion (basisCoordinates (Pi.single j 1)))
    (hdu : ∀ j, (uInput j).natDegree ≤ R.bound)
    (hdv : ∀ j, (vInput j).natDegree ≤ R.bound) :
    (∀ j, (fun i => R.assemble uInput i j) =
      basisCoordinates.symm (uInsertion (basisCoordinates (Pi.single j 1)))) ∧
    (∀ j, (fun i => R.assemble vInput i j) =
      basisCoordinates.symm (vInsertion (basisCoordinates (Pi.single j 1)))) := by
  constructor
  · exact R.insertion_column_coordinates meaning basisCoordinates hbasis hrows
      uInput uInsertion hu hdu
  · exact R.insertion_column_coordinates meaning basisCoordinates hbasis hrows
      vInput vInsertion hv hdv

end
end JonesRec.SkeinUV.NormalizedSlides
#print axioms JonesRec.SkeinUV.NormalizedSlides.insertion_column_coordinates
#print axioms JonesRec.SkeinUV.NormalizedSlides.peripheral_UV_coordinates
