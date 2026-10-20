import JonesRec.SkeinUV.PeripheralColumns

/-! The final scalar framing correction in run.execute is applied after column
reduction. Linearity of the Lê coordinate map is enough to justify this placement;
no algebra structure on the handle-slide quotient is assumed. -/
namespace JonesRec.SkeinUV.NormalizedSlides
open Polynomial
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable (R : NormalizedSlides K)

theorem framed_column_semantics
    (meaning : K[X] →ₗ[K] M)
    (basisCoordinates : (Fin R.rank → K) ≃ₗ[K] M)
    (hbasis : ∀ v, basisCoordinates v = meaning (R.reconstruct v))
    (hrows : ∀ d, R.rank ≤ d → d ≤ R.bound → meaning (R.row d) = 0)
    (input : Fin R.rank → K[X]) (framing : K)
    (hdegree : ∀ j, (input j).natDegree ≤ R.bound) (j : Fin R.rank) :
    basisCoordinates (fun i => framing * R.assemble input i j) =
      framing • meaning (input j) := by
  change basisCoordinates (framing • (fun i => R.assemble input i j)) = _
  rw [map_smul, hbasis, R.column_semantics meaning hrows input j (hdegree j)]

/-- A framing-corrected computed column has the intended insertion coordinates
once the evaluated diagram's corrected meaning has been established. -/
theorem framed_insertion_coordinates
    (meaning : K[X] →ₗ[K] M)
    (basisCoordinates : (Fin R.rank → K) ≃ₗ[K] M)
    (hbasis : ∀ v, basisCoordinates v = meaning (R.reconstruct v))
    (hrows : ∀ d, R.rank ≤ d → d ≤ R.bound → meaning (R.row d) = 0)
    (input : Fin R.rank → K[X]) (framing : K) (insertion : M →ₗ[K] M)
    (hinput : ∀ j, framing • meaning (input j) =
      insertion (basisCoordinates (Pi.single j 1)))
    (hdegree : ∀ j, (input j).natDegree ≤ R.bound) (j : Fin R.rank) :
    (fun i => framing * R.assemble input i j) =
      basisCoordinates.symm (insertion (basisCoordinates (Pi.single j 1))) := by
  apply basisCoordinates.injective
  rw [basisCoordinates.apply_symm_apply,
    R.framed_column_semantics meaning basisCoordinates hbasis hrows input framing hdegree j,
    hinput]

end
end JonesRec.SkeinUV.NormalizedSlides
#print axioms JonesRec.SkeinUV.NormalizedSlides.framed_column_semantics
#print axioms JonesRec.SkeinUV.NormalizedSlides.framed_insertion_coordinates
