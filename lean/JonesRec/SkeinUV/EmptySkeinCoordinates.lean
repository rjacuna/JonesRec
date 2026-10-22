import JonesRec.SkeinUV.AttachedUVCorrectness
import JonesRec.SkeinUV.PeripheralAnnihilation

/-! The empty vector is fixed by the canonical monomial coordinate map.
No independent assertion about the meaning of e_0 is required. Identifying
`meaning 1` with the geometric empty link is part of the geometric basis
interpretation, not a new matrix-correctness assumption. -/
namespace JonesRec.SkeinUV.AttachedUV
open Polynomial ProductionAssembly SkeinReconstruction LiteratureInputs
noncomputable section
variable {K : Type*} [Field K]

/-- In the existing monomial basis map, e_0 maps to the constant polynomial. -/
theorem basisMap_empty {S T : Presentation K} {A : Kˣ} {x : K}
    {tl : S.Diagram → RatFunc K} (B : FramedBracket S A x tl)
    (i : Inclusion S T) (n : ℕ) (positive : 0<n) :
    basisMap B i n (PeripheralAnnihilation.empty n positive)=B.meaning i 1 := by
  classical
  simp [basisMap,PeripheralAnnihilation.empty,Pi.single_apply]

end
end JonesRec.SkeinUV.AttachedUV
#print axioms JonesRec.SkeinUV.AttachedUV.basisMap_empty
