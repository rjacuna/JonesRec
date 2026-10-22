import JonesRec.SkeinUV.PeriodicRibbon
import JonesRec.SkeinUV.SlideNeighborhoodExamples

/-! One literal production input witnesses nonvacuity of the finite checker.
The all-input proof is `PeriodicRibbon.checked_boundary_transport`. -/
namespace JonesRec.SkeinUV.PeriodicRibbonExamples
open SlideAdmission SlideNeighborhood SlideNeighborhoodExamples PeriodicRibbon
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem trefoil_periodic :
    check trefoilInput.loop (-55001/10000) (15001/10000) 3=true := by
  decide +kernel

theorem trefoil_transport (L : Literature) (J : JordanNesting) :
    ∃ D : Set SlidePolygon.RP, Regular trefoilInput.arc.trace D ∧
      trefoilInput.arc.trace⊆D ∧ frontier D=trefoilInput.loop.trace ∧
      ∃ f : D ≃ₜ (boundaryMap '' D),
        (∀ x : D, (f x).val=boundaryMap x.val) ∧
        (fun x : D => (f x).val) '' {x : D | x.val∈trefoilInput.arc.trace} =
          boundaryMap '' trefoilInput.arc.trace :=
  checked_boundary_transport L J trefoilInput trefoil_checked
    (-55001/10000) (15001/10000) 3 trefoil_periodic

end JonesRec.SkeinUV.PeriodicRibbonExamples
#print axioms JonesRec.SkeinUV.PeriodicRibbonExamples.trefoil_periodic
#print axioms JonesRec.SkeinUV.PeriodicRibbonExamples.trefoil_transport
