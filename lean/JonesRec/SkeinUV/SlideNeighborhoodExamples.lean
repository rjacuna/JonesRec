import JonesRec.SkeinUV.SlideNeighborhood

/-! Literal runtime-generated admission input for (3,1). The universal
recognition theorem is in SlideNeighborhood; this witnesses a concrete
accepted production input using kernel reduction, not native_decide. -/
namespace JonesRec.SkeinUV.SlideNeighborhoodExamples
open SlideAdmission SlideNeighborhood
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def trefoilInput : Data := ⟨[
  ((1/1:ℚ),(1/1:ℚ)),
  ((5/1:ℚ),(3/2:ℚ)),
  ((11/2:ℚ),(1/1:ℚ)),
  ((5/1:ℚ),(1/2:ℚ)),
  ((23/5:ℚ),(0/1:ℚ)),
  ((19/5:ℚ),(-1/1:ℚ)),
  ((11/5:ℚ),(-3/1:ℚ)),
  ((7/5:ℚ),(-4/1:ℚ)),
  ((1/1:ℚ),(-9/2:ℚ)),
  ((1/2:ℚ),(-5/1:ℚ)),
  ((1/1:ℚ),(-11/2:ℚ)),
  ((5/1:ℚ),(-5/1:ℚ))],
 [
  ((79999/80000:ℚ),(10001/10000:ℚ)),
  ((800007/160000:ℚ),(15001/10000:ℚ)),
  ((55001/10000:ℚ),(1/1:ℚ)),
  ((50001/10000:ℚ),(49991/100000:ℚ)),
  ((46001/10000:ℚ),(-1/12500:ℚ)),
  ((38001/10000:ℚ),(-12501/12500:ℚ)),
  ((22001/10000:ℚ),(-37501/12500:ℚ)),
  ((14001/10000:ℚ),(-50001/12500:ℚ)),
  ((10001/10000:ℚ),(-450009/100000:ℚ)),
  ((5001/10000:ℚ),(-5/1:ℚ)),
  ((160007/160000:ℚ),(-54999/10000:ℚ)),
  ((399999/80000:ℚ),(-49999/10000:ℚ)),
  ((50001/10000:ℚ),(-5/1:ℚ)),
  ((400001/80000:ℚ),(-50001/10000:ℚ)),
  ((159993/160000:ℚ),(-55001/10000:ℚ)),
  ((4999/10000:ℚ),(-5/1:ℚ)),
  ((9999/10000:ℚ),(-449991/100000:ℚ)),
  ((13999/10000:ℚ),(-49999/12500:ℚ)),
  ((21999/10000:ℚ),(-37499/12500:ℚ)),
  ((37999/10000:ℚ),(-12499/12500:ℚ)),
  ((45999/10000:ℚ),(1/12500:ℚ)),
  ((49999/10000:ℚ),(50009/100000:ℚ)),
  ((54999/10000:ℚ),(1/1:ℚ)),
  ((799993/160000:ℚ),(14999/10000:ℚ)),
  ((80001/80000:ℚ),(9999/10000:ℚ)),
  ((9999/10000:ℚ),(1/1:ℚ))]⟩

def trefoilProtected : List SlidePolygon.QP := [
  ((1/1:ℚ),(-14/1:ℚ)),
  ((1/1:ℚ),(-8/1:ℚ)),
  ((1/1:ℚ),(-2/1:ℚ)),
  ((1/1:ℚ),(4/1:ℚ)),
  ((1/1:ℚ),(10/1:ℚ)),
  ((1/1:ℚ),(16/1:ℚ)),
  ((1/1:ℚ),(22/1:ℚ)),
  ((5/1:ℚ),(-14/1:ℚ)),
  ((5/1:ℚ),(-8/1:ℚ)),
  ((5/1:ℚ),(-2/1:ℚ)),
  ((5/1:ℚ),(4/1:ℚ)),
  ((5/1:ℚ),(10/1:ℚ)),
  ((5/1:ℚ),(16/1:ℚ)),
  ((5/1:ℚ),(22/1:ℚ))]

theorem trefoil_checked : Checked trefoilInput := by
  constructor
  decide +kernel

theorem trefoil_outside : outsideCheck trefoilInput trefoilProtected=true := by
  decide +kernel

theorem trefoil_regular (L : Literature) :
    ∃ D, PLDisk D ∧ frontier D=trefoilInput.loop.trace ∧
      trefoilInput.arc.trace⊆interior D ∧ Regular trefoilInput.arc.trace D :=
  checked_polygon_regular L trefoilInput trefoil_checked

end JonesRec.SkeinUV.SlideNeighborhoodExamples
#print axioms JonesRec.SkeinUV.SlideNeighborhoodExamples.trefoil_checked
#print axioms JonesRec.SkeinUV.SlideNeighborhoodExamples.trefoil_regular
