import JonesRec.Skein.K811Color2FirstAxisMovingPoleRegularized811
import JonesRec.Skein.K811Color2FirstAxisNormalizedEndpoint811

namespace JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811
open K811Color2FirstAxisMovingPoleProducts811
open K811Color2FirstAxisFactorDomain811
open Holonomic.Boundary13State811 (tailBits)
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

/-- Actual unweighted first-pair matrix at the old endpoint. -/
def endpointIncident (v N W : K) (j c : Fin 4) : K :=
  Holonomic.ChannelLocalRational811.leafKExpanded true v N N (tailBits j).1 (tailBits c).1 *
    Holonomic.ChannelLocalRational811.nodeKExpanded false v N N W (tailBits j).2 (tailBits c).2

theorem coefficientDenominator0_factor (v N X Y : K) :
    coefficientDenominator0 v N Y = (-1 : K) * (factorValue v N X Y 2)^1 := by
  simp [coefficientDenominator0,factorValue] <;> ring

theorem coefficientDenominator1_factor (v N X Y : K) :
    coefficientDenominator1 v N Y = (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1 := by
  simp [coefficientDenominator1,factorValue] <;> ring

theorem coefficientDenominator2_factor (v N X Y : K) :
    coefficientDenominator2 v N Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 := by
  simp [coefficientDenominator2,factorValue] <;> ring

theorem coefficientDenominator4_factor (v N X Y : K) :
    coefficientDenominator4 v N Y = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1 := by
  simp [coefficientDenominator4,factorValue] <;> ring

theorem coefficientDenominator5_factor (v N X Y : K) :
    coefficientDenominator5 v N Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 := by
  simp [coefficientDenominator5,factorValue] <;> ring

theorem coefficientDenominator6_factor (v N X Y : K) :
    coefficientDenominator6 v N Y = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 2)^1 := by
  simp [coefficientDenominator6,factorValue] <;> ring

theorem coefficientDenominator7_factor (v N X Y : K) :
    coefficientDenominator7 v N Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 := by
  simp [coefficientDenominator7,factorValue] <;> ring

theorem coefficientDenominator8_factor (v N X Y : K) :
    coefficientDenominator8 v N Y = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 := by
  simp [coefficientDenominator8,factorValue] <;> ring

theorem coefficientDenominator10_factor (v N X Y : K) :
    coefficientDenominator10 v N Y = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 := by
  simp [coefficientDenominator10,factorValue] <;> ring

theorem coefficientDenominator11_factor (v N X Y : K) :
    coefficientDenominator11 v N Y = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 := by
  simp [coefficientDenominator11,factorValue] <;> ring

theorem coefficientDenominator12_factor (v N X Y : K) :
    coefficientDenominator12 v N Y = (1 : K) * (factorValue v N X Y 5)^3 * (factorValue v N X Y 6)^3 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 7)^1 := by
  simp [coefficientDenominator12,factorValue] <;> ring

theorem shiftedDenominator0_factor (v N X Y : K) :
    shiftedDenominator0 v N X Y = (-1 : K) * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1 := by
  simp [shiftedDenominator0,factorValue] <;> ring

theorem shiftedDenominator1_factor (v N X Y : K) :
    shiftedDenominator1 v N X Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1 := by
  simp [shiftedDenominator1,factorValue] <;> ring

theorem shiftedDenominator2_factor (v N X Y : K) :
    shiftedDenominator2 v N X Y = (-1 : K) * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 2)^1 * (factorValue v N X Y 1)^1 := by
  simp [shiftedDenominator2,factorValue] <;> ring

end
end JonesRec.Skein.K811Color2MovingPoleEndpointCoefficients811
