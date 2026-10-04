import JonesRec.Ore.Native.Phi0Div
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.IntegralA0.Modulus
open JonesRec.Ore.Native JonesRec.Ore.Sys
def M : List ℚ := [(1 : ℚ), (6 : ℚ), (15 : ℚ), (20 : ℚ), (15 : ℚ), (6 : ℚ), (1 : ℚ)]
theorem monic : MonicL M 6 := by decide +kernel
end JonesRec.Ore.Check.K811.IntegralA0.Modulus
#print axioms JonesRec.Ore.Check.K811.IntegralA0.Modulus.monic
