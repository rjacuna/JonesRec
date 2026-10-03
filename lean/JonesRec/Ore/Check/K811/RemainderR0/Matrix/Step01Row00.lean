import JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source01
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row00
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row00
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01Row00
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem row_step : c0Row JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source01.cs JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row00.row = JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row00.row := by decide +kernel
end JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01Row00
#print axioms JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01Row00.row_step
