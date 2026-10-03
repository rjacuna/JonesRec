import JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source01
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row04
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row04
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01Row04
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem row_step : c0Row JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source01.cs JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row04.row = JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row04.row := by decide +kernel
end JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01Row04
#print axioms JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01Row04.row_step
