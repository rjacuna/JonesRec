import JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source00
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row02
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row02
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row02
open JonesRec.Ore.Native JonesRec.Ore.Sys
theorem row_step : c0Row JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source00.cs JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row02.row = JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row02.row := by decide +kernel
end JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row02
#print axioms JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row02.row_step
