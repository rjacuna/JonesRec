import JonesRec.Ore.Check.K811.CoverageOrder2.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order2
theorem cover_n0 : (c.roots0.map fun e => e.mult * e.deg).sum = c.n := by decide +kernel
#print axioms cover_n0
end JonesRec.Ore.Sys.K811Q2Order2
