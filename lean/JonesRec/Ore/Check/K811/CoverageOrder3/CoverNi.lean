import JonesRec.Ore.Check.K811.CoverageOrder3.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3
theorem cover_nI : (c.rootsoo.map fun e => e.mult * e.deg).sum = c.n := by decide +kernel
#print axioms cover_nI
end JonesRec.Ore.Sys.K811Q2Order3
