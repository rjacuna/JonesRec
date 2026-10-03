import JonesRec.Ore.Check.K811.CoverageOrder1.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1
theorem cover_nodup : (c.orbits.map (·.can)).Nodup := by decide +kernel
#print axioms cover_nodup
end JonesRec.Ore.Sys.K811Q2Order1
