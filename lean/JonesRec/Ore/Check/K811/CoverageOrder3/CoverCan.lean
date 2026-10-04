import JonesRec.Ore.Check.K811.CoverageOrder3.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3
theorem cover_can : c.CanOK := by unfold SysCert.CanOK; decide +kernel
#print axioms cover_can
end JonesRec.Ore.Sys.K811Q2Order3
