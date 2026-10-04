import JonesRec.Ore.Check.K811.CoverageOrder3.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3
theorem cover_covI : ∀ e ∈ c.rootsoo, ∃ eh ∈ h.edgeI, eh.gamma = e.gamma := by decide +kernel
#print axioms cover_covI
end JonesRec.Ore.Sys.K811Q2Order3
