import JonesRec.Ore.Check.K811.CoverageOrder2.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order2
theorem cover_cov0 : ∀ e ∈ c.roots0, ∃ eh ∈ h.edge0, eh.gamma = e.gamma := by decide +kernel
#print axioms cover_cov0
end JonesRec.Ore.Sys.K811Q2Order2
