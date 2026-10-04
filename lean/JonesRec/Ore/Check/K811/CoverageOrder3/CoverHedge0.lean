import JonesRec.Ore.Check.K811.CoverageOrder3.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3
theorem cover_hedge0 : ∀ eh ∈ h.edge0, EdgeCheck0 c.g (opList sourceRows c.n) c.roots0 eh := by decide +kernel
#print axioms cover_hedge0
end JonesRec.Ore.Sys.K811Q2Order3
