import JonesRec.Ore.Check.K811.CoverageOrder1.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1
theorem cover_lin : ∀ e ∈ c.roots0 ++ c.rootsoo, e.factor.length = 2 := by decide +kernel
#print axioms cover_lin
end JonesRec.Ore.Sys.K811Q2Order1
