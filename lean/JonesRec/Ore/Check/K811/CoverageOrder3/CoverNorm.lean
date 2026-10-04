import JonesRec.Ore.Check.K811.CoverageOrder3.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3
theorem cover_norm : ∀ O ∈ c.orbits, 1 ≤ |O.can.getD 0 0| ∧ |O.can.getD 0 0| < |(c.g : ℚ)| ^ (O.can.length - 1) := by decide +kernel
#print axioms cover_norm
end JonesRec.Ore.Sys.K811Q2Order3
