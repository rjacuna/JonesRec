import JonesRec.Ore.Check.K811.CoverageOrder1.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1
theorem cover_osum : ∀ O ∈ c.orbits, ∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordp0 (O.a + t) =
    ∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordpn (O.a + t) := by decide +kernel
#print axioms cover_osum
end JonesRec.Ore.Sys.K811Q2Order1
