import JonesRec.Ore.Check.K811.CoverageOrder1.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1
theorem cover_fac0 : PEq ((sourceRows 0).map (Int.cast : ℤ → ℚ)) (facL c.g c.orbits OrbitRec.ordp0 h.c0 h.e0) := by decide +kernel
#print axioms cover_fac0
end JonesRec.Ore.Sys.K811Q2Order1
