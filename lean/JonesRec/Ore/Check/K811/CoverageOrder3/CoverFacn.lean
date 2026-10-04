import JonesRec.Ore.Check.K811.CoverageOrder3.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3
theorem cover_facn : PEq ((sourceRows c.n).map (Int.cast : ℤ → ℚ)) (facL c.g c.orbits OrbitRec.ordpn h.cn h.en) := by decide +kernel
#print axioms cover_facn
end JonesRec.Ore.Sys.K811Q2Order3
