import JonesRec.Ore.Check.K811.CoverageOrder3.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3
theorem cover_dualI : ∀ t ∈ choices c.rootsoo c.k, ∃ dv ∈ h.dualsI, dv.1 = t ∧
    DualChk (hullInf (slopes c.rootsoo t)) c.n (c.k - 1) (c.delta t) dv.2.1 dv.2.2 := by decide +kernel
#print axioms cover_dualI
end JonesRec.Ore.Sys.K811Q2Order3
