import JonesRec.Ore.Check.K811.CoverageOrder2.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order2
theorem cover_dual0 : ∀ t ∈ choices c.roots0 c.k, ∃ dv ∈ h.duals0, dv.1 = t ∧
    DualChk (hull0 (slopes c.roots0 t)) c.n (c.k - 1) (c.mu t) dv.2.1 dv.2.2 := by decide +kernel
#print axioms cover_dual0
end JonesRec.Ore.Sys.K811Q2Order2
