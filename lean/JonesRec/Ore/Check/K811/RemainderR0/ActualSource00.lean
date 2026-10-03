import JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding
import JonesRec.Ore.Native.Phi0Div
namespace JonesRec.Ore.Check.K811.RemainderR0.ActualSource00
open Polynomial JonesRec.Ore.Native JonesRec.Ore.Sys JonesRec.Ore.DCurv
noncomputable abbrev rb (i : ℕ) := (polyOfList (K811.Rl i)).map (Int.castRingHom ℚ)
/-- The quotient cache is bound to the actual source coefficient at shift zero. -/
theorem actual_cache_source : phiM Source00.M Source00.cs =
    Ideal.Quotient.mk _ ((rb 0).comp (C ((2 : ℚ)^0) * X)) := by
  simpa only [phiM, polyL_map_intCast', pow_zero, C_1, one_mul, comp_X] using
    Source00.actual_source_quotient_binding
end JonesRec.Ore.Check.K811.RemainderR0.ActualSource00
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualSource00.actual_cache_source
