import JonesRec.Holonomic.TerminalFirstShiftBinding811.Denominators

namespace JonesRec.Holonomic.TerminalFirstShiftBinding811.R1C2
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Denominators
theorem original_factor (v N X : K) (h : Regular v N X) :
    physicalFlux4 v N (v^2*X) 1 2 =
      preproductD v N X * dividedFlux4 v N X 1 2 := by
  have f0 : X ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 0 (by decide)
  have f1 : v^2*X-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 1 (by decide)
  have f2 : v^2*N^2+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 2 (by decide)
  have f3 : 1-v^2+v^4*N^2 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 3 (by decide)
  have f4 : v^4*N^2*X-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 4 (by decide)
  have f5 : v^3*N^2-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 5 (by decide)
  have f6 : v^3*N^2+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 6 (by decide)
  have f7 : 1-N^2-v^2*N^2+v^4*N^4 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 7 (by decide)
  have f8 : v^4*X-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 8 (by decide)
  have f9 : v^6*N^2*X-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 9 (by decide)
  have f10 : v*N-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 10 (by decide)
  have f11 : v*N+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 11 (by decide)
  have f12 : v^2*N-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 12 (by decide)
  have f13 : v^2*N+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 13 (by decide)
  have f15 : N ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)
  have f16 : v ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)
  have f17 : v-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 17 (by decide)
  have f18 : v+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 18 (by decide)
  have f19 : X-v^2*N^2 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 19 (by decide)
  change eval ![v,N,v^2*X] originalNumerator24/eval ![v,N,v^2*X] originalDenominator24 =
    (eval ![v,N,X] originalNumerator45/eval ![v,N,X] originalDenominator45)*
      (eval ![v,N,X] originalNumerator28/eval ![v,N,X] originalDenominator28)
  rw [binding24,binding45,binding28]
  simp [originalNumerator24,originalNumerator45,originalNumerator28,
    denominatorProduct24,denominatorProduct45,denominatorProduct28,
    TerminalFirstGuards811.factor_binding,eval]
  field_simp (discharger := first
    | field_simp_discharge
    | (convert f0 using 1 <;> ring)
    | (convert f1 using 1 <;> ring)
    | (convert f2 using 1 <;> ring)
    | (convert f3 using 1 <;> ring)
    | (convert f4 using 1 <;> ring)
    | (convert f5 using 1 <;> ring)
    | (convert f6 using 1 <;> ring)
    | (convert f7 using 1 <;> ring)
    | (convert f8 using 1 <;> ring)
    | (convert f9 using 1 <;> ring)
    | (convert f10 using 1 <;> ring)
    | (convert f11 using 1 <;> ring)
    | (convert f12 using 1 <;> ring)
    | (convert f13 using 1 <;> ring)
    | (convert f15 using 1 <;> ring)
    | (convert f16 using 1 <;> ring)
    | (convert f17 using 1 <;> ring)
    | (convert f18 using 1 <;> ring)
    | (convert f19 using 1 <;> ring)
  )
  ring
#print axioms original_factor
end
end JonesRec.Holonomic.TerminalFirstShiftBinding811.R1C2
