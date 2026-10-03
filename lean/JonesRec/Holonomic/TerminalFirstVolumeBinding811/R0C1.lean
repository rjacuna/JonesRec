import JonesRec.Holonomic.TerminalFirstVolumeBinding811.Denominators

namespace JonesRec.Holonomic.TerminalFirstVolumeBinding811.R0C1
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open scoped Matrix BigOperators
theorem volume_binding (v N X : K) (h : Regular v N X) :
    effectiveIntegrand2 v N X 0 1=
      TerminalFirstFinite811.volumeRow2 v N X (fun i : Fin 7 => scalarConstraint2x8 v N 0 i.castSucc) 1 := by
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
  have qe : originalValue v N X 13=eval ![v,N,X] originalNumerator13/denominatorProduct13 v N X := by
    change eval ![v,N,X] originalNumerator13/eval ![v,N,X] originalDenominator13 = _
    rw [TerminalFirstDeltaBinding811.Denominators.binding13]
  have q64 := TerminalFirstBindings811.original_one v N 1
  have q66 : originalValue v N 1 66=eval ![v,N,1] originalNumerator66/denominatorProduct66 v N 1 := by
    change eval ![v,N,1] originalNumerator66/eval ![v,N,1] originalDenominator66 = _
    rw [Denominators.binding66]
  have q67 : originalValue v N 1 67=eval ![v,N,1] originalNumerator67/denominatorProduct67 v N 1 := by
    change eval ![v,N,1] originalNumerator67/eval ![v,N,1] originalDenominator67 = _
    rw [Denominators.binding67]
  simp [effectiveIntegrand2,effectiveIntegrand2Ids,effectiveIntegrand2Ids0,effectiveIntegrand2Ids1,TerminalFirstFinite811.volumeRow2,TerminalFirstFinite811.volumeRow4,TerminalFirstFinite811.incidentPair,TerminalFirstState811.retainedVolume,ThirdEndpointSource811.originalShape,ThirdEndpointSource811.originalIncident,Boundary13State811.incident,TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,scalarConstraint2x8,scalarConstraint2x8Ids,scalarConstraint2x8Ids0,scalarConstraint2x8Ids1,valueOpt,qe,q64,q66,q67]
  simp [originalNumerator13,denominatorProduct13,originalNumerator66,denominatorProduct66,originalNumerator67,denominatorProduct67,TerminalFirstGuards811.factor_binding,eval]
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
    | (convert neg_ne_zero.mpr f0 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f1 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f2 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f3 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f4 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f5 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f6 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f7 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f8 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f9 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f10 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f11 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f12 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f13 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f15 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f16 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f17 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f18 using 1 <;> ring)
    | (convert neg_ne_zero.mpr f19 using 1 <;> ring)
  )
  ring_nf
  all_goals
    have hself : 1-v^2*X ≠ 0 := by convert neg_ne_zero.mpr f1 using 1 <;> ring
    have hmix : -1+v^4*X*N^2 ≠ 0 := by convert f4 using 1 <;> ring
    field_simp [hself,hmix] <;> ring
#print axioms volume_binding
end
end JonesRec.Holonomic.TerminalFirstVolumeBinding811.R0C1
