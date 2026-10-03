import JonesRec.Holonomic.TerminalFirstDeltaAssembly811

/-! Preserve the original first-flux interface while its coefficient proof is
assembled from bounded exact product and common-denominator comparisons. -/
namespace JonesRec.Holonomic.TerminalFirstDeltaBinding811
open TerminalFirstRecipes811
noncomputable section
variable {K : Type*} [Field K]
open scoped Matrix BigOperators

theorem local_delta (v N X : K) (h : Regular v N X) (r : Fin 2) :
    ((-dividedFlux4 v N X r) ᵥ* unweightedPair4 v N X-physicalFlux4 v N X r) ᵥ*
      negativeEmbedding4 v N X=effectiveIntegrand2 v N X r := by
  exact TerminalFirstDeltaAssembly811.local_delta v N X h r

#print axioms local_delta
end
end JonesRec.Holonomic.TerminalFirstDeltaBinding811
