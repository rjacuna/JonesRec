import JonesRec.Holonomic.TerminalFirstBindings811

/-! Bind the exact retained canceled pair, negative embedding and Hgen tensor
to the actual finite first source. The old endpoint is included without
evaluating the raw weighted pair at X=N^2. No source-zero premise is supplied.
The final contraction identifies Hgen with the two genuine scalar source
constraints; proving those constraints zero remains a separate task. -/
namespace JonesRec.Holonomic.TerminalFirstActualBinding811
open TerminalFirstRecipes811 TerminalFirstBindings811 TerminalFirstGuards811
open TerminalFirstState811 TerminalFirstFinite811 TerminalFirstTransport811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_original_pair_k1 (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k : ℕ) (hk : k≤n) :
    FirstK2PairAction811.actualPair v n (k+1) n=
      (unweightedPair4 v (v^n) ((v^k)^2)).mulVec
        (FirstK2PairAction811.actualPair v n k n) := by
  rw [unweighted_pair_binding v (v^n) (v^k) (actual_guard v hv n k hk)]
  exact actual_expanded_pair_k1 v n k

theorem actual_original_negative_embedding (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k : ℕ) (hk : k≤n) :
    (fun c => NewtonSource811.edgeWeight v n k*FirstK2PairAction811.actualPair v n k n c)=
      (negativeEmbedding4 v (v^n) ((v^k)^2)).mulVec (firstState2 v n k) := by
  rw [negative_embedding_binding v (v^n) ((v^k)^2) (actual_guard v hv n k hk)]
  exact actual_negative_embedding v n k hk

theorem actual_original_hgen_contraction (v : K) (n k3 : ℕ) (r : Fin 4) :
    dotProduct (originalHgen4x16 v (v^n) r)
      (SecondSourceTerminalSource811.serializedTerminalSource16 v n k3)=
      dotProduct (scalarConstraint2x8 v (v^n)
        ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).1) (firstSource8 v n)*
      outside v n k3 ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).2 := by
  classical
  have hrow : originalHgen4x16 v (v^n) r=
      fun c => scalarConstraint2x8 v (v^n)
        ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).1
        ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm c).1 *
        (if ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).2=
          ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm c).2 then 1 else 0) := by
    funext c
    exact original_hgen_tensor v (v^n) r c
  rw [hrow]
  have htensor := actual_terminal_tensor_contraction v n k3
    (fun i : Fin 8 => scalarConstraint2x8 v (v^n)
      ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).1 i)
    (fun d : Fin 2 => if ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).2=d
      then (1 : K) else 0)
  simpa [dotProduct] using htensor

#print axioms actual_original_pair_k1
#print axioms actual_original_negative_embedding
#print axioms actual_original_hgen_contraction
end
end JonesRec.Holonomic.TerminalFirstActualBinding811
