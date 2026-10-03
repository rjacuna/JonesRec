import JonesRec.Holonomic.TerminalOriginalTensor811

/-! The unchanged original Et matrix acts on the actual retained terminal
source. All eliminated coordinates follow from proved finite-source
constraints, including the genuine joint-top child. -/
namespace JonesRec.Holonomic.TerminalOriginalBinding811
open TerminalOriginalTensor811.Data
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_original_terminal (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) :
    ThirdEndpointSource811.serializedSource44 v n n k3=
      (originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)).mulVec
        (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  have h := TerminalFirstGuards811.first_lower_guard v hv n
  have hA : lowerPole v (v^n) ((v^k3)^2)≠0 :=
    RankFourPrimitiveBinding811.lower_pole_ne v n k3 hk
  rw [TerminalOriginalTensor811.original_canonical_binding _ _ _ _ h hA]
  exact TerminalFirstRecovery811.actual_full_terminal_recovery v hv n k3 hk

theorem actual_original_contraction (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (a : Fin 44 → K) :
    dotProduct a (ThirdEndpointSource811.serializedSource44 v n n k3)=
      dotProduct (fun j : Fin 12 => ∑ r : Fin 44,
          a r*originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2) r j)
        (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  rw [actual_original_terminal v hv n k3 hk]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro r hr
  ring

#print axioms actual_original_terminal
#print axioms actual_original_contraction
end
end JonesRec.Holonomic.TerminalOriginalBinding811
