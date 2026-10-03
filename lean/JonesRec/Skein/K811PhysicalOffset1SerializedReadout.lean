import JonesRec.Skein.K811PhysicalOffset1Inactive
import JonesRec.Holonomic.ActualMomentSource811
import JonesRec.Holonomic.PhysicalCoupledRow174811

/-! Bind the literal scalar reduction to the actual certificate source layout.
This does not identify the literal input with the physical color row. -/
namespace JonesRec.Skein.K811PhysicalOffset1SerializedReadout
open K811PhysicalOffset1Literals K811PhysicalOffset1All174
open K811PhysicalOffset1Inactive K811PhysicalOffset1LiteralSourceClasses
open Holonomic.ActualMomentSource811
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def ordinaryRow (n : ℕ) (r : Fin 1044) : Scalar :=
  let ij : Fin 6 × Fin 174 := finProdFinEquiv.symm r
  Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput ij.1 ij.2)

theorem scalar_six (n k : ℕ) (j : Fin 174) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalInput j) =
      ∑ b : Fin 6, Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput b j) *
        Holonomic.LowerFirstFormalMoments811.momentWeights n b k := by
  have hz (b : Fin 6) (h : b = 2 ∨ b = 3 ∨ b = 5) :
      Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput b j) = 0 := by
    rw [inactive_output b j h]
    rfl
  have h2 := hz 2 (Or.inl rfl)
  have h3 := hz 3 (Or.inr (Or.inl rfl))
  have h5 := hz 5 (Or.inr (Or.inr rfl))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalInput j) =
    Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 0 j) * Holonomic.LowerFirstFormalMoments811.momentWeights n 0 k + (Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 1 j) * Holonomic.LowerFirstFormalMoments811.momentWeights n 1 k + (Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 2 j) * Holonomic.LowerFirstFormalMoments811.momentWeights n 2 k + (Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 3 j) * Holonomic.LowerFirstFormalMoments811.momentWeights n 3 k + (Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 4 j) * Holonomic.LowerFirstFormalMoments811.momentWeights n 4 k + (Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 5 j) * Holonomic.LowerFirstFormalMoments811.momentWeights n 5 k)))))
  simp [Holonomic.LowerFirstFormalMoments811.momentWeights,
    h2, h3, h5,
    zero_mul, mul_one, zero_add, add_zero]
  have h := scalar_at v Holonomic.TerminalFirstFormalSource811.parameter_transcendental n k j
  simp_rw [output_independent] at h
  simpa [pow_mul, Nat.mul_comm, add_assoc] using h

theorem actual_ordinary_readout (n : ℕ) :
    dotProduct (ordinaryRow n) (Holonomic.LowerFirstFormalMoments811.ordinaryMoments1044 n) =
      ∑ j : Fin 174, oldContribution v n j := by
  classical
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 6 × Fin 174 ≃ Fin 1044)]
  simp only [ordinaryRow, Equiv.symm_apply_apply,
    Holonomic.LowerFirstFormalMoments811.ordinaryMoments1044,
    Holonomic.LowerFirstMomentRelations811.sixMomentBanks,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [oldContribution, Holonomic.LowerFirstMomentRelations811.weightedCoupledMoments, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [scalar_six]
  simp only [Finset.sum_mul, mul_assoc]

def serializedRow (n : ℕ) : Fin 1319 → Scalar :=
  Fin.append (Fin.append (ordinaryRow n) (0 : Fin 24 → Scalar))
    (0 : Fin 251 → Scalar)

theorem actual_serialized_readout (frame future : Profile) (n : ℕ) :
    dotProduct (serializedRow n) (source1319 frame future n) =
      ∑ j : Fin 174, oldContribution v n j := by
  unfold serializedRow source1319 main1068
  rw [Holonomic.PhysicalCoupledRow174811.append_dotProduct,
    Holonomic.PhysicalCoupledRow174811.append_dotProduct]
  simp only [zero_dotProduct, add_zero]
  exact actual_ordinary_readout n

#print axioms scalar_six
#print axioms actual_ordinary_readout
#print axioms actual_serialized_readout
end
end JonesRec.Skein.K811PhysicalOffset1SerializedReadout
