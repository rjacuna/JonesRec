import JonesRec.Holonomic.TerminalOriginalTensor811.Data
import JonesRec.Holonomic.TerminalOriginalScalar811

namespace JonesRec.Holonomic.TerminalOriginalTensor811.Geometry
open Data TerminalOriginalScalar811.Data
open TerminalFirstRecipes811 (Regular)
open SecondSourceTerminalSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
def scalarTensor (v N Z : K) : Matrix (Fin 44) (Fin 12) K := fun r c =>
  let it : Fin 11 × Fin 4 := finProdFinEquiv.symm r
  let jd : Fin 6 × Fin 2 := finProdFinEquiv.symm c
  targetMatrix v N it.1 jd.1*tailFactor v N Z it.2*
    (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)
theorem tensor_geometry (v N Z : K) (h : Regular v N 1) :
    scalarTensor v N Z=serializedTerminalMatrix v N Z*
      TerminalFirstRecovery811.recoveryMatrix16x12 v N := by
  funext r c
  let it : Fin 11 × Fin 4 := finProdFinEquiv.symm r
  let jd : Fin 6 × Fin 2 := finProdFinEquiv.symm c
  change targetMatrix v N it.1 jd.1*tailFactor v N Z it.2*
    (if (Boundary13State811.tailBits it.2).2=jd.2 then 1 else 0)=
      ∑ a : Fin 16, serializedTerminalMatrix v N Z r a*
        TerminalFirstRecovery811.recoveryMatrix16x12 v N a c
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16)]
  simp only [serializedTerminalMatrix,terminalMatrix,TerminalFirstRecovery811.recoveryMatrix16x12,
    Equiv.symm_apply_apply,Fintype.sum_prod_type]
  simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change (if (Boundary13State811.tailBits it.2).2=jd.2 then
      targetMatrix v N it.1 jd.1*tailFactor v N Z it.2 else (0 : K))=
    ∑ a : Fin 8, if (Boundary13State811.tailBits it.2).2=jd.2 then
      terminalIncidentMatrix v N it.1 a*tailFactor v N Z it.2*
        TerminalFirstRecovery811.recoveryMatrix8x6 v N a jd.1 else 0
  by_cases hb : (Boundary13State811.tailBits it.2).2=jd.2
  · simp only [hb,if_true]
    rw [TerminalOriginalScalar811.canonical_scalar_binding v N h]
    change (∑ a : Fin 8, terminalIncidentMatrix v N it.1 a*
        TerminalFirstRecovery811.recoveryMatrix8x6 v N a jd.1)*tailFactor v N Z it.2= _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · simp only [hb,if_false,Finset.sum_const_zero]
#print axioms tensor_geometry
end
end JonesRec.Holonomic.TerminalOriginalTensor811.Geometry
