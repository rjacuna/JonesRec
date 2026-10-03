import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
import JonesRec.Holonomic.ThirdSourceTensorOriginalBinding811

/-! One structural transport identity covers every selected lower-node row.
These rows have zero primitive flux, hence zero contributions at both faces. -/
namespace JonesRec.Holonomic.ThirdSourceTensorDiagonalRows811
open ThirdSourceIndex811 ThirdSourceTensorSelectedBinding811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorOriginalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def diagonal (v N Z : K) : K := indexFactor v N Z*leafFlat v N Z 1 1*leafFlat v N Z 1 1

theorem bottom_node (v N Y Z : K) (j : Fin 2) :
    nodeFlat v N Y Z 1 j=if j=1 then leafFlat v N Z 1 1 else 0 := by
  fin_cases j <;> simp [nodeFlat,leafFlat,ChannelState811.upper]

theorem actual_bottom_row (v N Y Z : K) (r s : Fin 22)
    (hn : (coreBits r).2=1) :
    coreThird v N Y Z r s=if s=r then diagonal v N Z else 0 := by
  simp only [coreThird,hn,bottom_node]
  by_cases hs : s=r
  · subst s
    simp [hn,diagonal]
  · by_cases hc : (coreBits r).1=(coreBits s).1
    · have hb : (coreBits s).2≠1 := by
        intro hb
        apply hs
        apply (finProdFinEquiv : Fin 11 × Fin 2 ≃ Fin 22).symm.injective
        exact Prod.ext hc.symm (hb.trans hn.symm)
      simp [hc,hb,hs]
    · simp [hc,hs]

theorem actual_selected_diagonal_transport (v N Y Z : K) (r : Fin 65)
    (hn : (coreBits (coreCoordinates r).2).2=1) (s : Fin 22) :
    (∑ j : Fin 22,coreSelected v N Y r j*coreThird v N Y Z j s)=
      diagonal v N Z*coreSelected v N Y r s := by
  classical
  simp only [coreSelected,ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [actual_bottom_row v N Y Z _ s hn]
  by_cases hs : s=(coreCoordinates r).2 <;> simp [hs,mul_comm]

#print axioms actual_selected_diagonal_transport
end
end JonesRec.Holonomic.ThirdSourceTensorDiagonalRows811
