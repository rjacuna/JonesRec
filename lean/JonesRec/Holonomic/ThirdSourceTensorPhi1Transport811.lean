import JonesRec.Holonomic.ThirdSourceTensorTopFamilyFiniteAll811
import JonesRec.Holonomic.ThirdSourceTensorSelectedMomentSource811
import JonesRec.Holonomic.ThirdSourceTensorTransport811

/-! Reconstruct the six future first-moment rows from the checked actual
inverse-index residue identities. Both original tensor leaves are retained. -/
namespace JonesRec.Holonomic.ThirdSourceTensorPhi1Transport811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorOriginalBinding811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorNodeAffine811
open ThirdSourceTensorCoreFinite811 ThirdSourceMoments811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def firstEven : Fin 6 → Fin 65 := ![9,11,19,21,23,25]
def firstOdd : Fin 6 → Fin 65 := ![10,12,20,22,24,26]

 theorem first_even_binding (family : Fin 6) (v N Y : K) :
    coreSelected v N Y (firstEven family) =
      fun s => if s=ThirdSourceTensorR2C5Actual811.evenColumn family then literalShape v N Y 1 else 0 := by
  fin_cases family <;> rfl
 theorem first_odd_binding (family : Fin 6) (v N Y : K) :
    coreSelected v N Y (firstOdd family) =
      fun s => if s=ThirdSourceTensorR2C5Actual811.oddColumn family then literalShape v N Y 1 else 0 := by
  fin_cases family <;> rfl

 theorem first_shape_affine (v N Y a b : K) (h : Regular v N Y) (hY : Y ≠ 0) :
    literalShape v N Y 1 * (a+b/Y) =
      (a+v^4*N^2*b)*literalShape v N Y 1-v^4*N^2*(b/Y) := by
  change (v^4*N^2/(v^4*N^2*Y-1))*(a+b/Y)=_
  change _=(a+v^4*N^2*b)*(v^4*N^2/(v^4*N^2*Y-1))-v^4*N^2*(b/Y)
  field_simp [h.mixed,hY] <;> ring

 theorem core_even_contraction (v N Y Z : K) (j : Fin 11) (f : Fin 22 → K)
    (h : ThirdSourceIndex811.Regular v N Y Z) :
    dotProduct (coreThird v N Y Z (finProdFinEquiv (j,(0 : Fin 2)))) f =
      (a0 v N Z+a1 v N Z/Y)*f (finProdFinEquiv (j,(0 : Fin 2)))+
      (b0 v N Z+b1 v N Z/Y)*f (finProdFinEquiv (j,(1 : Fin 2))) := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 11 × Fin 2 ≃ Fin 22)]
  simp only [Fintype.sum_prod_type,coreThird,coreBits,Equiv.symm_apply_apply]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [Fin.sum_univ_two]
  rw [actual_node00_affine v N Y Z h,actual_node01_affine v N Y Z h]
  simp [Finset.sum_add_distrib]

#print axioms first_even_binding
#print axioms first_shape_affine
#print axioms core_even_contraction
end
end JonesRec.Holonomic.ThirdSourceTensorPhi1Transport811
