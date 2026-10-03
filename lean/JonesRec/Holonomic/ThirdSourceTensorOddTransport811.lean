import JonesRec.Holonomic.ThirdSourceTensorMomentRows174811

/-! All selected odd core moments propagate by one diagonal node factor,
independent of the inner summation index. This uses the original source
connection, not a supplied recurrence or a saved matrix equality. -/
namespace JonesRec.Holonomic.ThirdSourceTensorOddTransport811
open ThirdSourceTensorOriginalBinding811 ThirdSourceTensorCoreFinite811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open ThirdSourceTensorSelectedMomentSource811 ThirdSourceTensorTopFamilyFinite811
open ThirdSourceMoments811 ThirdCoupledSource811 ThirdSourceIndex811
open ThirdSourceTensorMomentRows174811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def oddFactor (v N Z : K) : K :=
  indexFactor v N Z*nodeFlat v N 1 Z 1 1*leafFlat v N Z 1 1

theorem core_odd_contraction (v N Y Z : K) (j : Fin 11) (f : Fin 22 → K) :
    dotProduct (coreThird v N Y Z (finProdFinEquiv (j,(1 : Fin 2)))) f =
      oddFactor v N Z*f (finProdFinEquiv (j,(1 : Fin 2))) := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 11 × Fin 2 ≃ Fin 22)]
  simp only [Fintype.sum_prod_type,coreThird,coreBits,Equiv.symm_apply_apply]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [Fin.sum_univ_two]
  simp [oddFactor,nodeFlat,ChannelState811.upper]

theorem actual_slice_shift (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k3<n) (j : Fin 11) (e : Fin 2) :
    sourceSlice v n k2 (k3+1) e (finProdFinEquiv (j,(1 : Fin 2))) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0*
        (oddFactor v (v^n) ((v^k3)^2)*sourceSlice v n k2 k3 0 (finProdFinEquiv (j,(1 : Fin 2))))+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1*
        (oddFactor v (v^n) ((v^k3)^2)*sourceSlice v n k2 k3 1 (finProdFinEquiv (j,(1 : Fin 2)))) := by
  unfold sourceSlice
  rw [ThirdSourceOriginalConnection811.actual_original_source_k3 v n k2 k3 hk]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 22 × Fin 2 ≃ Fin 44)]
  simp only [Fintype.sum_prod_type,
    actual_third_pair _ _ _ _ (regular_at v n k2 k3 hk)
      (actual_leaf_diagonal_ne v n k2 k3 hk)]
  change (∑ s : Fin 22, ∑ f : Fin 2,
    coreThird v (v^n) ((v^k2)^2) ((v^k3)^2) (finProdFinEquiv (j,(1 : Fin 2))) s*
      normalizedLeaf v (v^n) ((v^k3)^2) e f*
      ThirdEndpointSource811.serializedSource44 v n k2 k3 (finProdFinEquiv (s,f))) = _
  rw [Finset.sum_comm]
  simp only [Fin.sum_univ_two]
  have hd (f : Fin 2) := core_odd_contraction v (v^n) ((v^k2)^2) ((v^k3)^2) j
    (fun s => ThirdEndpointSource811.serializedSource44 v n k2 k3 (finProdFinEquiv (s,f)))
  unfold dotProduct at hd
  have hs (f : Fin 2) :
      (∑ s : Fin 22,coreThird v (v^n) ((v^k2)^2) ((v^k3)^2) (finProdFinEquiv (j,(1 : Fin 2))) s*
        normalizedLeaf v (v^n) ((v^k3)^2) e f*
        ThirdEndpointSource811.serializedSource44 v n k2 k3 (finProdFinEquiv (s,f))) =
      normalizedLeaf v (v^n) ((v^k3)^2) e f*
        (oddFactor v (v^n) ((v^k3)^2)*ThirdEndpointSource811.serializedSource44 v n k2 k3
          (finProdFinEquiv (finProdFinEquiv (j,(1 : Fin 2)),f))) := by
    rw [← hd f,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hs 0,hs 1]

theorem selected_sum (r : Fin 65) (v : K) (n k3 : ℕ) (e : Fin 2) :
    actualQuotient130 v n k3 (finProdFinEquiv (r,e)) =
      ∑ k2 ∈ Finset.range (n+1),literalShape v (v^n) ((v^k2)^2) (coreCoordinates r).1*
        sourceSlice v n k2 k3 e (coreCoordinates r).2 := by
  rw [← actual_selected_moment]
  unfold selectedMoment dotProduct coreSelected
  simp [ite_mul]

theorem actual_future_odd (r : Fin 65) (hodd : (coreBits (coreCoordinates r).2).2=1)
    (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualQuotient130 v n (k3+1) (finProdFinEquiv (r,e)) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0*oddFactor v (v^n) ((v^k3)^2)*
        actualQuotient130 v n k3 (finProdFinEquiv (r,(0 : Fin 2)))+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1*oddFactor v (v^n) ((v^k3)^2)*
        actualQuotient130 v n k3 (finProdFinEquiv (r,(1 : Fin 2))) := by
  have hi : (coreCoordinates r).2=finProdFinEquiv ((coreBits (coreCoordinates r).2).1,(1 : Fin 2)) := by
    rw [← hodd]
    simpa [coreBits] using (finProdFinEquiv.apply_symm_apply (coreCoordinates r).2).symm
  have hs (k2 : ℕ) (f : Fin 2) :
      sourceSlice v n k2 (k3+1) f (coreCoordinates r).2 =
      normalizedLeaf v (v^n) ((v^k3)^2) f 0*
        (oddFactor v (v^n) ((v^k3)^2)*sourceSlice v n k2 k3 0 (coreCoordinates r).2)+
      normalizedLeaf v (v^n) ((v^k3)^2) f 1*
        (oddFactor v (v^n) ((v^k3)^2)*sourceSlice v n k2 k3 1 (coreCoordinates r).2) := by
    simpa only [← hi] using actual_slice_shift v n k2 k3 hk (coreBits (coreCoordinates r).2).1 f
  simp_rw [selected_sum,hs]
  simp only [mul_add,Finset.sum_add_distrib]
  simp_rw [mul_left_comm (literalShape v (v^n) _ _)]
  simp only [← Finset.mul_sum,mul_assoc]

def futureOddRow (r : Fin 65) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
    (normalizedLeaf v (v^n) ((v^k3)^2) e 0*oddFactor v (v^n) ((v^k3)^2)) • selectedBasis r 0+
    (normalizedLeaf v (v^n) ((v^k3)^2) e 1*oddFactor v (v^n) ((v^k3)^2)) • selectedBasis r 1

theorem actual_future_odd_row (r : Fin 65) (hodd : (coreBits (coreCoordinates r).2).2=1)
    (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) ((finProdFinEquiv (r,e)).castAdd 44) =
      dotProduct (futureOddRow r v n k3 e) (actualCoupled174 v n k3) := by
  rw [futureOddRow,add_dotProduct,smul_dotProduct,smul_dotProduct]
  simp only [smul_eq_mul]
  simpa [selectedBasis,single_dotProduct,actualCoupled174] using actual_future_odd r hodd v n k3 hk e

#print axioms core_odd_contraction
#print axioms actual_future_odd
#print axioms actual_future_odd_row
end
end JonesRec.Holonomic.ThirdSourceTensorOddTransport811
