import JonesRec.Holonomic.TerminalFirstEndpoint811

/-! Contractions of the actual finite first source, including its genuine
child. These identities connect literal coefficient rows to the actual
two-state first integrands and the retained sixteen-state terminal source. -/
namespace JonesRec.Holonomic.TerminalFirstFinite811
open ThirdEndpointSource811 TerminalFirstState811 FirstK2PairAction811
open SecondSourceDirectVolume811 SecondSourceTerminalSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def incidentPair (i : Fin 10) : Fin 4 :=
  finProdFinEquiv (Boundary13State811.incident (originalIncident i))

def volumeRow4 (v N X : K) (a : Fin 7 → K) (c : Fin 4) : K :=
  ∑ i : Fin 7, a i*originalShape v N X (retainedVolume i)*
    (if incidentPair (retainedVolume i)=c then 1 else 0)

def volumeRow2 (v N X : K) (a : Fin 7 → K) : Fin 2 → K :=
  volumeRow4 v N X a ᵥ* negativeEmbedding v N X

theorem actual_incident_pair (v : K) (n k : ℕ) (i : Fin 10) :
    actualIncident v n k n i=
      originalShape v (v^n) ((v^k)^2) i*actualPair v n k n (incidentPair i) := by
  simp [actualIncident,incidentValues,actualPair,pairVector,incidentPair,mul_assoc]

theorem volume_row_contraction (v N X : K) (a : Fin 7 → K) (x : Fin 4 → K) :
    dotProduct (volumeRow4 v N X a) x=
      ∑ i : Fin 7, a i*originalShape v N X (retainedVolume i)*
        x (incidentPair (retainedVolume i)) := by
  classical
  unfold volumeRow4 dotProduct
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_assoc]

theorem actual_volume_integrand (v : K) (n k : ℕ) (a : Fin 7 → K) :
    dotProduct (volumeRow4 v (v^n) ((v^k)^2) a)
      (fun c => NewtonSource811.edgeWeight v n k*actualPair v n k n c)=
      ∑ i : Fin 7, a i*NewtonSource811.edgeWeight v n k*
        actualIncident v n k n (retainedVolume i) := by
  rw [volume_row_contraction]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_incident_pair]
  ring

theorem actual_first_source_contraction (v : K) (n : ℕ) (a : Fin 8 → K) :
    dotProduct a (firstSource8 v n)=
      (∑ k ∈ Finset.range (n+1),
        dotProduct (volumeRow4 v (v^n) ((v^k)^2) (fun i => a i.castSucc))
          (fun c => NewtonSource811.edgeWeight v n k*actualPair v n k n c))+
      a 7*firstChild v n := by
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  have hvolume (i : Fin 7) : firstSource8 v n i.castSucc=firstVolume v n i := by
    simp [firstSource8]
  simp only [hvolume]
  congr 1
  unfold firstVolume
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [dotProduct,mul_assoc] using
    (actual_volume_integrand v n k (fun i => a i.castSucc)).symm

theorem actual_first_source_embedded (v : K) [Ore.QGeneric v] (n : ℕ) (a : Fin 8 → K) :
    dotProduct a (firstSource8 v n)=
      (∑ k ∈ Finset.range (n+1),
        dotProduct (volumeRow2 v (v^n) ((v^k)^2) (fun i => a i.castSucc))
          (firstState2 v n k))+a 7*firstChild v n := by
  rw [actual_first_source_contraction]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [actual_negative_embedding v n k (by have h := Finset.mem_range.mp hk; omega)]
  exact Matrix.dotProduct_mulVec _ _ _

theorem actual_terminal_tensor_contraction (v : K) (n k3 : ℕ)
    (a : Fin 8 → K) (t : Fin 2 → K) :
    dotProduct (fun c => a ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm c).1*
        t ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm c).2)
      (serializedTerminalSource16 v n k3)=
      dotProduct a (firstSource8 v n)*dotProduct t (outside v n k3) := by
  simp only [dotProduct,actual_serialized_terminal_source16]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  ring

#print axioms actual_incident_pair
#print axioms volume_row_contraction
#print axioms actual_volume_integrand
#print axioms actual_first_source_contraction
#print axioms actual_first_source_embedded
#print axioms actual_terminal_tensor_contraction
end
end JonesRec.Holonomic.TerminalFirstFinite811
