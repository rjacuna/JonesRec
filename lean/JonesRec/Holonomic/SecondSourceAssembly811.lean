import JonesRec.Holonomic.FirstK2RemainingSource811
import JonesRec.Holonomic.SecondSourceDirectBinding811

/-! The true forty volume coordinates and four genuine first-born children
carry second-index transport. The two primitive rows, eight direct rows and
child row are assembled with their actual finite sources. -/
namespace JonesRec.Holonomic.SecondSourceAssembly811
open QSeries RankFourPrimitive811 ThirdEndpointSource811 FirstK2RemainingSource811
open SecondSourceDirectVolume811 SecondSourceDirectBinding811 SecondSourceChild811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def directRow (v N V2 V3 : K) (i : Fin 8) (t : Fin 4) (jd : Fin 11 × Fin 4) : K :=
  if h : jd.1.val < 10 then originalDirectMatrix v N V2 V3 (i,t) (⟨jd.1.val,h⟩,jd.2) else 0

def childRow (v N Y Z : K) (t : Fin 4) (jd : Fin 11 × Fin 4) : K :=
  if jd.1=10 then flatChildMatrix v N Y Z t jd.2 else 0

def sourceMatrix (v : K) (n k2 k3 : ℕ) : Matrix (Fin 11 × Fin 4) (Fin 11 × Fin 4) K :=
  fun it => ![remainingMatrix v n k2 k3 (0,it.2),
    directRow v (v^n) (v^k2) (v^k3) 0 it.2,
    directRow v (v^n) (v^k2) (v^k3) 1 it.2,
    directRow v (v^n) (v^k2) (v^k3) 2 it.2,
    remainingMatrix v n k2 k3 (1,it.2),
    directRow v (v^n) (v^k2) (v^k3) 3 it.2,
    directRow v (v^n) (v^k2) (v^k3) 4 it.2,
    directRow v (v^n) (v^k2) (v^k3) 5 it.2,
    directRow v (v^n) (v^k2) (v^k3) 6 it.2,
    directRow v (v^n) (v^k2) (v^k3) 7 it.2,
    childRow v (v^n) ((v^k2)^2) ((v^k3)^2) it.2] it.1

theorem direct_row_action (v : K) (n k2 k3 : ℕ) (i : Fin 8) (t : Fin 4) :
    dotProduct (directRow v (v^n) (v^k2) (v^k3) i t) (source44 v n k2 k3)=
      ∑ jd : Fin 10 × Fin 4, originalDirectMatrix v (v^n) (v^k2) (v^k3) (i,t) jd*
        source44Volume v n k2 k3 jd.1 jd.2 := by
  simp only [dotProduct,Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  simp only [directRow,Fin.val_last,lt_self_iff_false,dite_false,zero_mul,
    Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  simp [directRow,source44,j.isLt]

theorem child_row_action (v : K) (n k2 k3 : ℕ) (t : Fin 4) :
    dotProduct (childRow v (v^n) ((v^k2)^2) ((v^k3)^2) t) (source44 v n k2 k3)=
      ∑ d : Fin 4, flatChildMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) t d*
        birth1 v n k2 k3 (Boundary13State811.tailBits d) := by
  simp only [dotProduct,Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  simp only [childRow]
  have hn (j : Fin 10) : (j.castSucc : Fin 11) ≠ 10 := by
    intro hh
    have hv := congrArg Fin.val hh
    change j.val=10 at hv
    omega
  simp [hn,source44]

theorem actual_source_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2<n) :
    source44 v n (k2+1) k3=(sourceMatrix v n k2 k3).mulVec (source44 v n k2 k3) := by
  funext it
  rcases it with ⟨i,t⟩
  fin_cases i
  · simpa [source44,sourceMatrix,Matrix.mulVec,FirstK2CoefficientRecipes811.selectedVolumeIncident] using
      congrFun (actual_remaining_k2 v n k2 k3 h2) (0,t)
  · simpa [source44,sourceMatrix,Matrix.mulVec,direct_row_action,directIncident] using
      actual_original_direct_volume_k2 v n k2 k3 h2 0 t
  · simpa [source44,sourceMatrix,Matrix.mulVec,direct_row_action,directIncident] using
      actual_original_direct_volume_k2 v n k2 k3 h2 1 t
  · simpa [source44,sourceMatrix,Matrix.mulVec,direct_row_action,directIncident] using
      actual_original_direct_volume_k2 v n k2 k3 h2 2 t
  · simpa [source44,sourceMatrix,Matrix.mulVec,FirstK2CoefficientRecipes811.selectedVolumeIncident] using
      congrFun (actual_remaining_k2 v n k2 k3 h2) (1,t)
  · simpa [source44,sourceMatrix,Matrix.mulVec,direct_row_action,directIncident] using
      actual_original_direct_volume_k2 v n k2 k3 h2 3 t
  · simpa [source44,sourceMatrix,Matrix.mulVec,direct_row_action,directIncident] using
      actual_original_direct_volume_k2 v n k2 k3 h2 4 t
  · simpa [source44,sourceMatrix,Matrix.mulVec,direct_row_action,directIncident] using
      actual_original_direct_volume_k2 v n k2 k3 h2 5 t
  · simpa [source44,sourceMatrix,Matrix.mulVec,direct_row_action,directIncident] using
      actual_original_direct_volume_k2 v n k2 k3 h2 6 t
  · simpa [source44,sourceMatrix,Matrix.mulVec,direct_row_action,directIncident] using
      actual_original_direct_volume_k2 v n k2 k3 h2 7 t
  · change birth1 v n (k2+1) k3 (Boundary13State811.tailBits t)=
      dotProduct (childRow v (v^n) ((v^k2)^2) ((v^k3)^2) t) (source44 v n k2 k3)
    rw [child_row_action]
    simpa only [Matrix.mulVec,dotProduct] using
      congrFun (actual_flat_child_k2 v n k2 k3 h2) t

def serializedMatrix (v : K) (n k2 k3 : ℕ) : Matrix (Fin 44) (Fin 44) K :=
  fun i j => sourceMatrix v n k2 k3
    ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm i)
    ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm j)

theorem actual_serialized_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2<n) :
    serializedSource44 v n (k2+1) k3=
      (serializedMatrix v n k2 k3).mulVec (serializedSource44 v n k2 k3) := by
  funext i
  have he := congrFun (actual_source_k2 v n k2 k3 h2)
    ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm i)
  rw [serializedSource44,he]
  simp only [Matrix.mulVec,dotProduct,serializedMatrix,serializedSource44]
  exact Fintype.sum_equiv (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44) _ _
    (by intro j; simp)

#print axioms direct_row_action
#print axioms child_row_action
#print axioms actual_source_k2
#print axioms actual_serialized_k2
end
end JonesRec.Holonomic.SecondSourceAssembly811
