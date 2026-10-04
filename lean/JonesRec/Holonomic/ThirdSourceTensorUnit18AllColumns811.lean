import JonesRec.Holonomic.ThirdSourceTensorUnit18Column13Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column5Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column7Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column9Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column11Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column13FinalAssembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column15Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column17Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column19Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Column21Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18AllColumns811
open ThirdSourceTensorUnit18Recipe811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem actual_combined_all (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) (j : Fin 22) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) j=(if j=3 then ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) else 0) := by
  fin_cases j
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (0:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column13Assembly811.actual_combined_column1 v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (1:Fin 11)
  · rw [if_pos (by decide)]
    exact ThirdSourceTensorUnit18Column13Assembly811.actual_combined_column3 v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (2:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column5Assembly811.actual_column5_at v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (3:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column7Assembly811.actual_column7_at v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (4:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column9Assembly811.actual_column9_at v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (5:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column11Assembly811.actual_column11_at v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (6:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column13FinalAssembly811.actual_column13_at v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (7:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column15Assembly811.actual_column15_at v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (8:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column17Assembly811.actual_column17_at v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (9:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column19Assembly811.actual_column19_at v n k2 k3 hk
  · rw [if_neg (by decide)]
    exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) (10:Fin 11)
  · rw [if_neg (by decide)]
    exact ThirdSourceTensorUnit18Column21Assembly811.actual_column21_at v n k2 k3 hk
#print axioms actual_combined_all

theorem actual_combined_vector (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    (fun j : Fin 22 => combined v (v^n) ((v^k2)^2) ((v^k3)^2) j)=Pi.single (3:Fin 22) (ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2)) := by
  funext j
  simpa only [Pi.single_apply] using actual_combined_all v n k2 k3 hk j
#print axioms actual_combined_vector
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18AllColumns811
