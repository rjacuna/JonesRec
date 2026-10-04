import JonesRec.Holonomic.ThirdSourceTensorUnit17Column1Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column3Assembly811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column5Actual811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column7Actual811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column9Actual811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Actual811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column13Actual811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Actual811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column17Actual811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column19Actual811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column21Actual811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17AllColumns811
open ThirdSourceTensorUnit17Recipe811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
/-- The complete original shared recipe recovers its nonzero affine target on the original strict domain. -/
theorem actual_combined_target (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) =
      Pi.single 1 (ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2)) := by
  classical
  funext j
  fin_cases j <;> simp only [Pi.single_apply, Fin.reduceEq, ite_true, ite_false]
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 0
  · exact ThirdSourceTensorUnit17Column1Assembly811.actual_combined_column1 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 1
  · exact ThirdSourceTensorUnit17Column3Assembly811.actual_combined_column3 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 2
  · exact ThirdSourceTensorUnit17Column5Actual811.actual_combined_column5 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 3
  · exact ThirdSourceTensorUnit17Column7Actual811.actual_combined_column7 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 4
  · exact ThirdSourceTensorUnit17Column9Actual811.actual_combined_column9 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 5
  · exact ThirdSourceTensorUnit17Column11Actual811.actual_combined_column11 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 6
  · exact ThirdSourceTensorUnit17Column13Actual811.actual_combined_column13 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 7
  · exact ThirdSourceTensorUnit17Column15Actual811.actual_combined_column15 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 8
  · exact ThirdSourceTensorUnit17Column17Actual811.actual_combined_column17 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 9
  · exact ThirdSourceTensorUnit17Column19Actual811.actual_combined_column19 v n k2 k3 hk
  · exact combined_even v (v^n) ((v^k2)^2) ((v^k3)^2) 10
  · exact ThirdSourceTensorUnit17Column21Actual811.actual_combined_column21 v n k2 k3 hk
theorem actual_dotProduct (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n)
    (x : Fin 22 → K) :
    dotProduct (combined v (v^n) ((v^k2)^2) ((v^k3)^2)) x =
      ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) * x 1 := by
  classical
  rw [actual_combined_target v n k2 k3 hk, single_dotProduct]
#print axioms actual_dotProduct
#print axioms actual_combined_target
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17AllColumns811
