import JonesRec.Holonomic.ThirdSourceTensorResidue1Column0Assembly811
import JonesRec.Holonomic.ThirdSourceTensorResidue1Column1Assembly811
import JonesRec.Holonomic.ThirdSourceTensorResidue1Column2Assembly811
import JonesRec.Holonomic.ThirdSourceTensorResidue1Column3Assembly811
import JonesRec.Holonomic.ThirdSourceTensorResidue1Column4Assembly811
import JonesRec.Holonomic.ThirdSourceTensorResidue1Column5Assembly811
import JonesRec.Holonomic.ThirdSourceTensorResidue1Column6Assembly811
import JonesRec.Holonomic.ThirdSourceTensorResidue1Column7Assembly811
import JonesRec.Holonomic.ThirdSourceTensorResidue1Tail811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1AllColumns811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorNodeAffine811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 1000000

def target (v N Z Y : K) : Fin 22→K := Pi.single 2 (a1 v N Z/Y)+Pi.single 3 (b1 v N Z/Y)

theorem actual_combined_all (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k2 k3 : ℕ) (hk : k3<n) (j : Fin 22) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) j=target v (v^n) ((v^k3)^2) ((v^k2)^2) j := by
  fin_cases j
  · have h := ThirdSourceTensorResidue1Column0Assembly811.actual_combined v n k2 k3 hk
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Column1Assembly811.actual_combined v n k2 k3 hk
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Column2Assembly811.actual_combined v n k2 k3 hk
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Column3Assembly811.actual_combined v n k2 k3 hk
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Column4Assembly811.actual_combined v hv n k2 k3 hk
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Column5Assembly811.actual_combined v hv n k2 k3 hk
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Column6Assembly811.actual_combined v hv n k2 k3 hk
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Column7Assembly811.actual_combined v hv n k2 k3 hk
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (8:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (9:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (10:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (11:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (12:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (13:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (14:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (15:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (16:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (17:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (18:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (19:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (20:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
  · have h := ThirdSourceTensorResidue1Tail811.actual_combined_tail v (v^n) ((v^k2)^2) ((v^k3)^2) (21:Fin 22) (by decide)
    simpa [target,Pi.single_apply] using h
theorem actual_combined_vector (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k2 k3 : ℕ) (hk : k3<n) :
    (fun j : Fin 22 => combined v (v^n) ((v^k2)^2) ((v^k3)^2) j)=
      target v (v^n) ((v^k3)^2) ((v^k2)^2) := by
  funext j
  exact actual_combined_all v hv n k2 k3 hk j
#print axioms actual_combined_all
#print axioms actual_combined_vector
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1AllColumns811
