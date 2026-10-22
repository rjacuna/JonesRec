import JonesRec.SkeinUV.PeripheralAnnihilation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Imported trefoil peripheral data and stored operator revision 335.
Source: aj/data/stored_A_longitude_3_1_981d64c798c7922e.json
SHA256: c41dadacfb323045d6f9f4a753e158fb4ab9b62a6fe2cd5a31f56d3b21b613b3
The geometry/orientation of these U/V matrices is an input boundary.
The rational-function identities below are checked by Lean, not by the
source record's historical certification flags.
-/
namespace JonesRec.SkeinUV.Instances.TrefoilEmpty
open Matrix PeripheralAnnihilation AnnihilationCertificate
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def rawU (t x : K) : Matrix (Fin 2) (Fin 2) K :=
  !![(((((((-2)*(t^6))*(x^4))+((5*(t^6))*(x^2)))-(t^6))+((t^2)*(x^2)))-(t^2)), ((((((((2*(t^8))*(x^6))-((9*(t^8))*(x^4)))+((9*(t^8))*(x^2)))-(t^8))+((t^4)*(x^4)))-((3*(t^4))*(x^2)))+1);
    (((((-(t^8))*(x^4))+((3*(t^8))*(x^2)))-(t^8))+(t^4)), ((((((((((t^10)*(x^6))-((5*(t^10))*(x^4)))+((6*(t^10))*(x^2)))-(t^10))+((t^6)*(x^4)))-((4*(t^6))*(x^2)))+(2*(t^6)))+((t^2)*(x^2)))-(3*(t^2)))]

def rawV (t x : K) : Matrix (Fin 2) (Fin 2) K :=
  !![((((-2)*(t^5))*(x^3))+((3*(t^5))*x)), ((((((((2*(t^8))*(x^5))-((7*(t^8))*(x^3)))+((4*(t^8))*x))+((t^4)*(x^3)))-((2*(t^4))*x))+(2*x))/t);
    (((-(t^7))*(x^3))+((2*(t^7))*x)), (((((((t^9)*(x^5))-((4*(t^9))*(x^3)))+((3*(t^9))*x))+((t^5)*(x^3)))-((3*(t^5))*x))+(t*x))]

def U (t m : Kˣ) := rawU (t:K)⁻¹ (-((m:K)+(m:K)⁻¹))
def V (t m : Kˣ) := rawV (t:K)⁻¹ (-((m:K)+(m:K)⁻¹))
def actionMatrix (t m : Kˣ) := preparedForward t m true (U t m) (V t m)

def storedTerms : List Term := [
  ⟨0,3,6,-1⟩,
  ⟨0,4,7,1⟩,
  ⟨0,5,11,1⟩,
  ⟨0,6,12,-1⟩,
  ⟨1,0,1,-1⟩,
  ⟨1,1,3,1⟩,
  ⟨1,2,6,1⟩,
  ⟨1,4,10,-1⟩,
  ⟨1,5,11,-1⟩,
  ⟨1,6,13,1⟩,
  ⟨2,0,0,1⟩,
  ⟨2,1,3,-1⟩,
  ⟨2,2,3,-1⟩,
  ⟨2,3,6,1⟩]

def coeff (t m : Kˣ) : Fin 3 → K := coefficients t m storedTerms 2

def expectedMatrix (t m : Kˣ) : Matrix (Fin 2) (Fin 2) K :=
  !![((((((((m:K)^4)+((m:K)^2))+1)*((t:K)^4))-(2*((m:K)^6)))-((m:K)^4))/(((t:K)^8)-(((m:K)^2)*((t:K)^4)))), (((((((-((m:K)^2))-2)*((t:K)^8))+((((m:K)^6)-((m:K)^2))*((t:K)^4)))+(2*((m:K)^8)))+((m:K)^6))/(((t:K)^10)-(((m:K)^2)*((t:K)^6))));
    (((((m:K)^2)*((t:K)^4))-((m:K)^6))/(((t:K)^10)-(((m:K)^2)*((t:K)^6)))), (((((((m:K)^4)-(2*((m:K)^2)))*((t:K)^8))+((((m:K)^6)-((m:K)^4))*((t:K)^4)))+((m:K)^8))/(((t:K)^12)-(((m:K)^2)*((t:K)^8))))]

def expectedCoeff (t m : Kˣ) : Fin 3 → K :=
  ![(((((((m:K)^8)-((m:K)^6))*((t:K)^12))-((m:K)^12))+((m:K)^10))/((t:K)^24)), ((((((-((t:K)^24))+(((m:K)^2)*((t:K)^20)))+(((m:K)^4)*((t:K)^12)))+(((-((m:K)^10))-((m:K)^8))*((t:K)^4)))+((m:K)^12))/((t:K)^28)), ((((((t:K)^12)-(((m:K)^4)*((t:K)^8)))-(((m:K)^2)*((t:K)^4)))+((m:K)^6))/((t:K)^12))]

def witness (t m : Kˣ) : Witness K 2 2 := ⟨![![1, 0],
    ![((((((((m:K)^4)+((m:K)^2))+1)*((t:K)^4))-(2*((m:K)^6)))-((m:K)^4))/(((t:K)^8)-(((m:K)^2)*((t:K)^4)))), (((((m:K)^2)*((t:K)^4))-((m:K)^6))/(((t:K)^10)-(((m:K)^2)*((t:K)^6))))],
    ![((((((((((m:K)^4)+((m:K)^2))+1)*((t:K)^20))+((((-((m:K)^8))-((m:K)^6))-((m:K)^4))*((t:K)^8)))+((((-((m:K)^10))-((m:K)^8))-((m:K)^6))*((t:K)^4)))+(2*((m:K)^12)))+((m:K)^10))/(((t:K)^28)-(((m:K)^2)*((t:K)^20)))), (((((((m:K)^2)*((t:K)^20))-(((m:K)^6)*((t:K)^8)))-(((m:K)^8)*((t:K)^4)))+((m:K)^12))/(((t:K)^30)-(((m:K)^2)*((t:K)^22))))]]⟩

end
end JonesRec.SkeinUV.Instances.TrefoilEmpty
