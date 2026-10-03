import JonesRec.Holonomic.SelectedThirdRow3Source811
import JonesRec.Holonomic.SelectedThirdRow3TerminalRecipes811

/-! Actual selected row3 lower and full16 terminal contractions. These use
only the literal fixed coefficient recipes and the already-proved source
images. The terminal defect is formed before applying the actual16 source;
no singular second-index transport or stable12 constraint is evaluated. -/
namespace JonesRec.Holonomic.SelectedThirdRow3Faces811
open SelectedThirdRow3Recipes811 SelectedThirdRow3Source811
open ThirdEndpointSource811 ThirdCoupledSource811 ThirdSourceMoments811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def transportSourceRow (v N Y Z : K) : Fin 44 → K :=
  (transportRow v N 1 Z) ᵥ* (selectedMatrix130 v N Y)
def defectSourceRow (v N Y Z : K) : Fin 44 → K :=
  sourceRow v N Y Z-transportSourceRow v N Y Z+fluxRow v N Y Z
def lowerContractionRow (v N Z : K) : Fin 32 → K :=
  (-fluxRow v N 1 Z) ᵥ* (SecondSourceLowerBinding811.originalLowerMatrix v N)
def terminalContractionRow (v N Z : K) : Fin 16 → K :=
  (defectSourceRow v N (N^2) Z) ᵥ*
    (SecondSourceTerminalBinding811.originalSerializedPointMatrix v N Z)

def actualFlux (v : K) (n k2 k3 : ℕ) : K :=
  dotProduct (fluxRow v (v^n) ((v^k2)^2) ((v^k3)^2))
    (serializedSource44 v n k2 k3)
def actualTransportMoment (v : K) (n k2 k3 : ℕ) : K :=
  dotProduct (transportRow v (v^n) 1 ((v^k3)^2))
    ((selectedMatrix130 v (v^n) ((v^k2)^2)).mulVec (serializedSource44 v n k2 k3))

theorem actual_transport_moment (v : K) (n k2 k3 : ℕ) :
    actualTransportMoment v n k2 k3=
      dotProduct (transportSourceRow v (v^n) ((v^k2)^2) ((v^k3)^2))
        (serializedSource44 v n k2 k3) := by
  exact Matrix.dotProduct_mulVec _ _ _

theorem actual_transport_finite_sum (v : K) (n k3 : ℕ) :
    (∑ k2 ∈ Finset.range (n+1), actualTransportMoment v n k2 k3)=
      dotProduct (transportRow v (v^n) 1 ((v^k3)^2)) (actualQuotient130 v n k3) := by
  simp only [actualTransportMoment,actualQuotient130,dotProduct_sum]

theorem actual_lower_flux (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    -actualFlux v n 0 k3=
      dotProduct (lowerContractionRow v (v^n) ((v^k3)^2)) (actualLowerFamily32 v n k3) := by
  simp only [actualFlux,pow_zero,one_pow]
  rw [SecondSourceLowerBinding811.actual_original_lower v n k3,Matrix.dotProduct_mulVec]
  simp only [lowerContractionRow,Matrix.neg_vecMul,neg_dotProduct]

theorem actual_terminal_defect (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3 < n) :
    serializedSource44 v n n (k3+1) 5-actualTransportMoment v n n k3+actualFlux v n n k3=
      dotProduct (terminalContractionRow v (v^n) ((v^k3)^2))
        (SecondSourceTerminalSource811.serializedTerminalSource16 v n k3) := by
  rw [actual_row_three_k3 v n n k3 h3,actual_transport_moment]
  change dotProduct (sourceRow v (v^n) ((v^n)^2) ((v^k3)^2)) (serializedSource44 v n n k3)-
    dotProduct (transportSourceRow v (v^n) ((v^n)^2) ((v^k3)^2)) (serializedSource44 v n n k3)+
    dotProduct (fluxRow v (v^n) ((v^n)^2) ((v^k3)^2)) (serializedSource44 v n n k3)=_
  rw [← sub_dotProduct,← add_dotProduct]
  change dotProduct (defectSourceRow v (v^n) ((v^n)^2) ((v^k3)^2))
    (serializedSource44 v n n k3)=_
  rw [SecondSourceTerminalBinding811.actual_original_terminal_point v n k3 (Nat.le_of_lt h3),
    Matrix.dotProduct_mulVec]
  rfl

#print axioms actual_transport_moment
#print axioms actual_transport_finite_sum
#print axioms actual_lower_flux
#print axioms actual_terminal_defect
end
end JonesRec.Holonomic.SelectedThirdRow3Faces811
