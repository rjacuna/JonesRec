import JonesRec.Holonomic.Born23FluxFactors811
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_8_C1
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_11_C1

/-! Selection of literal scalar terms from the immutable incident laws.
The coefficients are retained as original fractions. Their first-index
independence and moment comparison are separate proof obligations. -/
namespace JonesRec.Holonomic.Born23CoefficientRecipes811
open Recon.PolynomialCircuit JonesRec.Ore.Check.A811Born23Scalar
open Born23SourceSnapshot811 Born23FluxFactors811
noncomputable section
variable {K : Type*} [Field K]

def originalNumerator (r : Fin 3) (c : Fin 2) : Fin 19 → Expr 4 :=
  (![
    ![FULLINCIDENT_N_2_C1.originalNumeratorCircuits,FULLINCIDENT_N_2_C3.originalNumeratorCircuits],
    ![FULLINCIDENT_N_8_C1.originalNumeratorCircuits,FULLINCIDENT_N_8_C3.originalNumeratorCircuits],
    ![FULLINCIDENT_N_11_C1.originalNumeratorCircuits,FULLINCIDENT_N_11_C3.originalNumeratorCircuits]] r) c

def originalDenominator (r : Fin 3) (c : Fin 2) : Fin 19 → Expr 4 :=
  (![
    ![FULLINCIDENT_N_2_C1.originalDenominatorCircuits,FULLINCIDENT_N_2_C3.originalDenominatorCircuits],
    ![FULLINCIDENT_N_8_C1.originalDenominatorCircuits,FULLINCIDENT_N_8_C3.originalDenominatorCircuits],
    ![FULLINCIDENT_N_11_C1.originalDenominatorCircuits,FULLINCIDENT_N_11_C3.originalDenominatorCircuits]] r) c

def originalTerm (v N X : K) (r : Fin 3) (c : Fin 2) (i : Fin 19) : K :=
  eval ![v,N,X,1] (originalNumerator r c i)/
    eval ![v,N,X,1] (originalDenominator r c i)

def a0 (v N : K) : Fin 3 → K := ![-originalTerm v N 1 0 0 8,0,0]
def a1 (v N : K) (r : Fin 3) : K := -originalTerm v N 1 r 1 14
def a2 (v N : K) (r : Fin 3) : K :=
  -(1-v^(-2 : ℤ))*originalTerm v N 1 r 1 17

def sourceVector (v N X : K) : Fin 3 → Fin 2 → K := ![
  ![literalNumeratorZero v N X/literalDenominatorZero v N X,
    literalNumeratorZero v N X/literalDenominatorZero v N X],
  ![0,literalNumeratorOne v N X/literalDenominatorOne v N X],
  ![0,literalNumeratorTwo v N X/literalDenominatorTwo v N X]]

theorem source_term_zero (v N X : K) (r : Fin 3) (c : Fin 2) :
    originalTerm v N X r c 0=sourceVector v N X r c := by
  fin_cases r <;> fin_cases c
  · rfl
  · rfl
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_8_C1.p1,eval,sourceVector]
  · rfl
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_11_C1.p1,eval,sourceVector]
  · rfl

theorem flux_term_five (v N X : K) (h : Regular v N X) (r : Fin 3) (c : Fin 2) :
    originalTerm v N X r c 5=flux v N X r c := by
  fin_cases r <;> fin_cases c
  · exact literal_flux_zerozero v N X h
  · exact literal_flux_zeroone v N X h
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_8_C1.p1,eval,flux]
  · exact literal_flux_oneone v N X h
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_11_C1.p1,eval,flux]
  · exact literal_flux_twoone v N X h

#print axioms source_term_zero
#print axioms flux_term_five
end
end JonesRec.Holonomic.Born23CoefficientRecipes811
