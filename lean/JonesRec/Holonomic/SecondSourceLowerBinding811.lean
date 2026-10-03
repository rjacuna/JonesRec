import JonesRec.Holonomic.SecondSourceLower811

/-! The original sparse44-by32 second-lower embedding. The five literal
fraction pairs retain their original numerator and denominator polynomials
from catalog381..385 of the selected-primitive rows4 source export. -/
namespace JonesRec.Holonomic.SecondSourceLowerBinding811
open QSeries QSeries.RacahNewton SecondSourceLower811 ThirdCoupledSource811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def literalNumerator (v N : K) : Fin 5 → K := ![1,-1,v^4*N^2,-1+v^6*N^4,-v^2]
def literalDenominator (v N : K) : Fin 5 → K := ![1,1,-1+v^6*N^4,v^2*N^2-v^6*N^4,1-v^4*N^2]
def literalCoefficient (v N : K) (f : Fin 5) : K := literalNumerator v N f/literalDenominator v N f

def originalLowerIncidentMatrix (v N : K) : Matrix (Fin 11) (Fin 8) K :=
  ![![literalCoefficient v N 0,0,0,0,0,0,0,0],
    ![0,literalCoefficient v N 0,0,0,0,0,0,0],
    ![0,0,literalCoefficient v N 0,0,0,0,0,0],
    ![0,literalCoefficient v N 1,literalCoefficient v N 2,0,0,0,0,0],
    ![0,0,0,literalCoefficient v N 0,0,0,0,0],
    ![0,0,0,0,literalCoefficient v N 0,0,0,0],
    ![0,0,0,0,0,literalCoefficient v N 0,0,0],
    ![0,0,0,0,0,0,literalCoefficient v N 0,0],
    ![0,0,0,0,literalCoefficient v N 1,0,literalCoefficient v N 2,0],
    ![0,0,0,0,0,literalCoefficient v N 3,literalCoefficient v N 4,0],
    ![0,0,0,0,0,0,0,literalCoefficient v N 0]]

def originalLowerMatrix (v N : K) : Matrix (Fin 44) (Fin 32) K := fun i a =>
  let it := (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm i
  let ad := (finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).symm a
  originalLowerIncidentMatrix v N it.1 ad.1*(if it.2=ad.2 then 1 else 0)

theorem literal_fraction_binding (v N : K) :
    literalCoefficient v N=(![1,-1,mixedFactor v N,selfClosedFactor v N,selfTopFactor v N] : Fin 5 → K) := by
  funext f
  fin_cases f
  · simp [literalCoefficient,literalNumerator,literalDenominator]
  · simp [literalCoefficient,literalNumerator,literalDenominator]
  · simp [literalCoefficient,literalNumerator,literalDenominator,mixedFactor,sub_eq_add_neg,add_comm]
  · change (-1+v^6*N^4)/(v^2*N^2-v^6*N^4)=selfClosedFactor v N
    rw [show v^2*N^2-v^6*N^4=-(v^2*N^2*(v^4*N^2-1)) by ring,div_neg]
    unfold selfClosedFactor
    congr 1
    congr 1
    ring
  · change (-v^2)/(1-v^4*N^2)=selfTopFactor v N
    rw [show 1-v^4*N^2=-(v^4*N^2-1) by ring,div_neg,neg_div,neg_neg]
    rfl

theorem literal_denominators_ne (v N : K) (hv : v≠0) (hN : N≠0)
    (hC : v^6*N^4-1≠0) (hT : v^4*N^2-1≠0) (f : Fin 5) :
    literalDenominator v N f≠0 := by
  fin_cases f
  · simp [literalDenominator]
  · simp [literalDenominator]
  · simpa [literalDenominator,sub_eq_add_neg,add_comm] using hC
  · change v^2*N^2-v^6*N^4≠0
    rw [show v^2*N^2-v^6*N^4=-(v^2*N^2*(v^4*N^2-1)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)) hT)
  · change 1-v^4*N^2≠0
    rw [show 1-v^4*N^2=-(v^4*N^2-1) by ring]
    exact neg_ne_zero.mpr hT

theorem original_lower_binding (v N : K) : originalLowerMatrix v N=serializedLowerMatrix v N := by
  have hm : originalLowerIncidentMatrix v N=lowerIncidentMatrix v N := by
    simp [originalLowerIncidentMatrix,lowerIncidentMatrix,literal_fraction_binding]
  ext i a
  simp only [originalLowerMatrix,serializedLowerMatrix,lowerMatrix,hm]

theorem original_lower_guards_at (v : K) [Ore.QGeneric v] (n : ℕ) (f : Fin 5) :
    literalDenominator v (v^n) f≠0 := by
  have h := RankFourPrimitive811.regular_lattice v n 0
  have hc : v^6*(v^n)^4-1≠0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (6+n*4) (by omega)
  exact literal_denominators_ne v (v^n) h.v_ne h.N_ne hc h.color2 f

theorem actual_original_lower (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    serializedSource44 v n 0 k3=(originalLowerMatrix v (v^n)).mulVec (actualLowerFamily32 v n k3) := by
  rw [original_lower_binding]
  exact actual_lower_family v n k3

#print axioms literal_fraction_binding
#print axioms literal_denominators_ne
#print axioms original_lower_binding
#print axioms original_lower_guards_at
#print axioms actual_original_lower
end
end JonesRec.Holonomic.SecondSourceLowerBinding811
