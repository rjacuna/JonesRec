import JonesRec.Holonomic.LowerSymmetryFourMatrix811

/-! Actual source primitive for original symmetry rows 8,9,20,21.
The endpoint-safe source transport includes k2=n, and the actual future
channel support is proved separately in LowerSymmetryFuturePrimitive811. -/
namespace JonesRec.Holonomic.LowerSymmetryFourPoint811
open LowerSymmetryFourCoefficients811 LowerSymmetryFourMatrix811
open LowerSymmetryFutureSource811 LowerSymmetryFutureTransport811
open LowerSymmetryFutureRational811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def primitive (v : K) (n k2 k3 : ℕ) (r : Fin 4) : K :=
  LowerSymmetryFuturePrimitive811.regularizedPrimitive v n k2 k3 (primitiveIndex r)

def closedVolume (v : K) (n k2 k3 : ℕ) (r : Fin 4) : K :=
  source44Volume v n k2 k3 (incidentIndex r) (closedTail r)
def topVolume (v : K) (n k2 k3 : ℕ) (r : Fin 4) : K :=
  source44Volume v n k2 k3 (incidentIndex r) (topTail r)
def regClosed (v : K) (n k2 k3 : ℕ) (r : Fin 4) : K :=
  regularizedVolume v n k2 k3 (incidentIndex r) (closedTail r)
def regTop (v : K) (n k2 k3 : ℕ) (r : Fin 4) : K :=
  regularizedVolume v n k2 k3 (incidentIndex r) (topTail r)

theorem serialized_closed (v : K) (n k2 k3 : ℕ) (r : Fin 4) :
    serializedSource44 v n k2 k3 (closedColumn r)=closedVolume v n k2 k3 r := by
  fin_cases r <;> rfl

theorem serialized_top (v : K) (n k2 k3 : ℕ) (r : Fin 4) :
    serializedSource44 v n k2 k3 (topColumn r)=topVolume v n k2 k3 r := by
  fin_cases r <;> rfl

theorem regularized_closed (v : K) (n k2 k3 : ℕ) (r : Fin 4) :
    regularizedSource44 v n k2 k3 (closedColumn r)=regClosed v n k2 k3 r := by
  fin_cases r <;> rfl

theorem regularized_top (v : K) (n k2 k3 : ℕ) (r : Fin 4) :
    regularizedSource44 v n k2 k3 (topColumn r)=regTop v n k2 k3 r := by
  fin_cases r <;> rfl

theorem primitive_formula (v : K) (n k2 k3 : ℕ) (r : Fin 4) :
    primitive v n k2 k3 r=q0 v*regClosed v n k2 k3 r+
      q1 v (v^n) ((v^k2)^2)*regTop v n k2 k3 r := by
  have hs0 := regularized_closed v n k2 k3 r
  have hs1 := regularized_top v n k2 k3 r
  unfold primitive LowerSymmetryFuturePrimitive811.regularizedPrimitive dotProduct
  fin_cases r
  all_goals
    simp [primitiveIndex,LowerSymmetryFuturePrimitive811.quotientRow,
      add_mul,Finset.sum_add_distrib,ite_mul,original_quotient_zero,original_quotient_one,
      closedColumn,topColumn] at hs0 hs1 ⊢
    rw [hs0,hs1]

theorem actual_reg_closed_shift (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (hk : k2 ≤ n) (r : Fin 4) :
    regClosed v n (k2+1) 0 r=
      u00 v ((v^k2)^2)*regClosed v n k2 0 r+
      u01 v (v^n) ((v^k2)^2)*regTop v n k2 0 r := by
  have hi : SecondSourceDirectVolume811.directIncident (directIndex r)=incidentIndex r := by
    fin_cases r <;> rfl
  have hh := actual_flat_volume_shift v n k2 0 hk (directIndex r) (closedTail r)
  rw [hi] at hh
  simp only [pow_zero,one_pow] at hh
  rw [flat_closed_action v (v^n) ((v^k2)^2)
    (LowerSymmetryFourCoefficients811.regular_at v n k2 hk) r] at hh
  exact hh

theorem actual_reg_top_shift (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (hk : k2 ≤ n) (r : Fin 4) :
    regTop v n (k2+1) 0 r=u11 v (v^n) ((v^k2)^2)*regTop v n k2 0 r := by
  have hi : SecondSourceDirectVolume811.directIncident (directIndex r)=incidentIndex r := by
    fin_cases r <;> rfl
  have hh := actual_flat_volume_shift v n k2 0 hk (directIndex r) (topTail r)
  rw [hi] at hh
  simp only [pow_zero,one_pow] at hh
  rw [flat_top_action v (v^n) ((v^k2)^2)
    (LowerSymmetryFourCoefficients811.regular_at v n k2 hk) r] at hh
  exact hh

theorem actual_regularized_delta (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (hk : k2 ≤ n) (r : Fin 4) :
    primitive v n (k2+1) 0 r-primitive v n k2 0 r=
      v^2/R v ((v^k2)^2)*regClosed v n k2 0 r := by
  rw [primitive_formula,primitive_formula,actual_reg_closed_shift v n k2 hk r,
    actual_reg_top_shift v n k2 hk r]
  have hp : (v^(k2+1))^2=v^2*(v^k2)^2 := by rw [pow_succ]; ring
  rw [hp]
  exact local_scalar_delta v (v^n) ((v^k2)^2)
    (LowerSymmetryFourCoefficients811.regular_at v n k2 hk) _ _

theorem actual_reg_closed (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2 ≤ n) (r : Fin 4) :
    regClosed v n k2 k3 r=phi v (v^n) ((v^k2)^2)*closedVolume v n k2 k3 r := by
  rw [← regularized_closed,← actual_regularized_source v n k2 k3 hk,serialized_closed]
  rfl

theorem actual_ordinary_delta (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (hk : k2 ≤ n) (r : Fin 4) :
    primitive v n (k2+1) 0 r-primitive v n k2 0 r=
      (1-literalValue v (v^n) 3*ThirdSourceMoments811.literalShape v (v^n) ((v^k2)^2) 2)*
        closedVolume v n k2 0 r := by
  rw [actual_regularized_delta v n k2 hk r,actual_reg_closed v n k2 0 hk r,
    original_ambient_coefficient v (v^n) ((v^k2)^2)
      (LowerSymmetryFourCoefficients811.regular_at v n k2 hk)]
  ring

theorem actual_future_zero (v : K) (n : ℕ) (r : Fin 4) : primitive v n (n+1) 0 r=0 :=
  LowerSymmetryFuturePrimitive811.actual_regularized_future_zero v n 0 (primitiveIndex r)

#print axioms serialized_closed
#print axioms serialized_top
#print axioms regularized_closed
#print axioms regularized_top
#print axioms primitive_formula
#print axioms actual_reg_closed_shift
#print axioms actual_reg_top_shift
#print axioms actual_regularized_delta
#print axioms actual_reg_closed
#print axioms actual_ordinary_delta
#print axioms actual_future_zero
end
end JonesRec.Holonomic.LowerSymmetryFourPoint811
