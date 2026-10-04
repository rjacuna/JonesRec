import JonesRec.Holonomic.SavedUnitPhi0All811.C0Selected00.LeftDenominator
import JonesRec.Holonomic.SavedUnitPhi0All811.C0Selected00.RightDenominator
import JonesRec.Holonomic.SavedUnitPhi0All811.C0Selected00.Numerator
import Mathlib.Tactic
namespace JonesRec.Holonomic.SavedUnitPhi0All811.C0Selected00.Actual
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000000
def originalNum (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2)))))
def originalDen (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))))
def leftNum (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 3))))
def leftDen (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (-1)) (.pow (.var 2) 1)))))
def leftMultiplier (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))
def rightNum (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2))))
def rightDen (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))))
def rightMultiplier (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.int (1))
theorem left_denominator (v N Z : K) : leftDen v N Z * leftMultiplier v N Z = originalDen v N Z := by
  have h := LeftDenominator.checked v N Z (1:K)
  change leftDen v N Z * leftMultiplier v N Z + (((-1 : ℤ) : K))*originalDen v N Z = 0 at h
  linear_combination h
theorem right_denominator (v N Z : K) : rightDen v N Z * rightMultiplier v N Z = originalDen v N Z := by
  have h := RightDenominator.checked v N Z (1:K)
  change rightDen v N Z * rightMultiplier v N Z + (((-1 : ℤ) : K))*originalDen v N Z = 0 at h
  linear_combination h
theorem numerator (v N Z : K) : leftNum v N Z * leftMultiplier v N Z + rightNum v N Z * rightMultiplier v N Z = originalNum v N Z := by
  have h := Numerator.checked v N Z (1:K)
  change leftNum v N Z * leftMultiplier v N Z + rightNum v N Z * rightMultiplier v N Z + (((-1 : ℤ) : K))*originalNum v N Z = 0 at h
  linear_combination h
theorem coefficient_binding (v N Z : K) (ho : originalDen v N Z ≠ 0)
    (hl : leftDen v N Z ≠ 0) (hr : rightDen v N Z ≠ 0) :
    originalNum v N Z / originalDen v N Z =
      leftNum v N Z / leftDen v N Z + rightNum v N Z / rightDen v N Z := by
  have hleft : leftNum v N Z / leftDen v N Z =
      (leftNum v N Z * leftMultiplier v N Z) / originalDen v N Z := by
    apply (div_eq_div_iff hl ho).2
    rw [← left_denominator v N Z]
    ring
  have hright : rightNum v N Z / rightDen v N Z =
      (rightNum v N Z * rightMultiplier v N Z) / originalDen v N Z := by
    apply (div_eq_div_iff hr ho).2
    rw [← right_denominator v N Z]
    ring
  rw [← numerator v N Z, add_div, ← hleft, ← hright]
#print axioms coefficient_binding
end
end JonesRec.Holonomic.SavedUnitPhi0All811.C0Selected00.Actual
