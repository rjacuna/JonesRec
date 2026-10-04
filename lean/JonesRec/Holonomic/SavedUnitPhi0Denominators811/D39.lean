import JonesRec.Holonomic.SavedUnitPhi0FactorLiterals811
import JonesRec.Recon.PackedModularCircuit
import Mathlib.Tactic
namespace JonesRec.Holonomic.SavedUnitPhi0Denominators811.D39
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000000
def denominator (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))))
def product (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.mul (.int (-1)) (.mul (.mul (.pow (.mul (.int (1)) (.pow (.var 1) 1)) 4) (.mul (.pow (.mul (.int (1)) (.pow (.var 0) 1)) 8) (.pow (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (1)) (.pow (.var 2) 1))) 1))) (.mul (.pow (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))) (.int (-1))) 2) (.mul (.pow (.add (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.int (-1))) 1) (.pow (.add (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.int (1))) 1)))))
def circuit : Recon.PolynomialCircuit.Expr 4 := (.add (.mul (.int (-1)) (.mul (.mul (.pow (.mul (.int (1)) (.pow (.var 1) 1)) 4) (.mul (.pow (.mul (.int (1)) (.pow (.var 0) 1)) 8) (.pow (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (1)) (.pow (.var 2) 1))) 1))) (.mul (.pow (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))) (.int (-1))) 2) (.mul (.pow (.add (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.int (-1))) 1) (.pow (.add (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.int (1))) 1))))) (.mul (.int (-1)) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))))))
theorem checked (v N Z Y : K) : Recon.PolynomialCircuit.eval ![v,N,Z,Y] circuit = 0 := by
  exact Recon.PolynomialCircuit.check_sound circuit 19 64 [64] 0 (by decide) ![v,N,Z,Y]
theorem factorization (v N Z : K) : denominator v N Z = product v N Z := by
  have h := checked v N Z (1:K)
  change product v N Z + (((-1:ℤ):K))*denominator v N Z = 0 at h
  linear_combination -h
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k<n) : denominator v (v^n) ((v^k)^2) ≠ 0 := by
  rw [factorization]
  change ((-1:ℤ):K) * (((SavedUnitPhi0FactorLiterals811.literal v (v^n) ((v^k)^2) 0)^4 * ((SavedUnitPhi0FactorLiterals811.literal v (v^n) ((v^k)^2) 1)^8 * (SavedUnitPhi0FactorLiterals811.literal v (v^n) ((v^k)^2) 2)^1)) * ((SavedUnitPhi0FactorLiterals811.literal v (v^n) ((v^k)^2) 3)^2 * ((SavedUnitPhi0FactorLiterals811.literal v (v^n) ((v^k)^2) 6)^1 * (SavedUnitPhi0FactorLiterals811.literal v (v^n) ((v^k)^2) 7)^1))) ≠ 0
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (SavedUnitPhi0FactorLiterals811.actual_literal_ne v hv n k hk 0)) (mul_ne_zero (pow_ne_zero 8 (SavedUnitPhi0FactorLiterals811.actual_literal_ne v hv n k hk 1)) (pow_ne_zero 1 (SavedUnitPhi0FactorLiterals811.actual_literal_ne v hv n k hk 2)))) (mul_ne_zero (pow_ne_zero 2 (SavedUnitPhi0FactorLiterals811.actual_literal_ne v hv n k hk 3)) (mul_ne_zero (pow_ne_zero 1 (SavedUnitPhi0FactorLiterals811.actual_literal_ne v hv n k hk 6)) (pow_ne_zero 1 (SavedUnitPhi0FactorLiterals811.actual_literal_ne v hv n k hk 7)))))
#print axioms checked
#print axioms actual_denominator_ne
end
end JonesRec.Holonomic.SavedUnitPhi0Denominators811.D39
