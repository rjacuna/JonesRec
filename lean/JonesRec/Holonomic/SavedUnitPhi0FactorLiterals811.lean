import JonesRec.Holonomic.SavedUnitPhi0Factors811
import JonesRec.Recon.PolynomialCircuit
namespace JonesRec.Holonomic.SavedUnitPhi0FactorLiterals811
noncomputable section
variable {K : Type*} [Field K]
def literal (v N Z : K) : Fin 11 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,1] (.mul (.int (1)) (.pow (.var 1) 1)),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.mul (.int (1)) (.pow (.var 0) 1)),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (1)) (.pow (.var 2) 1))),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))) (.int (-1))),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 1) (.pow (.var 1) 1))) (.int (-1))),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 1) (.pow (.var 1) 1))) (.int (1))),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.int (-1))),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))) (.int (1))),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (2)) (.pow (.var 2) 1)) (.int (-1))),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 1))) (.int (-1))),
Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 1))) (.int (1)))]
theorem literal_binding (v N Z : K) (i : Fin 11) :
    literal v N Z i = SavedUnitPhi0Factors811.factor v N Z i := by
  fin_cases i <;> simp [literal,SavedUnitPhi0Factors811.factor,Recon.PolynomialCircuit.eval] <;> ring
theorem actual_literal_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k<n) (i : Fin 11) : literal v (v^n) ((v^k)^2) i ≠ 0 := by
  rw [literal_binding]
  exact SavedUnitPhi0Factors811.actual_factor_ne v hv n k hk i
#print axioms literal_binding
#print axioms actual_literal_ne
end
end JonesRec.Holonomic.SavedUnitPhi0FactorLiterals811
