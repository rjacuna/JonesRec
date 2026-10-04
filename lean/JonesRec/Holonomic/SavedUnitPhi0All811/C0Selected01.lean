import JonesRec.Recon.PolynomialCircuit
namespace JonesRec.Holonomic.SavedUnitPhi0All811.C0Selected01
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000000
def original (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2))) / Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))
def component (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2))) / Recon.PolynomialCircuit.eval ![v,N,Z,1] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))
theorem coefficient_binding (v N Z : K) : original v N Z = component v N Z := by rfl
#print axioms coefficient_binding
end
end JonesRec.Holonomic.SavedUnitPhi0All811.C0Selected01
