import JonesRec.Recon.ModularVariableSpecialization
open JonesRec.Recon.PolynomialCircuit
open JonesRec.Recon.ModularVariableSpecialization
namespace JonesRec.Recon.ModularVariableSpecializationCheck
-- All three variables are present; the middle one is the specialization pivot.
def e : Expr 3 :=
  .add (.pow (.add (.add (.var 0) (.var 1)) (.var 2)) 2)
    (.add (.mul (.int (-1)) (.pow (.var 0) 2))
      (.add (.mul (.int (-1)) (.pow (.var 1) 2))
        (.add (.mul (.int (-1)) (.pow (.var 2) 2))
          (.add (.mul (.int (-2)) (.mul (.var 0) (.var 1)))
            (.add (.mul (.int (-2)) (.mul (.var 0) (.var 2)))
              (.mul (.int (-2)) (.mul (.var 1) (.var 2))))))))
theorem middle_variable_crt : ∀ {R : Type*} [CommRing R] (xs : Fin 3 → R), eval xs e = 0 := by
  apply zero_of_specializations e (1 : Fin 3) 3 (by decide)
    (fun j => by fin_cases j <;> decide) [7,11]
    (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl <;> decide)
    (by decide) (by decide) (fun p => {0,1,2})
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · intro p hp g hg
    simp [e,eval,show (1 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide]
    ring
#print axioms middle_variable_crt
end JonesRec.Recon.ModularVariableSpecializationCheck
#print axioms JonesRec.Recon.ModularVariableSpecialization.degree_bound
#print axioms JonesRec.Recon.ModularVariableSpecialization.eval_inVariable
#print axioms JonesRec.Recon.ModularVariableSpecialization.packed_zero_of_points
#print axioms JonesRec.Recon.ModularVariableSpecialization.zero_of_specializations
