import JonesRec.Skein.K811PhysicalOffset1Classes
namespace JonesRec.Skein.K811PhysicalOffset1Representative160
open K811PhysicalOffset1Literals
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def shape0 : Recon.RationalCircuit.Expr 3 := .mul (.add (.int 0) (.int (1))) (.inv (.add (.int 0) (.int (1))) )
def shape1 : Recon.RationalCircuit.Expr 3 := .mul (.add (.int 0) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.inv (.add (.add (.int 0) (.int (-1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) )
def shape4 : Recon.RationalCircuit.Expr 3 := .mul (.add (.int 0) (.int (1))) (.inv (.add (.add (.int 0) (.mul (.int (-1)) (.inv (.int (2))))) (.mul (.int (1)) (.pow (.var 2) 1))) )
def output : Recon.RationalCircuit.Expr 3 := (.add (.add (.add (originalInput 160) (.mul (.int (-1)) (.mul (originalOutput 0 160) shape0))) (.mul (.int (-1)) (.mul (originalOutput 1 160) shape1))) (.mul (.int (-1)) (.mul (originalOutput 4 160) shape4)))
def numerator : Recon.PolynomialCircuit.Expr 3 := (Recon.RationalCircuit.fraction output).1
theorem cleared_numerator_zero {R : Type*} [CommRing R] (xs : Fin 3 → R) : Recon.PolynomialCircuit.eval xs numerator = 0 := by
  exact Recon.PolynomialCircuit.check_sound numerator 90 4503599627370496 [4503599627370496] 0 (by decide +kernel) xs
theorem rational_output_zero {K : Type*} [Field K] (xs : Fin 3 → K) (h : Recon.RationalCircuit.Regular xs output) : Recon.RationalCircuit.eval xs output = 0 := by
  have hs := (Recon.RationalCircuit.fraction_sound xs output h).1
  change Recon.RationalCircuit.eval xs output = Recon.PolynomialCircuit.eval xs numerator / _ at hs
  rw [cleared_numerator_zero, zero_div] at hs
  exact hs
#print axioms cleared_numerator_zero
#print axioms rational_output_zero
end JonesRec.Skein.K811PhysicalOffset1Representative160
