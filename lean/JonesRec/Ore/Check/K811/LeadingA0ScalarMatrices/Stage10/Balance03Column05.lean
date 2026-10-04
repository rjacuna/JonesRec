import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column05
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 3 5 = Data.scalar 3 5 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column05
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column05.balance
