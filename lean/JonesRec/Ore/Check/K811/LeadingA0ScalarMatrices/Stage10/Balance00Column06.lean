import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance00Column06
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 0 6 = Data.scalar 0 6 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance00Column06
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance00Column06.balance
