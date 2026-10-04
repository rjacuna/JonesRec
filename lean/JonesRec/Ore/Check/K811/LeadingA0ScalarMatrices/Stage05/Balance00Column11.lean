import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage05.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage05.Balance00Column11
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 0 11 = Data.scalar 0 11 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage05.Balance00Column11
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage05.Balance00Column11.balance
