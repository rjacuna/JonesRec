import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Balance08Column11
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 8 11 = Data.scalar 8 11 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Balance08Column11
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Balance08Column11.balance
