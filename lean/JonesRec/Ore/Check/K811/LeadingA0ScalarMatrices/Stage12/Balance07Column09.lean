import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Balance07Column09
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 7 9 = Data.scalar 7 9 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Balance07Column09
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Balance07Column09.balance
