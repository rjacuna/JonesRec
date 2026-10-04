import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage09.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage09.Balance11Column02
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 11 2 = Data.scalar 11 2 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage09.Balance11Column02
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage09.Balance11Column02.balance
