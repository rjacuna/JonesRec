import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage09.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage09.Balance12Column03
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 12 3 = Data.scalar 12 3 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage09.Balance12Column03
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage09.Balance12Column03.balance
