import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance09Column03
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 9 3 = Data.scalar 9 3 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance09Column03
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance09Column03.balance
