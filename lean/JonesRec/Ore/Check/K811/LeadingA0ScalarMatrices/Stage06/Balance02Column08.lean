import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance02Column08
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 2 8 = Data.scalar 2 8 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance02Column08
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance02Column08.balance
