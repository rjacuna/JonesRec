import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage07.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage07.Balance12Column08
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 12 8 = Data.scalar 12 8 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage07.Balance12Column08
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage07.Balance12Column08.balance
