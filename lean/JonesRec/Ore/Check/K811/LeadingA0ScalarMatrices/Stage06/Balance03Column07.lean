import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance03Column07
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 3 7 = Data.scalar 3 7 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance03Column07
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage06.Balance03Column07.balance
