import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance07Column06
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 7 6 = Data.scalar 7 6 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance07Column06
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance07Column06.balance
