import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage02.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage02.Balance07Column12
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 7 12 = Data.scalar 7 12 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage02.Balance07Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage02.Balance07Column12.balance
