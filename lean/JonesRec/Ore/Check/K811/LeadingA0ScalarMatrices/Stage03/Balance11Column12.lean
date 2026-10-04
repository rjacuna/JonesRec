import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage03.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage03.Balance11Column12
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 11 12 = Data.scalar 11 12 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage03.Balance11Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage03.Balance11Column12.balance
