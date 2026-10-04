import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance09Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row09
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 9 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 9 j) (C (Data.scalar 9 j)) := by
  apply Data.actual_entry 9 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance09Column03.balance
  · exact Balance09Column04.balance
  · exact Balance09Column05.balance
  · exact Balance09Column06.balance
  · exact Balance09Column07.balance
  · exact Balance09Column08.balance
  · exact Balance09Column09.balance
  · exact Balance09Column10.balance
  · exact Balance09Column11.balance
  · exact Balance09Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row09
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row09.actual_row
