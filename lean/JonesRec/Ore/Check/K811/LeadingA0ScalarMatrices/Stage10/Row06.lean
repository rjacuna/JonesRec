import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row06
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 6 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 6 j) (C (Data.scalar 6 j)) := by
  apply Data.actual_entry 6 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance06Column03.balance
  · exact Balance06Column04.balance
  · exact Balance06Column05.balance
  · exact Balance06Column06.balance
  · exact Balance06Column07.balance
  · exact Balance06Column08.balance
  · exact Balance06Column09.balance
  · exact Balance06Column10.balance
  · exact Balance06Column11.balance
  · exact Balance06Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row06
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row06.actual_row
