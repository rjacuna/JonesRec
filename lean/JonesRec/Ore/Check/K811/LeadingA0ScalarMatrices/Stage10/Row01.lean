import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance01Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row01
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 1 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 1 j) (C (Data.scalar 1 j)) := by
  apply Data.actual_entry 1 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance01Column03.balance
  · exact Balance01Column04.balance
  · exact Balance01Column05.balance
  · exact Balance01Column06.balance
  · exact Balance01Column07.balance
  · exact Balance01Column08.balance
  · exact Balance01Column09.balance
  · exact Balance01Column10.balance
  · exact Balance01Column11.balance
  · exact Balance01Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row01
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row01.actual_row
