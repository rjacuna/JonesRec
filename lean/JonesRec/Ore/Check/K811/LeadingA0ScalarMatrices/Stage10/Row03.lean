import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance03Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row03
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 3 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 3 j) (C (Data.scalar 3 j)) := by
  apply Data.actual_entry 3 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance03Column03.balance
  · exact Balance03Column04.balance
  · exact Balance03Column05.balance
  · exact Balance03Column06.balance
  · exact Balance03Column07.balance
  · exact Balance03Column08.balance
  · exact Balance03Column09.balance
  · exact Balance03Column10.balance
  · exact Balance03Column11.balance
  · exact Balance03Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row03
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row03.actual_row
