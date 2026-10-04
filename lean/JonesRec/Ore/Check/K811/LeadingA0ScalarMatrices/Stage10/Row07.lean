import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance07Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row07
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 7 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 7 j) (C (Data.scalar 7 j)) := by
  apply Data.actual_entry 7 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance07Column03.balance
  · exact Balance07Column04.balance
  · exact Balance07Column05.balance
  · exact Balance07Column06.balance
  · exact Balance07Column07.balance
  · exact Balance07Column08.balance
  · exact Balance07Column09.balance
  · exact Balance07Column10.balance
  · exact Balance07Column11.balance
  · exact Balance07Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row07
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row07.actual_row
