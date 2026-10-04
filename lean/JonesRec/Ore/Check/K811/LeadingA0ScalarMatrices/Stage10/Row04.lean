import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance04Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row04
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 4 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 4 j) (C (Data.scalar 4 j)) := by
  apply Data.actual_entry 4 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance04Column03.balance
  · exact Balance04Column04.balance
  · exact Balance04Column05.balance
  · exact Balance04Column06.balance
  · exact Balance04Column07.balance
  · exact Balance04Column08.balance
  · exact Balance04Column09.balance
  · exact Balance04Column10.balance
  · exact Balance04Column11.balance
  · exact Balance04Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row04
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row04.actual_row
