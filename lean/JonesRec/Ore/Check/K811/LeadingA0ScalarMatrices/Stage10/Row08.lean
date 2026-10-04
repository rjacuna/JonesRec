import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance08Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row08
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 8 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 8 j) (C (Data.scalar 8 j)) := by
  apply Data.actual_entry 8 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance08Column03.balance
  · exact Balance08Column04.balance
  · exact Balance08Column05.balance
  · exact Balance08Column06.balance
  · exact Balance08Column07.balance
  · exact Balance08Column08.balance
  · exact Balance08Column09.balance
  · exact Balance08Column10.balance
  · exact Balance08Column11.balance
  · exact Balance08Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row08
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row08.actual_row
