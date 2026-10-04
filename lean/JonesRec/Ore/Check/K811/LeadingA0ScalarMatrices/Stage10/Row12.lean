import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column02
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row12
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 12 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 12 j) (C (Data.scalar 12 j)) := by
  apply Data.actual_entry 12 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance12Column02.balance
  · exact Balance12Column03.balance
  · exact Balance12Column04.balance
  · exact Balance12Column05.balance
  · exact Balance12Column06.balance
  · exact Balance12Column07.balance
  · exact Balance12Column08.balance
  · exact Balance12Column09.balance
  · exact Balance12Column10.balance
  · exact Balance12Column11.balance
  · exact Balance12Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row12
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row12.actual_row
