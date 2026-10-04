import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance02Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row02
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 2 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 2 j) (C (Data.scalar 2 j)) := by
  apply Data.actual_entry 2 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance02Column03.balance
  · exact Balance02Column04.balance
  · exact Balance02Column05.balance
  · exact Balance02Column06.balance
  · exact Balance02Column07.balance
  · exact Balance02Column08.balance
  · exact Balance02Column09.balance
  · exact Balance02Column10.balance
  · exact Balance02Column11.balance
  · exact Balance02Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row02
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row02.actual_row
