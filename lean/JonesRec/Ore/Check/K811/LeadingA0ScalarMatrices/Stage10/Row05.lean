import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance05Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row05
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 5 j) ((Phi0 Source.rb 13 (2 : ℚ) 10) 5 j) (C (Data.scalar 5 j)) := by
  apply Data.actual_entry 5 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance05Column03.balance
  · exact Balance05Column04.balance
  · exact Balance05Column05.balance
  · exact Balance05Column06.balance
  · exact Balance05Column07.balance
  · exact Balance05Column08.balance
  · exact Balance05Column09.balance
  · exact Balance05Column10.balance
  · exact Balance05Column11.balance
  · exact Balance05Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row05
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Row05.actual_row
