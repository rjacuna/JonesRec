import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column00
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column02
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row11
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 11 j) ((Phi0 Source.rb 13 (2 : ℚ) 11) 11 j) (C (Data.scalar 11 j)) := by
  apply Data.actual_entry 11 j
  intro hb
  fin_cases j
  · exact Balance11Column00.balance
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance11Column02.balance
  · exact Balance11Column03.balance
  · exact Balance11Column04.balance
  · exact Balance11Column05.balance
  · exact Balance11Column06.balance
  · exact Balance11Column07.balance
  · exact Balance11Column08.balance
  · exact Balance11Column09.balance
  · exact Balance11Column10.balance
  · exact Balance11Column11.balance
  · exact Balance11Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row11
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row11.actual_row
