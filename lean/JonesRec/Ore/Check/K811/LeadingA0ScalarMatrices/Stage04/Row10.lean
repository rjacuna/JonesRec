import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance10Column06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance10Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance10Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance10Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance10Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Row10
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 10 j) ((Phi0 Source.rb 13 (2 : ℚ) 4) 10 j) (C (Data.scalar 10 j)) := by
  apply Data.actual_entry 10 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance10Column06.balance
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance10Column09.balance
  · exact Balance10Column10.balance
  · exact Balance10Column11.balance
  · exact Balance10Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Row10
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Row10.actual_row
