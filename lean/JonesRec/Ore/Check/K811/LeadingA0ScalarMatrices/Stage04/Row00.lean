import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Data
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance00Column09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance00Column10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance00Column11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance00Column12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Row00
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 0 j) ((Phi0 Source.rb 13 (2 : ℚ) 4) 0 j) (C (Data.scalar 0 j)) := by
  apply Data.actual_entry 0 j
  intro hb
  fin_cases j
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · exact Balance00Column09.balance
  · exact Balance00Column10.balance
  · exact Balance00Column11.balance
  · exact Balance00Column12.balance
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Row00
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Row00.actual_row
