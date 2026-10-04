import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row02
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem actual_row (j : Fin 13) :
    Capped Source.pi 6 (Data.bound 2 j) ((Phi0 Source.rb 13 (2 : ℚ) 12) 2 j) (C (Data.scalar 2 j)) := by
  apply Data.actual_entry 2 j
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
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
  · norm_num [Data.bound, Data.bounds] at hb
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row02
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row02.actual_row
