import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row00
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row01
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row02
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Row12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual
open Polynomial JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
abbrev bound := Data.bound
abbrev scalar := Data.scalar
theorem actual_matrix (i j : Fin 13) :
    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) 11) i j) (C (scalar i j)) := by
  fin_cases i
  · exact Row00.actual_row j
  · exact Row01.actual_row j
  · exact Row02.actual_row j
  · exact Row03.actual_row j
  · exact Row04.actual_row j
  · exact Row05.actual_row j
  · exact Row06.actual_row j
  · exact Row07.actual_row j
  · exact Row08.actual_row j
  · exact Row09.actual_row j
  · exact Row10.actual_row j
  · exact Row11.actual_row j
  · exact Row12.actual_row j
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Actual.actual_matrix
