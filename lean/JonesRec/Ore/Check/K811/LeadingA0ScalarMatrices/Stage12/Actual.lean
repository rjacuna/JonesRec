import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row00
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row01
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row02
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row03
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row04
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row05
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row06
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row07
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row08
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row09
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row10
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row11
import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Row12
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Actual
open Polynomial JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
abbrev bound := Data.bound
abbrev scalar := Data.scalar
theorem actual_matrix (i j : Fin 13) :
    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) 12) i j) (C (scalar i j)) := by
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
theorem final_division (i j : Fin 13) : Source.pi ^ 6 ∣
    (Phi0 Source.rb 13 (2 : ℚ) 12) i j := by
  have hb : ∀ i j : Fin 13, 6 ≤ bound i j + 1 := by decide +kernel
  have hz : ∀ i j : Fin 13, scalar i j = 0 := by decide +kernel
  exact capped_final (actual_matrix i j) (hb i j) (by rw [hz i j, C_0]; simp)
open JonesRec.Ore.Sys
theorem actual_orbit_window_division (i j : Fin 13) :
    ptPoly (2 : ℚ) (canOf K811N.orbsA JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbitIndex)
      (aOf K811N.orbsA JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbitIndex) ^
      (∑ t ∈ Finset.range (wOf K811N.orbsA JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbitIndex),
        onOf K811N.orbsA JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbitIndex t) ∣
    Phi0 Source.rb 13 (2 : ℚ) (wOf K811N.orbsA JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbitIndex) i j := by
  rw [JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbit_power, JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding.orbit_w, ← JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding]
  exact final_division i j
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Actual
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Actual.actual_matrix
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Actual.final_division
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage12.Actual.actual_orbit_window_division
