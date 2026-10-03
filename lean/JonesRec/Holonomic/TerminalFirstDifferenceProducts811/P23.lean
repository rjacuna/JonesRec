import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.O25
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N27
import JonesRec.Holonomic.TerminalFirstShiftBinding811.Denominators
import JonesRec.Holonomic.TerminalFirstBindings811
import JonesRec.Holonomic.TerminalFirstDeltaBinding811.Denominators

namespace JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P23
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open FactorData
theorem product_binding (v N X : K) (h : Regular v N X) :
    -(originalValue v N X 25)=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value27 v N X := by
  have f0 : factorValue v N X 0 ≠ 0 := h.nonzero 0 (by decide)
  have f1 : factorValue v N X 1 ≠ 0 := h.nonzero 1 (by decide)
  have f2 : factorValue v N X 2 ≠ 0 := h.nonzero 2 (by decide)
  have f3 : factorValue v N X 3 ≠ 0 := h.nonzero 3 (by decide)
  have f4 : factorValue v N X 4 ≠ 0 := h.nonzero 4 (by decide)
  have f5 : factorValue v N X 5 ≠ 0 := h.nonzero 5 (by decide)
  have f6 : factorValue v N X 6 ≠ 0 := h.nonzero 6 (by decide)
  have f7 : factorValue v N X 7 ≠ 0 := h.nonzero 7 (by decide)
  have f8 : factorValue v N X 8 ≠ 0 := h.nonzero 8 (by decide)
  have f9 : factorValue v N X 9 ≠ 0 := h.nonzero 9 (by decide)
  have f10 : factorValue v N X 10 ≠ 0 := h.nonzero 10 (by decide)
  have f11 : factorValue v N X 11 ≠ 0 := h.nonzero 11 (by decide)
  have f12 : factorValue v N X 12 ≠ 0 := h.nonzero 12 (by decide)
  have f13 : factorValue v N X 13 ≠ 0 := h.nonzero 13 (by decide)
  have f15 : factorValue v N X 15 ≠ 0 := h.nonzero 15 (by decide)
  have f16 : factorValue v N X 16 ≠ 0 := h.nonzero 16 (by decide)
  have f17 : factorValue v N X 17 ≠ 0 := h.nonzero 17 (by decide)
  have f18 : factorValue v N X 18 ≠ 0 := h.nonzero 18 (by decide)
  have f19 : factorValue v N X 19 ≠ 0 := h.nonzero 19 (by decide)
  change -((eval ![v,N,X] originalNumerator25/eval ![v,N,X] originalDenominator25))=(eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator27/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator27)
  rw [O25.numerator_binding,TerminalFirstShiftBinding811.Denominators.binding25,N27.numerator_binding,N27.denominator_binding]
  simp only [oldNumeratorProduct25,denominatorProduct25,newNumeratorProduct27,JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct27]
  all_goals field_simp (discharger := first
    | field_simp_discharge
    | exact f0
    | exact f1
    | exact f2
    | exact f3
    | exact f4
    | exact f5
    | exact f6
    | exact f7
    | exact f8
    | exact f9
    | exact f10
    | exact f11
    | exact f12
    | exact f13
    | exact f15
    | exact f16
    | exact f17
    | exact f18
    | exact f19
  )
  all_goals ring
#print axioms product_binding
end
end JonesRec.Holonomic.TerminalFirstDifferenceProducts811.P23
