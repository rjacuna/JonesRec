import JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Canonical
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Scalar
open Polynomial JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
abbrev bound := Matrix01.bound

def scalar (i j : Fin 13) : ℚ :=
  if j.val + 1 < 13 then (if i.val = j.val + 1 then Matrix01Canonical.sourceValue 13 else 0)
  else -Matrix01Canonical.sourceValue i.val

theorem canonical_is_scalar (i j : Fin 13) : Matrix01Canonical.canonical i j = C (scalar i j) := by
  unfold Matrix01Canonical.canonical scalar
  split_ifs <;> simp only [C_0, C_neg]

theorem actual_matrix (i j : Fin 13) :
    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) 1) i j) (C (scalar i j)) := by
  rw [← canonical_is_scalar]
  exact Matrix01Canonical.actual_matrix i j
end JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Scalar
#print axioms JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Scalar.actual_matrix
