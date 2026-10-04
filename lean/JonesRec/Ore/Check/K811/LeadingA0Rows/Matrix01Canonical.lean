import JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01
import Mathlib.Tactic.FinCases
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column00
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column01
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column02
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column03
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column04
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column05
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column06
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column07
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column08
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column09
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column10
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column11
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column12
import JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column13
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Canonical
open Polynomial JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
def sourceValue (t : ℕ) : ℚ :=
  if t = 0 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column00.value else
  if t = 1 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column01.value else
  if t = 2 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column02.value else
  if t = 3 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column03.value else
  if t = 4 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column04.value else
  if t = 5 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column05.value else
  if t = 6 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column06.value else
  if t = 7 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column07.value else
  if t = 8 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column08.value else
  if t = 9 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column09.value else
  if t = 10 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column10.value else
  if t = 11 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column11.value else
  if t = 12 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column12.value else
  if t = 13 then JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column13.value else
  0
theorem source_value (t : Fin 14) : Matrix01.sourceLead t.val = C (sourceValue t.val) := by
  fin_cases t
  · simpa [Matrix01.sourceLead, sourceValue, Source.residue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column00.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column01.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column02.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column03.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column04.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column05.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column06.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column07.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column08.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column09.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column10.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column11.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column12.actual_residue
  · simpa [Matrix01.sourceLead, sourceValue] using JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step00Column13.actual_residue
noncomputable def canonical (i j : Fin 13) : ℚ[X] :=
  if j.val + 1 < 13 then (if i.val = j.val + 1 then C (sourceValue 13) else 0)
  else -C (sourceValue i.val)
theorem raw_leading (i j : Fin 13) : Matrix01.leading i j = Matrix01.companionLead i j := by
  have hb : ∀ i j : Fin 13, Matrix01.bound i j = Matrix01.sourceBound i j := by decide +kernel
  rw [Matrix01.leading, Finset.sum_eq_single i]
  · simp [Matrix00.bound, Matrix00.leading, hb]
  · intro t _ hti
    simp [Matrix00.leading, Ne.symm hti]
  · simp
theorem canonical_leading (i j : Fin 13) : Matrix01.leading i j = canonical i j := by
  rw [raw_leading]
  have hn := source_value (13 : Fin 14)
  have hi := source_value (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 14)
  simp only [Matrix01.companionLead, canonical]
  split_ifs <;> simp_all
theorem actual_matrix (i j : Fin 13) :
    Capped Source.pi 6 (Matrix01.bound i j) ((Phi0 Source.rb 13 (2 : ℚ) 1) i j) (canonical i j) := by
  rw [← canonical_leading]
  exact Matrix01.actual_matrix i j
end JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Canonical
#print axioms JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Canonical.source_value
#print axioms JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Canonical.canonical_leading
#print axioms JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Canonical.actual_matrix
