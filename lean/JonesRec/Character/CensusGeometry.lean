import JonesRec.Character.CensusEntry
import JonesRec.Character.RileyDegree
import JonesRec.Character.RileyIrreducible

/-!
# What a census row says over the complex numbers

These are counts of distinct parabolic parameters. They are not counts of
irreducible components of a full character variety.
-/

namespace JonesRec.Character.Riley.CensusEntry

open Polynomial

noncomputable def parameters (c : CensusEntry) :=
  (c.phi.map (Int.castRingHom ℚ)).rootSet ℂ

noncomputable instance (c : CensusEntry) : Fintype c.parameters := by
  unfold parameters
  infer_instance

theorem parameters_card (c : CensusEntry) :
    Fintype.card c.parameters = (c.p-1)/2 := by
  have hs : (c.phi.map (Int.castRingHom ℚ)).Separable :=
    PerfectField.separable_iff_squarefree.mpr c.squarefree
  change Fintype.card ((c.phi.map (Int.castRingHom ℚ)).rootSet ℂ) = _
  rw [Polynomial.card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)]
  rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective), c.degree]

theorem parameter_is_root (c : CensusEntry) (z : c.parameters) :
    (polynomial c.p c.q).eval₂ (Int.castRingHom ℂ) z.val = 0 := by
  have hz := (Polynomial.mem_rootSet.mp z.property).2
  rw [c.polynomial_eq]
  have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
    ext n
    simp
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_map, hc] using hz

/-- The counted parameters give actual representations of the saved presentation. -/
noncomputable def representation (c : CensusEntry) (z : c.parameters) :
    Presentations.SchubertGroup c.p c.q →* SL2 ℂ :=
  rootRepresentation z.val c.valid (c.parameter_is_root z)

/-- Simultaneous conjugation of the marked meridians identifies no two parameters. -/
theorem parameters_eq_of_conjugate (c : CensusEntry) (z w : c.parameters)
    (A : (Mat ℂ)ˣ)
    (hx : (A : Mat ℂ) * upper 1 * (↑A⁻¹ : Mat ℂ) = upper 1)
    (hy : (A : Mat ℂ) * lower z.val 1 * (↑A⁻¹ : Mat ℂ) = lower w.val 1) : z = w := by
  apply Subtype.ext
  exact parameter_eq_of_conjugate z.val w.val A hx hy

end JonesRec.Character.Riley.CensusEntry

#print axioms JonesRec.Character.Riley.CensusEntry.parameters_card

#print axioms JonesRec.Character.Riley.CensusEntry.representation
#print axioms JonesRec.Character.Riley.CensusEntry.parameters_eq_of_conjugate
