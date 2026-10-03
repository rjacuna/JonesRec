import JonesRec.TL.KLJonesP
import JonesRec.Holonomic.PlatSymbolic
import JonesRec.Ore.Check.Ann.PlatSources
import JonesRec.Skein.K811BoundaryWord

/-! Exact source provenance and normalization for the stored 8_11 four-plat.
This uses the existing all-plat TL theorem. Identifying the cut cup-loop
vacuum with this closed four-plat remains a distinct geometric binding. -/
namespace JonesRec.Skein
open JonesRec.TLC JonesRec.Holonomic
universe u

theorem p811_word_binding : Ore.Check.PlatSources.p811.word = K811BoundaryWord.word := rfl

theorem p811_oriented_writhe : Engine.Plat.platWrithe Ore.Check.PlatSources.p811 = 4 := by
  decide

/-- The actual symbolic Jones sequence is the framing-corrected categorical
four-plat invariant, at every color. All formal q-integer guards are proved. -/
theorem formal_jones_eq_actual_p811 (T : TLCat.{u} (RatFunc ℚ)) (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) +
      (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))) (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      T.klJonesP RatFunc.X n Ore.Check.PlatSources.p811 := by
  classical
  rw [← PlatSymbolic.source_eq _ Ore.Check.PlatSources.p811_knot,
    Ore.PlatSource.jonesSum_eq _ _ (by decide)]
  apply T.jonesP_eq_klJonesP_of_qint D RatFunc.X RatFunc.X_ne_zero hδ _
    Ore.Check.PlatSources.p811_knot.1 n
  intro k hk _
  exact Recon.Specialise.qint_X_ne k hk

/-- The oriented plat writhe is four, independently of the signed braid
letter sum two. The exact quantum-dimension divisor is retained. -/
theorem formal_jones_actual_p811_normalized (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) +
      (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))) (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      ((-1) ^ n * (RatFunc.X : RatFunc ℚ) ^ (n ^ 2 + 2 * n)) ^ (-4 : ℤ) *
        T.platBracket RatFunc.X n Ore.Check.PlatSources.p811 / JW.Δ T.δ n := by
  rw [formal_jones_eq_actual_p811 T D hδ n]
  unfold TLCat.klJonesP
  rw [p811_oriented_writhe]

#print axioms formal_jones_eq_actual_p811
#print axioms formal_jones_actual_p811_normalized
end JonesRec.Skein
