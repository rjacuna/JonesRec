import JonesRec.TL.Words
import JonesRec.TL.Match.NC

/-!
# The non-crossing matchings model of the Temperley–Lieb category (layer 1, model 2)

`matchCat δ : TLCat K`, for any field `K` and any `δ : K` (including `0`): `Hom n m` is the free `K`-module on the
non-crossing perfect matchings of `n` bottom and `m` top points (`NCDiag n m`, basis `diagBasis`); composition is
stacking, each closed loop contributing a factor `δ` (`matchCat_comp_single`, where `nloops` is the number of loops
created); the closure of a diagram is `δ ^ ncl p` (`matchCat_tr_single`, `ncl` = number of loops of the closure);
the loop value is `δ` (`matchCat_δ`).

Every basis diagram is exactly the image of a positional word, with coefficient `1` (`word_single`), so the
generators span every `Hom` (`gen_eq_top`), for every `δ`. The relations of `Cat.lean` are complete: `matchCat δ` is
the initial `TLCat` with loop value `δ`, with exactly one TL-functor to every `T` with `T.δ = δ` (`matchCat_initial`,
`TL/Complete.lean`). `partCat` in `DiagCat.lean` satisfies all the axioms as well; this does not contradict
completeness, which concerns the morphisms the generators reach, and in `partCat` those are spanned by the
non-crossing matchings (`reach_iff_nc`).

Files: `Match/Setoid.lean` (setoid algebra), `Match/Part.lean` (diagrams, stacking, loops, closure),
`Match/Gens.lean` (generators, local formulas, `wrP`), `Match/Relations.lean` (the relations), `Match/DiagCat.lean`
(the category of an admissible family), `Match/NC.lean` (non-crossing matchings).
-/

namespace JonesRec
namespace TLC
namespace Match

open Function

/-! ### The model -/
variable {K : Type*} [Field K]

/-- **Model 2: the non-crossing matchings model.** -/
noncomputable def matchCat (δ : K) : TLCat K := diagCat admissible_nc δ

/-- The diagrams: non-crossing perfect matchings of the `n + m` boundary points. -/
abbrev NCDiag (n m : ℕ) := Diag NC n m

theorem matchCat_hom (δ : K) (n m : ℕ) : (matchCat δ).Hom n m = (NCDiag n m →₀ K) := rfl

/-- The basis of diagrams. -/
noncomputable def diagBasis (δ : K) (n m : ℕ) : Module.Basis (NCDiag n m) K ((matchCat δ).Hom n m) :=
  Finsupp.basisSingleOne

theorem matchCat_comp_single (δ : K) {n m k : ℕ} (x : NCDiag m k) (y : NCDiag n m) :
    (matchCat δ).comp (Finsupp.single x (1 : K)) (Finsupp.single y 1) =
      Finsupp.single (dcomp admissible_nc x y) (δ ^ nloops x.1 y.1) := by
  show compD admissible_nc δ _ _ = _
  rw [compD_single, one_mul, one_mul]

theorem matchCat_tr_single (δ : K) {n : ℕ} (p : NCDiag n n) :
    (matchCat δ).tr n (Finsupp.single p 1) = δ ^ ncl p.1 := by
  show trD δ n _ = _
  rw [trD_single, one_mul]

theorem word_single_of_lf (δ : K) {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : LF n m p) (hS : NC n m p) :
    (matchCat δ).Word n m (Finsupp.single ⟨p, hS⟩ 1) := by
  induction hp with
  | id => exact TLCat.Word.id _
  | @cup n m i hi p hp ih =>
    have hq : NC n m p := hp.reach.isNC
    have e : (Finsupp.single (⟨comp (cupP m i) p, hS⟩ : NCDiag n (m + 2)) (1 : K)) =
        (matchCat δ).comp ((matchCat δ).cup m i) (Finsupp.single ⟨p, hq⟩ 1) := by
      show _ = compD admissible_nc δ (cupD admissible_nc m i) _
      rw [cupD_of_le admissible_nc m i hi, compD_single, nloops_cup m i hi]; simp; rfl
    rw [e]; exact TLCat.Word.cup i hi (ih hq)
  | @capB n m i hi p hp ih =>
    have hq : NC n m p := hp.reach.isNC
    have e : (Finsupp.single (⟨comp p (capP n i), hS⟩ : NCDiag (n + 2) m) (1 : K)) =
        (matchCat δ).comp (Finsupp.single ⟨p, hq⟩ 1) ((matchCat δ).cap n i) := by
      show _ = compD admissible_nc δ _ (capD admissible_nc n i)
      rw [capD_of_le admissible_nc n i hi, compD_single, nloops_capB n i hi]; simp; rfl
    have hc : (matchCat δ).Word (n + 2) n ((matchCat δ).cap n i) := by
      have := TLCat.Word.cap (T := matchCat δ) i hi (TLCat.Word.id (n + 2))
      rwa [(matchCat δ).comp_id] at this
    rw [e]; exact TLCat.Word.comp' _ (ih hq) hc

/-- Every basis diagram is (exactly) the image of a positional word. -/
theorem word_single (δ : K) {n m : ℕ} (d : NCDiag n m) : (matchCat δ).Word n m (Finsupp.single d 1) :=
  word_single_of_lf δ (IsNC.lf _ n m rfl d.1 d.2) d.2

theorem gen_eq_top (δ : K) (n m : ℕ) : (matchCat δ).Gen n m = ⊤ := by
  rw [eq_top_iff, ← (diagBasis δ n m).span_eq, Submodule.span_le]
  rintro _ ⟨d, rfl⟩
  simp only [diagBasis]
  exact Submodule.subset_span (word_single δ d)

/-- The loop value. -/
theorem matchCat_δ (δ : K) : (matchCat δ).δ = δ := rfl

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.Match.matchCat
#print axioms JonesRec.TLC.Match.word_single
#print axioms JonesRec.TLC.Match.gen_eq_top
