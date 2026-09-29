import JonesRec.TL.Fun
import JonesRec.TL.Match
import JonesRec.TL.Complete.Ev
import JonesRec.TL.Complete.Lift
import JonesRec.TL.Complete.Expr
import JonesRec.TL.Complete.Dagger

/-!
# Completeness of the Temperley–Lieb presentation

The relations of `Cat.lean` are complete: the non-crossing matchings model `matchCat δ` (`TL/Match.lean`) is the
**initial** `TLCat` with loop value `δ`, for every field `K` and every `δ : K`, `0` and roots of unity included.

* `matchCat_initial`: for every `T` with `T.δ = δ` there is exactly one TL-functor `matchCat δ → T` (`lift`,
  `lift_unique`, `funUnique`); `nonempty_fun_iff`: there is one iff `T.δ = δ` (`TLFun.δ_eq`).
* `map_tr`: every such functor keeps the closure, so `tr` is determined and is not functor data;
  `TLCat.trace_eq_on_gen`: on generated morphisms of any `TLCat` the closure is the unique cyclic family of
  functionals with `τ (wr x) = δ τ x` and `τ 0 (id 0) = 1` (so `tr_wr_e` is redundant there).
* `eval_eq_iff`, `tr_eval_eq`, `tr_eval_eq_iff`: an identity, or a closure identity, between expressions in the
  generators holds in every `TLCat` with loop value `δ` iff it holds in `matchCat δ`.
* `map_dagger`, `lift_dagger`: the functor intertwines the mirror of diagrams with any dagger of the target.

The proof (`TL/Complete/Ev.lean`) evaluates loop-free derivations of diagrams and shows, by a diamond lemma, that the
value does not depend on the derivation (`Ev.unique`); a cap on top of an evaluated diagram is a power of `δ` times an
evaluated diagram (`Ev.cap_top`), hence so is the stacking of two (`Ev.stack`), which is the composition law of
`matchCat δ`. No normal form is chosen, and no relation beyond those of `Cat.lean` is needed.

Initiality says nothing about injectivity: the functor maps `matchCat δ` onto the generated part of `T`, and whether
it is faithful depends on the model.

**Files.** `TL/Complete/Ev.lean` (derivations, coherence, stacking), `TL/Complete/Lift.lean` (the functor,
uniqueness, the closure), `TL/Complete/Expr.lean` (the equational form), `TL/Complete/Dagger.lean` (the dagger).
-/

#print axioms JonesRec.TLC.Match.Ev.unique
#print axioms JonesRec.TLC.Match.Ev.cap_top
#print axioms JonesRec.TLC.Match.Ev.stack
#print axioms JonesRec.TLC.Match.Ev.wr
#print axioms JonesRec.TLC.Match.lift
#print axioms JonesRec.TLC.Match.lift_unique
#print axioms JonesRec.TLC.Match.matchCat_initial
#print axioms JonesRec.TLC.Match.nonempty_fun_iff
#print axioms JonesRec.TLC.Match.map_tr
#print axioms JonesRec.TLC.TLCat.trace_eq_on_gen
#print axioms JonesRec.TLC.Match.eval_eq_iff
#print axioms JonesRec.TLC.Match.tr_eval_eq
#print axioms JonesRec.TLC.Match.tr_eval_eq_iff
#print axioms JonesRec.TLC.Match.lift_dagger
