import JonesRec.TL.Complete.Lift

/-!
# Completeness, part 3: the equational form

An `Expr K n m` is a formal expression in the positional generators: identities, cups and caps at positions
`i ≤ n` (the range `Cat.lean` constrains), composition, `wr`, sums and scalar multiples. It evaluates in every
`TLCat` (`Expr.eval`), and every TL-functor carries the evaluation in its source to the one in its target
(`map_eval`).

* **Equational completeness** (`eval_eq_iff`): an identity between two expressions holds in every `TLCat` with loop
  value `δ` iff it holds in `matchCat δ`. One direction is the instance `T = matchCat δ`; the other applies `lift`
  (`TL/Complete/Lift.lean`). The first direction quantifies over the categories of `matchCat δ`'s universe, so the
  statement takes `K : Type u` and `TLCat.{u} K`; `eval_eq_of_match` is the second direction, in every universe.
* **Closures** (`tr_eval_eq`): the closure of an expression in `T` is its closure in `matchCat δ`, because `lift`
  keeps `tr` (`map_tr`); hence `tr_eval_eq_iff`.

So the relations of `Cat.lean` decide every identity, and every closure, of expressions in the generators.

**Sources.** From this project: `TLCat` (`TL/Cat.lean`), `TLFun` (`TL/Fun.lean`), `matchCat` (`TL/Match.lean`),
`lift`, `map_tr` (`TL/Complete/Lift.lean`).
-/

namespace JonesRec.TLC.Match

universe u v w

/-- Expressions in the positional generators. -/
inductive Expr (K : Type*) : ℕ → ℕ → Type _
  | id (n : ℕ) : Expr K n n
  | cup (n i : ℕ) (hi : i ≤ n) : Expr K n (n + 2)
  | cap (n i : ℕ) (hi : i ≤ n) : Expr K (n + 2) n
  | comp {n m k : ℕ} : Expr K m k → Expr K n m → Expr K n k
  | wr {n m : ℕ} : Expr K n m → Expr K (n + 1) (m + 1)
  | add {n m : ℕ} : Expr K n m → Expr K n m → Expr K n m
  | smul {n m : ℕ} (c : K) : Expr K n m → Expr K n m

section eval
variable {K : Type*} [Field K]

/-- The value of an expression in a `TLCat`. -/
def Expr.eval (T : TLCat.{v} K) : ∀ {n m : ℕ}, Expr K n m → T.Hom n m
  | _, _, .id n => T.id n
  | _, _, .cup n i _ => T.cup n i
  | _, _, .cap n i _ => T.cap n i
  | _, _, .comp e f => T.comp (e.eval T) (f.eval T)
  | _, _, .wr e => T.wr (e.eval T)
  | _, _, .add e f => e.eval T + f.eval T
  | _, _, .smul c e => c • e.eval T

/-- A TL-functor carries the value of an expression to its value. -/
theorem map_eval {S : TLCat.{v} K} {T : TLCat.{w} K} (Φ : TLFun S T) : ∀ {n m : ℕ} (e : Expr K n m),
    Φ.F n m (e.eval S) = e.eval T
  | _, _, .id n => Φ.map_id n
  | _, _, .cup n i hi => Φ.map_cup n i hi
  | _, _, .cap n i hi => Φ.map_cap n i hi
  | _, _, .comp e f => by simp only [Expr.eval]; rw [Φ.map_comp, map_eval Φ e, map_eval Φ f]
  | _, _, .wr e => by simp only [Expr.eval]; rw [Φ.map_wr, map_eval Φ e]
  | _, _, .add e f => by simp only [Expr.eval]; rw [map_add, map_eval Φ e, map_eval Φ f]
  | _, _, .smul c e => by simp only [Expr.eval]; rw [map_smul, map_eval Φ e]

/-- An identity that holds in `matchCat δ` holds in every `TLCat` with loop value `δ`, in any universe. -/
theorem eval_eq_of_match {δ : K} {n m : ℕ} {e f : Expr K n m} (h : e.eval (matchCat δ) = f.eval (matchCat δ))
    (T : TLCat.{v} K) (hT : T.δ = δ) : e.eval T = f.eval T := by
  rw [← map_eval (lift hT) e, ← map_eval (lift hT) f, h]

/-- **Closures**: the closure of an expression in any `TLCat` with loop value `δ` is its closure in
`matchCat δ`. -/
theorem tr_eval_eq {δ : K} (T : TLCat.{v} K) (hT : T.δ = δ) {n : ℕ} (e : Expr K n n) :
    T.tr n (e.eval T) = (matchCat δ).tr n (e.eval (matchCat δ)) := by
  rw [← map_eval (lift hT) e, map_tr]

end eval

section complete
variable {K : Type u} [Field K]

/-- **Equational completeness**: an identity between expressions holds in every `TLCat` with loop value `δ` iff it
holds in `matchCat δ`. -/
theorem eval_eq_iff (δ : K) {n m : ℕ} (e f : Expr K n m) :
    (∀ T : TLCat.{u} K, T.δ = δ → e.eval T = f.eval T) ↔ e.eval (matchCat δ) = f.eval (matchCat δ) :=
  ⟨fun h => h _ rfl, fun h T hT => eval_eq_of_match h T hT⟩

/-- The same for closures. -/
theorem tr_eval_eq_iff (δ : K) {n : ℕ} (e f : Expr K n n) :
    (∀ T : TLCat.{u} K, T.δ = δ → T.tr n (e.eval T) = T.tr n (f.eval T)) ↔
      (matchCat δ).tr n (e.eval (matchCat δ)) = (matchCat δ).tr n (f.eval (matchCat δ)) :=
  ⟨fun h => h _ rfl, fun h T hT => by rw [tr_eval_eq T hT, tr_eval_eq T hT, h]⟩

end complete

end JonesRec.TLC.Match
