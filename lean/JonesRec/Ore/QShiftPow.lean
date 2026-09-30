import JonesRec.Ore.QShift

/-!
# Iterates of the q-shift, and a twist of finite order

On `QRat K q` (`JonesRec/Ore/QShift.lean`) the action is `ofAdd n • c = c(qⁿ x)`.  On polynomials this is
`p ↦ p(qⁿ x)` (`QRat.smul_ofRat_algebraMap`), and when `q^d = 1` the `d`-th iterate is the identity
(`QRat.smul_eq_self_of_pow_eq_one`).  Over `𝔽_p(x)` with `ḡ^d = 1` this is the finite order of the twist that makes
`E^d` central (the d-curvature, `JonesRec/Ore/DCurv.lean`, `JonesRec/Ore/DCurvGlue.lean`).

**Headlines** (namespace `JonesRec.Ore`).
* `qShift_iterate_algebraMap`: `(qShift K q)^[n] p = p(qⁿ x)` for `p ∈ K[x]`, `q ≠ 0`.
* `QRat.smul_ofRat_algebraMap`: the same for the action on `QRat K q`.
* `QRat.smul_eq_self_of_pow_eq_one`: **`q^d = 1 → ofAdd d • c = c`** for every `c ∈ QRat K q`.
* `ιQ q : K[x] →+* QRat K q`, the polynomials inside the coefficient field (injective, `ιQ_injective`), and
  `smul_ιQ`: `ofAdd n • ιQ q p = ιQ q (p(qⁿ x))`.
-/

namespace JonesRec.Ore

open Polynomial Multiplicative

variable {K : Type*} [Field K]

/-- `n` q-shifts of a polynomial: `p(x) ↦ p(qⁿ x)`. -/
theorem qShift_iterate_algebraMap {q : K} (hq : q ≠ 0) (n : ℕ) (p : K[X]) :
    (qShift K q)^[n] (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (Polynomial.C (q ^ n) * Polynomial.X)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, qShift_algebraMap hq, comp_assoc, mul_comp, C_comp, X_comp,
      ← mul_assoc, ← Polynomial.C_mul, ← pow_succ]

namespace QRat

/-- `ofAdd n` acts on a polynomial by `p(x) ↦ p(qⁿ x)`. -/
theorem smul_ofRat_algebraMap {q : K} (hq : q ≠ 0) (n : ℕ) (p : K[X]) :
    (ofAdd n • ofRat q (algebraMap K[X] (RatFunc K) p) : QRat K q) =
      ofRat q (algebraMap K[X] (RatFunc K) (p.comp (Polynomial.C (q ^ n) * Polynomial.X))) := by
  rw [smul_ofRat, qShift_iterate_algebraMap hq]

/-- **A twist of finite order**: if `q^d = 1`, then `ofAdd d` acts trivially on `QRat K q`. -/
theorem smul_eq_self_of_pow_eq_one {q : K} {d : ℕ} (hd : q ^ d = 1) (c : QRat K q) :
    (ofAdd d • c : QRat K q) = c := by
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · rw [ofAdd_zero, one_smul]
  have hq : q ≠ 0 := by
    rintro rfl
    rw [zero_pow hpos.ne'] at hd
    exact zero_ne_one hd
  obtain ⟨c, rfl⟩ := (ofRat q).surjective c
  have hpoly : ∀ p : K[X], (ofAdd d • ofRat q (algebraMap K[X] (RatFunc K) p) : QRat K q) =
      ofRat q (algebraMap K[X] (RatFunc K) p) := fun p => by
    rw [smul_ofRat_algebraMap hq, hd, Polynomial.C_1, one_mul, comp_X]
  rw [← RatFunc.num_div_denom c, map_div₀ (ofRat q), smul_def, map_div₀, ← smul_def, ← smul_def, hpoly,
    hpoly]

end QRat

/-- `K[x] → QRat K q`: the polynomials inside the coefficient field of `QWeyl K q`. -/
noncomputable def ιQ (q : K) : K[X] →+* QRat K q :=
  (QRat.ofRat q).toRingHom.comp (algebraMap K[X] (RatFunc K))

lemma ιQ_apply (q : K) (p : K[X]) : ιQ q p = QRat.ofRat q (algebraMap K[X] (RatFunc K) p) := rfl

lemma ιQ_injective (q : K) : Function.Injective (ιQ q) :=
  (QRat.ofRat q).injective.comp (RatFunc.algebraMap_injective K)

lemma ιQ_ne_zero {q : K} {p : K[X]} (hp : p ≠ 0) : ιQ q p ≠ 0 := (map_ne_zero_iff _ (ιQ_injective q)).2 hp

/-- The action on polynomials: `ofAdd n • p(x) = p(qⁿ x)`. -/
theorem smul_ιQ {q : K} (hq : q ≠ 0) (n : ℕ) (p : K[X]) :
    (ofAdd n • ιQ q p : QRat K q) = ιQ q (p.comp (Polynomial.C (q ^ n) * Polynomial.X)) :=
  QRat.smul_ofRat_algebraMap hq n p

end JonesRec.Ore
