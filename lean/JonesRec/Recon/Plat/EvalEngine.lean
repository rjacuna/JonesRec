import JonesRec.Recon.Plat.Specialise
import JonesRec.Recon.Plat.Integrality

/-!
# The plat engine is the evaluation of one integral Laurent polynomial, for every plat knot

`Recon/Plat/Specialise.lean` transfers an identity at the transcendental point `X` of `RatFunc K` to every point `A`
where the plat engine's own denominators are nonzero (`jonesP_eq_eval_of_klJonesP`), and
`Recon/Plat/Integrality.lean` supplies the identity at `X` for every plat knot: the Kauffman–Lins value `klJonesP` is
the evaluation of `jonesPolyP P n ∈ ℤ[A, A⁻¹]` (`klJonesP_eq_eval`).  This file puts the two together.

**Headlines** (namespace `JonesRec.Recon`).  Throughout, `P` is a plat on `2b` strands with any non-crossing cup and
cap pairings closing to a knot (`IsPlatKnot P`), `n` the colour, and `A ≠ 0` a point of a field `K` with
`EngineGenericP A P.b n`, that is `[j]_A ≠ 0` for `1 ≤ j ≤ platGenOrder P.b n = bn + 1`.
* `jonesP_eq_eval_engine`: `EngineP.jones A P n = eval₂ (Int.castRingHom K) A (jonesPolyP P n)`.
  `jonesP_zmod_engine` is the case `K = ZMod p`.
* `jonesP_ofBraid_engine`: for a knot word `w` on `k + 1` strands, the plat statement on the nested plat
  `Plat.ofBraid (k + 1) w` gives the conclusion of `jonesM_eq_eval_engine` again (through `jonesPolyP_ofBraid`), so
  the plat route and the Markov route certify the same polynomial.  `eval_jonesPolyP_ofBraid` is the identity of the
  two evaluations.

**Normalisation.**  Nothing is renormalised.  `EngineP.jones` divides the closure by `[N]` with the framing
`A^{−wr n(n+2)}` and the sign `(−1)^{n(wr+1)}`, `wr = platWrithe P`; `jonesP_eq_klJonesP_match` (used inside
`jonesP_eq_eval_of_klJonesP`) identifies it with `klJonesP` in the matchings model `matchCat δ`,
`δ = −(A² + A⁻²)`, and `jonesPolyP` carries the same framing `μ_n^{−wr}` with the same plat writhe (`frameZP`).
`klJonesP_eq_eval` is applied at `A = X ∈ RatFunc K`, where every `[j]` is nonzero (`qint_X_ne`).

**Sources.**  From this project only: `jonesP_eq_eval_of_klJonesP`, `jonesM_eq_eval_engine`
(`Recon/Plat/Specialise.lean`), `klJonesP_eq_eval`, `jonesPolyP`, `jonesPolyP_ofBraid`
(`Recon/Plat/Integrality.lean`), `qint_X_ne` (`Recon/Specialise.lean`), `EngineP.jones`, `EngineGenericP`
(`Engine/Plat/Algorithm.lean`), `IsPlatKnot`, `Plat.ofBraid`, `isPlatKnot_ofBraid` (`Engine/Plat/Data.lean`).

**What this does not claim.**  That the Python plat engines (`plat_closure_fast`, `plat_closure_general` and its
sparse form) compute `EngineP.jones` is checked by tests, not proved.  Links (`platComponents P ≠ 1`) are not
covered: `klJonesP_eq_eval` is stated for knots.
-/

namespace JonesRec.Recon
open LaurentPolynomial JonesRec.TLC JonesRec.Engine.Plat Specialise

variable {K : Type*} [Field K]

/-- **The plat engine computes the coloured Jones polynomial of a plat knot, wherever its own denominators are
nonzero.**  For a plat knot `P` on `2b` strands (any non-crossing cup and cap pairings) and every `A ≠ 0` of every
field with `[1], …, [bn + 1] ≠ 0`, the engine is the evaluation of `jonesPolyP P n` at `A`. -/
theorem jonesP_eq_eval_engine (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ) (A : K) (hA : A ≠ 0)
    (hq : EngineGenericP A P.b n) :
    EngineP.jones A P n = eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyP P n) :=
  jonesP_eq_eval_of_klJonesP P hP.1 n _
    (klJonesP_eq_eval P hP n (XX : RatFunc K) RatFunc.X_ne_zero fun j hj _ => qint_X_ne j hj) A hA hq

/-- `jonesP_eq_eval_engine` over `GF(p)`. -/
theorem jonesP_zmod_engine (p : ℕ) [Fact p.Prime] (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ) (g : ZMod p)
    (hg : g ≠ 0) (hq : EngineGenericP g P.b n) :
    EngineP.jones g P n = eval₂ (Int.castRingHom (ZMod p)) (Units.mk0 g hg) (jonesPolyP P n) :=
  jonesP_eq_eval_engine P hP n g hg hq

/-- The plat polynomial of the nested plat of a knot word and the Markov polynomial have the same evaluation at
every unit (`jonesPolyP_ofBraid`). -/
theorem eval_jonesPolyP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (A : K)
    (hA : A ≠ 0) :
    eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyP (ofBraid (k + 1) w) n) =
      eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyM k w n) := by
  rw [jonesPolyP_ofBraid k w hv hw n]

/-- **The plat route and the Markov route agree.**  For a knot word `w` on `k + 1` strands, the plat theorem
`jonesP_eq_eval_engine` on the nested plat `Plat.ofBraid (k + 1) w`, with `jonesPolyP_ofBraid`, gives the
conclusion of `jonesM_eq_eval_engine` under the same hypothesis `EngineGenericP A (k + 1) n`. -/
theorem jonesP_ofBraid_engine (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (A : K)
    (hA : A ≠ 0) (hq : EngineGenericP A (k + 1) n) :
    EngineP.jones A (ofBraid (k + 1) w) n = eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyM k w n) := by
  have hb : (ofBraid (k + 1) w).b = k + 1 := rfl
  rw [jonesP_eq_eval_engine _ (isPlatKnot_ofBraid k w hv hw) n A hA (hb ▸ hq),
    eval_jonesPolyP_ofBraid k w hv hw n A hA]

end JonesRec.Recon

#print axioms JonesRec.Recon.jonesP_eq_eval_engine
#print axioms JonesRec.Recon.jonesP_zmod_engine
#print axioms JonesRec.Recon.eval_jonesPolyP_ofBraid
#print axioms JonesRec.Recon.jonesP_ofBraid_engine
