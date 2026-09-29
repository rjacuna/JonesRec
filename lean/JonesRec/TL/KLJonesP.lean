import JonesRec.TL.Plat.Glue
import JonesRec.TL.KLJonesModels

/-!
# The plat engine computes the Kauffman–Lins coloured Jones invariant, for any number of strands

**The statement a reader sees.**  For every Temperley–Lieb category `T` with a dagger and loop value `−(A² + A⁻²)`,
every plat `P` on `2b` strands (`IsPlat P`: `b ≥ 1`, letters `±1, …, ±(2b − 1)`, non-crossing perfect pairings at the
bottom and the top; `Engine/Plat/Data.lean`) and every colour `n`, where `[1], …, [2bn + 2] ≠ 0`,
`EngineP.jones A P n` equals
`klJonesP A n P = ((−1)^n A^{n²+2n})^{−wr} · ⟨the n-cabled plat, f_n on each cable⟩ / Δ_n`, `wr` the plat writhe
(`TL/KLPlat.lean`).  For the Markov closure of a braid on `k + 1` strands (`Plat.ofBraid (k + 1) w`, the nested
pairings `(i, 2k + 3 − i)`, no extra crossings) the right side is `klJonesM A n k w` (`TL/KLJonesM.lean`), under
`[1], …, [2(k + 1)n + 2] ≠ 0`.

* `EngineP.jones_normalisation`: the engine's normalisation of `J(N)/[N]` (framing `A^{−wr n(n+2)}`, sign
  `(−1)^{n(wr+1)}`, division by `[n + 1]`) is the Kauffman–Lins one, `μ_n^{−wr} · closure / loop n`, as
  `Engine.jones_normalisation` is for the 3-strand engine.
* **`jonesP_eq_klJonesP_of_qint`**: from `closureP_eq_platBracket` (`TL/Plat/Glue.lean`) and `Δ_n = loop n`.
* **`jonesM_eq_klJonesM_of_qint`**: from `klJonesM_eq_closureP` (the nested-plat lemma of `TL/KLPlat.lean` through the
  engine identity) and `platWrithe_ofBraid` (the writhe of the nested plat is the exponent sum).  Only `Valid k w`
  is needed: the word may close to a link.
* **The two models** (as `TL/KLJonesModels.lean`): the non-crossing matchings model `Match.matchCat`
  (`jonesP_eq_klJonesP_match`, `jonesM_eq_klJonesM_match`) and the tensor model `Tensor.tensorCat`
  (`jonesP_eq_klJonesP_tensor`, `jonesM_eq_klJonesM_tensor`).
* **Three strands** (`jonesM_three_of_qint`): on a word in `σ₁^{±1}, σ₂^{±1}` the plat engine on the nested 6-plat
  equals the 3-strand `Engine.jones` wherever `[1], …, [30n + 8] ≠ 0` (both are the Kauffman–Lins invariant in the
  matchings model; `klJonesM_two`).

The genericity order `2bn + 2` is that of the categorical identity; the engine's own divisors reach only
`platGenOrder b n = bn + 1` (`Engine/Plat/Algorithm.lean`).  On three strands, `klJonesM_two` identifies
`klJonesM A n 2 w` with the 3-strand `klJones A n w` of `jones_eq_klJones_of_qint`.
-/

namespace JonesRec

namespace Engine.Plat.EngineP

variable {K : Type*} [Field K]

/-- **The engine's normalisation is the Kauffman–Lins one**: `EngineP.jones` is
`((−1)^n A^{n²+2n})^{−wr} · closure / loop n` with `wr` the plat writhe (if `[n + 1] = 0`, both sides are `x / 0`). -/
theorem jones_normalisation (A : K) (P : Plat) (n : ℕ) :
    jones A P n = ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) * closure A P n / Engine.loop A n := by
  unfold jones Engine.loop
  dsimp only
  generalize platWrithe P = wr
  have hpow : ((A ^ (n ^ 2 + 2 * n) : K)) ^ (-wr) = A ^ (-(wr * n * (n + 2))) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  have e1 : ((-1 : K) ^ n) ^ (-wr) = (-1) ^ ((n : ℤ) * -wr) := by
    rw [← zpow_natCast, ← zpow_mul]
  have e2 : ((-1 : K) ^ n) = (-1) ^ (n : ℤ) := (zpow_natCast _ _).symm
  rw [mul_zpow, hpow, e1, e2]
  rcases Int.even_or_odd (n : ℤ) with hn | hn <;> rcases Int.even_or_odd wr with hw | hw
  · rw [if_pos (Int.even_iff.mp (hn.mul_right _)), (hn.mul_right _).neg_one_zpow, hn.neg_one_zpow]
    ring
  · rw [if_pos (Int.even_iff.mp (hn.mul_right _)), (hn.mul_right _).neg_one_zpow, hn.neg_one_zpow]
    ring
  · have h3 : Odd ((n : ℤ) * (wr + 1)) := hn.mul hw.add_one
    rw [if_neg (by have := Int.odd_iff.mp h3; omega), (hw.neg.mul_left _).neg_one_zpow, hn.neg_one_zpow]
    ring
  · rw [if_pos (Int.even_iff.mp (hw.add_one.mul_left _)), (hn.mul hw.neg).neg_one_zpow, hn.neg_one_zpow]
    ring

end Engine.Plat.EngineP

namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open Engine.Plat

/-- **Headline, plats.**  For every Temperley–Lieb category `T` with a dagger and loop value `−(A² + A⁻²)`, every
plat `P` on `2b` strands and every colour `n`, where `[1], …, [2bn + 2] ≠ 0`, the plat engine computes the
Kauffman–Lins coloured Jones invariant of the plat: `EngineP.jones A P n = klJonesP A n P`. -/
theorem jonesP_eq_klJonesP_of_qint (D : Dagger T) (A : K) (hA : A ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (P : Engine.Plat) (hP : IsPlat P) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * P.b * n + 2 → Engine.qint A k ≠ 0) :
    EngineP.jones A P n = T.klJonesP A n P := by
  have h4 := h4_of_qint A (hq 1 le_rfl (by omega))
  rw [EngineP.jones_normalisation, klJonesP, T.closureP_eq_platBracket D A hA hδA P hP n hq,
    Δ_eq_loop' A hA h4 hδA]

/-- **Headline, Markov closures on any number of strands.**  For every Temperley–Lieb category `T` with a dagger and
loop value `−(A² + A⁻²)`, every word `w` on `k + 1` strands (`Valid k w`: letters `±1, …, ±k`) and every colour
`n`, where `[1], …, [2(k + 1)n + 2] ≠ 0`, the plat engine run on the nested plat of `w` computes the Kauffman–Lins
coloured Jones invariant of the Markov closure: `EngineP.jones A (Plat.ofBraid (k + 1) w) n = klJonesM A n k w`. -/
theorem jonesM_eq_klJonesM_of_qint (D : Dagger T) (A : K) (hA : A ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint A j ≠ 0) :
    EngineP.jones A (ofBraid (k + 1) w) n = T.klJonesM A n k w := by
  have h4 := h4_of_qint A (hq 1 le_rfl (by omega))
  rw [EngineP.jones_normalisation, platWrithe_ofBraid k w hv, EngineP.closure_ofBraid,
    T.klJonesM_eq_closureP D A hA hδA n k hq w hv, Δ_eq_loop' A hA h4 hδA]

end TLCat

/-! ### The two models -/

variable {K : Type*} [Field K]
open Engine.Plat

/-- **Plats, in the non-crossing matchings model.** -/
theorem jonesP_eq_klJonesP_match (A : K) (hA : A ≠ 0) (P : Engine.Plat) (hP : IsPlat P) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * P.b * n + 2 → Engine.qint A k ≠ 0) :
    EngineP.jones A P n = (Match.matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesP A n P :=
  (Match.matchCat _).jonesP_eq_klJonesP_of_qint (Match.matchDagger _) A hA rfl P hP n hq

/-- **Plats, in the tensor model.** -/
theorem jonesP_eq_klJonesP_tensor (A : K) (hA : A ≠ 0) (P : Engine.Plat) (hP : IsPlat P) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * P.b * n + 2 → Engine.qint A k ≠ 0) :
    EngineP.jones A P n = (Tensor.tensorCat A hA).klJonesP A n P :=
  (Tensor.tensorCat A hA).jonesP_eq_klJonesP_of_qint (Tensor.tensorDagger A hA) A hA
    (Tensor.tensorCat_δ A hA) P hP n hq

/-- **Markov closures on `k + 1` strands, in the non-crossing matchings model.** -/
theorem jonesM_eq_klJonesM_match (A : K) (hA : A ≠ 0) (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint A j ≠ 0) :
    EngineP.jones A (ofBraid (k + 1) w) n = (Match.matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesM A n k w :=
  (Match.matchCat _).jonesM_eq_klJonesM_of_qint (Match.matchDagger _) A hA rfl k w hv n hq

/-- **Markov closures on `k + 1` strands, in the tensor model.** -/
theorem jonesM_eq_klJonesM_tensor (A : K) (hA : A ≠ 0) (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint A j ≠ 0) :
    EngineP.jones A (ofBraid (k + 1) w) n = (Tensor.tensorCat A hA).klJonesM A n k w :=
  (Tensor.tensorCat A hA).jonesM_eq_klJonesM_of_qint (Tensor.tensorDagger A hA) A hA
    (Tensor.tensorCat_δ A hA) k w hv n hq

/-- **Three strands, both engines.**  For a word with letters `±1, ±2`, the plat engine on the nested 6-plat and the
3-strand engine agree wherever `[1], …, [30n + 8] ≠ 0`: both are the Kauffman–Lins invariant (in the matchings
model), `klJonesM_two` identifying the two definitions. -/
theorem jonesM_three_of_qint [DecidableEq K] (A : K) (hA : A ≠ 0) (w : List ℤ) (hv : Valid 2 w) (n : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ 30 * n + 8 → Engine.qint A j ≠ 0) :
    EngineP.jones A (ofBraid 3 w) n = Engine.jones A w n := by
  rw [jonesM_eq_klJonesM_match A hA 2 w hv n (fun j h1 h2 => hq j h1 (by omega)), TLCat.klJonesM_two _ A n w hv,
    jones_eq_klJones_match A hA n hq w]

end TLC
end JonesRec

#print axioms JonesRec.Engine.Plat.EngineP.jones_normalisation
#print axioms JonesRec.TLC.TLCat.jonesP_eq_klJonesP_of_qint
#print axioms JonesRec.TLC.TLCat.jonesM_eq_klJonesM_of_qint
#print axioms JonesRec.TLC.jonesP_eq_klJonesP_match
#print axioms JonesRec.TLC.jonesP_eq_klJonesP_tensor
#print axioms JonesRec.TLC.jonesM_eq_klJonesM_match
#print axioms JonesRec.TLC.jonesM_eq_klJonesM_tensor
#print axioms JonesRec.TLC.jonesM_three_of_qint
