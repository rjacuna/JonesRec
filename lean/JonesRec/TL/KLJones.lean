import JonesRec.TL.BraidRep
import JonesRec.TL.TreeClosure
import JonesRec.TL.TetEngineRec

/-!
# The engine computes the Kauffman–Lins coloured Jones polynomial (plan §3.9, F9)

**The statement a reader sees.** For every Temperley–Lieb category `T` with a dagger and loop value
`−(A²+A⁻²)`, where `[1], …, [30n+8] ≠ 0`, and every word `w` (letters `±1` act on cables 1–2, `±2` on
cables 2–3), `Engine.jones A w n` equals
`((−1)^n A^{n²+2n})^{−writhe w} · ⟨closure of the n-cabled braid w with f_n on each cable⟩ / Δ_n`.
The cabled crossing is the product of elementary Kauffman crossings `A·1 + A⁻¹·e_i`, and its inverse is the
negative letter (`cross_inv`).

* `klJones`: the Kauffman–Lins definition: `tr_{3n}(Pout n n * cable A n w)`, where `Pout n n = f_n ⊗ f_n ⊗ f_n`,
  divided by `Δ_n` and framing-corrected by `μ_n^{−writhe}`, `μ_n = (−1)^n A^{n²+2n}`.
* `bracket_eq`: the closure of the cabled braid is the engine's `closure` (`tr_Pout_of_matrices` + `cable_vY`).
* **`jones_eq_klJones`**: `Engine.jones A w n = T.klJones A n w` at generic `A`.
* **`jones_eq_klJones_of_qint`**: the same, with genericity stated in the engine's own terms,
  `[k] ≠ 0` for `1 ≤ k ≤ 30n+8`.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- **The Kauffman–Lins coloured Jones invariant** of the closure of the 3-braid `w`, colour `n`:
`⟨closure of the n-cable of w, f_n on each cable⟩ / Δ_n`, framing-corrected by `μ_n^{−writhe}`. -/
noncomputable def klJones (A : K) (n : ℕ) (w : List ℤ) : K :=
  ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) * T.tr (n + n + n) (T.Pout n n * T.cable A n w)
    / JW.Δ T.δ n

/-- The Kauffman–Lins bracket of the cabled closure (with `f_n` on each cable) is the engine's `closure`. -/
theorem bracket_eq [DecidableEq K] (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : HδB T A) {L : ℕ} (hg : QSeries.Generic (A ^ 2) L) (n : ℕ)
    (hL : 30 * n + 8 ≤ L) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (w : List ℤ) :
    T.tr (n + n + n) (T.Pout n n * T.cable A n w) = Engine.closure A w n := by
  rw [T.tr_Pout_of_matrices hδ0 A hA h4 hδA n hΔ _ (fun j => (w.map (Engine.rho A n j)).prod)
    (fun j hj i => T.cable_vY D hδ0 A hA h4 hδA hg n j (by omega) hj hΔ w i)]
  rfl

/-- **The engine is the Kauffman–Lins coloured Jones polynomial**, at generic `A`. -/
theorem jones_eq_klJones [DecidableEq K] (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : HδB T A) {L : ℕ} (hg : QSeries.Generic (A ^ 2) L) (n : ℕ)
    (hL : 30 * n + 8 ≤ L) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (w : List ℤ) :
    Engine.jones A w n = T.klJones A n w := by
  rw [klJones, T.bracket_eq D hδ0 A hA h4 hδA hg n hL hΔ w, Δ_eq_loop' A hA h4 hδA,
    Engine.jones_normalisation A hA n w]

/-- **Headline, genericity in the engine's own terms.** For every Temperley–Lieb category `T` with a dagger
and loop value `−(A²+A⁻²)`, where `[1], …, [30n+8] ≠ 0`, and every word `w` (letters `±1` act on cables 1–2,
`±2` on cables 2–3), `Engine.jones A w n` equals
`((−1)^n A^{n²+2n})^{−writhe w} · ⟨closure of the n-cabled braid w with f_n on each cable⟩ / Δ_n`.
The cabled crossing is the product of elementary Kauffman crossings `A·1 + A⁻¹·e_i`, and its inverse is the
negative letter (`cross_inv`). -/
theorem jones_eq_klJones_of_qint [DecidableEq K] (D : Dagger T) (A : K) (hA : A ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0) (w : List ℤ) :
    Engine.jones A w n = T.klJones A n w := by
  have hg := generic_of_qint A hq
  have h4 := h4_of_qint A (hq 1 le_rfl (by omega))
  have hδ0 := δ_ne_of_qint A hδA (hq 1 le_rfl (by omega)) (hq 2 (by omega) (by omega))
  have hΔ := Δ_ne_of_qint A hA hδA (3 * n) (fun k h1 h2 => hq k h1 (by omega))
  exact T.jones_eq_klJones D hδ0 A hA h4 hδA hg n le_rfl hΔ w

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.bracket_eq
#print axioms JonesRec.TLC.TLCat.jones_eq_klJones
#print axioms JonesRec.TLC.TLCat.jones_eq_klJones_of_qint
