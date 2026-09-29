import JonesRec.Recon.MStrand.Merge
import JonesRec.Recon.CutOpen

/-!
# Cutting all but the first cable open, `m` strands

`Recon/CutOpen.lean` cuts the last `2n` of `3n` strands open (`cut`) once the three cable projectors of a
3-strand knot word have merged into `f_n` on the first cable.  This file does the same for `m = k + 1` cables:
`cutM n k` closes the last `k` cables one at a time, `pcIter n` per cable, which is why `NS` recurses on the last
cable.

* **Cut.**  `cutM n k : End (NS n k) → End n`, `cutM n 0 = id`, `cutM n (k + 1) Z = cutM n k (pcIter n Z)`.  The
  closure of `f_n Z` on `NS n k` strands is the closure of `f_n (cutM n k Z)` on `n` strands (`tr_f_mul_cutM`, from
  `tr_f_mul_pcIter` once per cable), and `cutM` keeps the Temperley–Lieb subalgebra `JW.A` (`cutM_mem_A`).
* **The cabled braid lies in `JW.A`** (`cableM_mem_A`): every cabled crossing is a product of the `A·1 + A⁻¹·e_i`.
* **Merge + cut + augmentation** (`tr_PoutM_cable`).  For an `m`-strand knot word, if the cut cable is
  `c • 1` modulo the ideal `JW.I` of `End n`, then `tr_{NS n k}(PoutM n k · cableM A n k w) = c · Δ_n`: merge the
  projectors (`tr_PoutM_knot`), cut (`tr_f_mul_cutM`) and apply `tr_f_mul_of_decomp`.

The Temperley–Lieb facts (`pcIter`, `tr_f_mul_pcIter`, `pcIter_mem_A`, `Xab_mem_A`, `tr_f_mul_of_decomp`) are the
project's own, from `CutOpen.lean`.  Headline: `tr_PoutM_cable`; also `cutM`, `tr_f_mul_cutM`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat

variable {K : Type*} [Field K] (T : TLCat K)

/-- Close the last `k` cables: `End (NS n k) → End n`. -/
noncomputable def cutM (n : ℕ) : ∀ k, T.End (NS n k) → T.End n
  | 0, Z => Z
  | k + 1, Z => cutM n k (pcIter T (m := NS n k) n Z)

theorem tr_f_mul_cutM (n : ℕ) : ∀ k (Z : T.End (NS n k)),
    T.tr (NS n k) (T.f (NS n k) n * Z) = T.tr n (T.f n n * cutM T n k Z)
  | 0, Z => rfl
  | k + 1, Z => by
    have hle : n ≤ NS n k := by rw [NS_eq]; nlinarith
    rw [cutM, ← tr_f_mul_cutM n k]
    exact tr_f_mul_pcIter T (m := NS n k) hle n Z

theorem cutM_mem_A (n : ℕ) : ∀ k {Z : T.End (NS n k)}, Z ∈ JW.A (T.tl (NS n k)) (NS n k) →
    cutM T n k Z ∈ JW.A (T.tl n) n
  | 0, _, hZ => hZ
  | k + 1, _, hZ => cutM_mem_A n k (pcIter_mem_A T n hZ)

theorem cableM_mem_A (A : K) (n k : ℕ) : ∀ w, T.cableM A n k w ∈ JW.A (T.tl (NS n k)) (NS n k)
  | [] => JW.one_mem_A _ _
  | _ :: w => JW.A_mul_A _ (cableM_mem_A A n k w) (Xab_mem_A T _ _ _ _ _)

/-- **Merge + cut + augmentation**, `m = k + 1` cables.  For a knot word, if the cut cable is `c • 1` modulo the
ideal of `End n`, the Kauffman–Lins closure is `c · Δ_n`. -/
theorem tr_PoutM_cable (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n k : ℕ)
    (hΔ : JW.Good (T.tl n) n) (hΔ' : ∀ j < n, JW.Δ T.δ j ≠ 0)
    (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) {c : K}
    (hc : cutM T n k (T.cableM A n k w) - c • 1 ∈ JW.I (T.tl n) n) :
    T.tr (NS n k) (T.PoutM n k * T.cableM A n k w) = c * JW.Δ T.δ n := by
  rw [tr_PoutM_knot T A hA hδA n k hΔ' w hv hw, tr_f_mul_cutM, tr_f_mul_of_decomp T hδ n hΔ hc]

end JonesRec.Recon

#print axioms JonesRec.Recon.tr_f_mul_cutM
#print axioms JonesRec.Recon.tr_PoutM_cable
