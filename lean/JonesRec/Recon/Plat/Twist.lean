import JonesRec.Recon.Plat.Word
import JonesRec.Recon.MStrand.Parity

/-!
# The sign twist of the plat invariant

`Recon/Twist.lean` builds the sign twist `T.twist hT` of a Temperley–Lieb category (loop value `−δ`, the same homs,
`cup' = (−1)^i cup`, `cap' = −(−1)^i cap`, `tr'_N = (−1)^N tr_N`), and `Recon/MStrand/Twist.lean` computes the
Kauffman–Lins value of a Markov closure on `m` strands in the twist at `I·A` (`I² = −1`).  This file does the same
for a plat on `2b` strands, in both of its forms: the picture `klJonesP` of `TL/KLPlat.lean` (cabled cups, the
cabled braid, cabled caps) and the cabled braid–Temperley–Lieb word `cableW` of `Recon/Plat/Word.lean`.

**Headlines** (namespace `JonesRec.TLC.TLCat`, any `T` with `OddZero T`).
* `twist_cupsG`, `twist_capsG`: `m` nested cups at position `q` pick up `(−1)^{nestSgn q m}`,
  `nestSgn q m = q + (q + 1) + ⋯ + (q + m − 1)`; `m` nested caps `(−1)^{m + nestSgn q m}`.
* `twist_Ecab`, `twist_EcabM`: the cabled cup–cap (`n` nested cups over `n` nested caps) picks up `(−1)^n`, whatever
  its position; on `k + 2` cables so does the cup–cap letter `EcabM`.
* `twist_cableW`: for `I * I = -1`, the word at `I·A` in the twist is `I^{n²·writheW w} (−1)^{n·ecountW w}` times the
  word at `A`, `writheW` the exponent sum of its crossing letters and `ecountW` the number of its cup–cap letters
  (namespace `JonesRec.TLC`).  On the plat word these are `Engine.writhe P.word` and `|Eword P|`
  (`writheW_platWord`, `ecountW_platWord`).
* `twist_cupsOfK`, `twist_capsOfK`: the cabled cups (caps) of an insertion plan pick up `(−1)^{cupSgn n plan}`
  (`(−1)^{capSgn n plan}`); `twist_PoutC`: the cable projectors are unchanged; `twist_cableK`: the cabled braid on
  `tgtN` cables picks up `I^{n²·writhe}`; `twist_platBracket`.
* **`twist_klJonesP`**: for a plat (`IsPlat P`),
  `(T.twist hT).klJonesP (I·A) n P = I^{−(n²+2n)·wr + n²·ε} · (−1)^{n (|Eword P| + 1)} · T.klJonesP A n P`, with
  `wr = platWrithe P` and `ε = Engine.writhe P.word` the exponent sum.  `twist_klJonesP_of_parity`: under
  `PlatParity P` the twist at `I·A` is the invariant at `A`.

**The parity** (namespace `JonesRec.Engine.Plat`).
* `PlatParity P := Even (platWrithe P + platAnti P + |Eword P| + 1)`, decidable (`decide` on `4_1`, `9_42`, and it
  fails on a two-component plat).
* `writhe_eq_platWrithe_add`: `ε = wr + 2a` with `a ≡ platAnti P (mod 2)`.  A letter whose strands run the same way
  counts the same in both; one whose strands run opposite ways counts `±1` in `ε` and `∓1` in `wr`.
* `platPhase_eq_one`: under `PlatParity P`, `I^{−(n²+2n)wr + n²ε} (−1)^{n(|Eword P| + 1)} = 1`.
* `Eword_length`: `|Eword P| = b + Σ bot + Σ top` over the two insertion plans (`ewordPlan0_length`).
* `platParity_ofBraid`: for a knot word on `k + 1` strands the nested plat satisfies `PlatParity`, from the Markov
  parity `even_writhe_add_of_knotM` (`Recon/MStrand/Parity.lean`): the nested plat has `wr = ε`, no opposite letters
  (`platAnti_ofBraid`) and `|Eword| = (k + 1) + 2 (0 + 1 + ⋯ + k)` (`Eword_ofBraid_length`).

**The phase.**  The framing `((−1)^n (IA)^{n²+2n})^{−wr}` contributes `I^{−(n²+2n)wr}`, the cabled crossings
`I^{n²ε}` (the writhe of the framing and the exponent sum of the crossings differ for a plat), the cabled cups and
caps `(−1)^{cupSgn + capSgn} = (−1)^{n |Eword P|}` (`neg_one_pow_cupSgn_add_capSgn`, with
`|Eword P| = b + Σ bot + Σ top`, `ewordPlan0_length`), the trace `tr₀` nothing, and `Δ_n(−δ) = (−1)^n Δ_n` one `(−1)^n`.  In the word form the cut
over `2b − 1` cables gives `(−1)^{n(2b − 1)}` instead of the `(−1)^n` of the picture's `Δ_n`; the two agree.
Before the proof the closure phase `I^{n²ε} (−1)^{n|Eword P|}` was checked against the Python sparse plat engine at
`a` and `I·a` over `GF(998244353)` (colours `1–3`) on the 49 distinct stored plat runs, the 27 cached bridge
presentations and 300 random plats with `b ≤ 4` (knots and links); on all of them `|Eword P| ≡ loopsBT P (mod 2)`,
and on the knots `PlatParity P` holds.

**What is not proved.**  That `PlatParity` holds for every plat knot (the plan's `platParity_of_knot`, whose form uses
the circle count `loopsBT P` of the pairings in place of `|Eword P|`) is not proved here; it is carried as a
hypothesis, decidable per plat.  That `|Eword P| ≡ loopsBT P (mod 2)` is not proved here either.

**Sources.**  `twist`, `twist_fsh`, `twist_Xab`, `twist_wrn`, `Δ_neg` are from `Recon/Twist.lean`, `twist_crossM`
from `Recon/MStrand/Twist.lean`, `cupsG`, `capsG` from `TL/TetNet.lean`, `cupsOfK`, `capsOfK`, `PoutC`, `klJonesP`
from `TL/KLPlat.lean`, `crossK`, `cableK` from `TL/Plat/Comb.lean`, `Ecab`, `EcabM`, `cableW`, `platWord`, `Eword`,
`insCK_eq_NN` from `Recon/Plat/Word.lean`, `platWrithe`, `platAnti`, `upAt_ofBraid`, `cupPlan_spec` from
`Engine/Plat/Data.lean`; Mathlib supplies the sign arithmetic.
-/

namespace JonesRec
namespace Engine.Plat
open TLC

/-! ### The length of the cup–cap word -/

/-- The length of the cup–cap word of two plans of equal length: one letter per cup, plus the plan entries. -/
theorem ewordPlan0_length : ∀ bot top : List ℕ, bot.length = top.length →
    (ewordPlan0 bot top).length = bot.length + bot.sum + top.sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | m :: bot, t :: top, h => by
    have ih := ewordPlan0_length bot top (by simpa using h)
    simp only [ewordPlan0, List.length_append, List.length_map, List.length_reverse, List.length_range,
      List.length_cons, List.length_nil, List.sum_cons, ih]
    omega

theorem Eword_length (P : Engine.Plat) (hP : IsPlat P) :
    (Eword P).length = P.b + (cupPlan (2 * P.b) P.bot).sum + (cupPlan (2 * P.b) P.top).sum := by
  obtain ⟨-, -, hbot, htop⟩ := hP
  obtain ⟨-, -, hb2⟩ := cupPlan_spec hbot
  obtain ⟨-, -, ht2⟩ := cupPlan_spec htop
  rw [Eword, List.length_map, ewordPlan0_length _ _ (by omega)]
  omega

/-! ### The parity -/

theorem sum_range_sub_eq (f : ℕ → ℤ) (g : ℕ → Bool) (hf : ∀ i, f i = 1 ∨ f i = -1) : ∀ N : ℕ,
    ∃ a : ℤ, ((List.range N).map f).sum =
        ((List.range N).map fun i => f i * if g i then 1 else -1).sum + 2 * a ∧
      Even (a + (((List.range N).filter fun i => !g i).length : ℤ))
  | 0 => ⟨0, by simp⟩
  | N + 1 => by
    obtain ⟨a, ha, hae⟩ := sum_range_sub_eq f g hf N
    rw [Int.even_iff] at hae
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.filter_append, List.length_append]
    by_cases hg : g N = true
    · refine ⟨a, ?_, ?_⟩
      · rw [ha, if_pos hg]; ring
      · rw [Int.even_iff, List.filter_singleton, hg]; simpa using hae
    · refine ⟨a + f N, ?_, ?_⟩
      · rw [ha, if_neg hg]; ring
      · rw [Int.even_iff, List.filter_singleton]
        simp only [hg, Bool.not_false, cond_true, List.length_singleton]
        rcases hf N with h | h <;> rw [h] <;> push_cast <;> omega

/-- **The exponent sum and the plat writhe**: `ε = wr + 2a` with `a ≡ platAnti P (mod 2)`.  A letter whose two
strands run the same way counts `±1` in both; one whose strands run opposite ways counts `±1` in `ε` and `∓1` in
`wr`. -/
theorem writhe_eq_platWrithe_add (P : Engine.Plat) :
    ∃ a : ℤ, Engine.writhe P.word = platWrithe P + 2 * a ∧ Even (a + platAnti P) := by
  have h := sum_range_sub_eq (fun i => if 0 < P.word.getD i 0 then (1 : ℤ) else -1)
    (fun i => sameDir P (P.word.take i) (P.word.getD i 0).natAbs) (fun i => by split_ifs <;> simp)
    P.word.length
  obtain ⟨a, ha, hae⟩ := h
  refine ⟨a, ?_, hae⟩
  rw [Engine.writhe, ← map_range_getD P.word (fun l => if 0 < l then (1 : ℤ) else -1), ha]
  rfl

/-- **The plat parity** (the form the twist phase needs): `platWrithe P + platAnti P + |Eword P| + 1` is even. -/
def PlatParity (P : Engine.Plat) : Prop := Even (platWrithe P + platAnti P + (Eword P).length + 1)

instance : DecidablePred PlatParity := fun P => by unfold PlatParity; infer_instance

-- `4_1` as a 4-plat and `9_42` as a 6-plat satisfy the parity; the two-component plat of `Data.lean` does not.
example : PlatParity ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ := by decide
example : PlatParity ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩ := by
  decide
example : ¬ PlatParity ⟨3, [-1, 5], [(1, 4), (2, 3), (5, 6)], [(1, 4), (2, 3), (5, 6)]⟩ := by decide

/-- **Under the plat parity the twist phase is `1`.** -/
theorem platPhase_eq_one {K : Type*} [Field K] {I : K} (hI : I * I = -1) (n : ℕ) (P : Engine.Plat)
    (hpar : PlatParity P) :
    I ^ (-((n : ℤ) ^ 2 + 2 * n) * platWrithe P + (n : ℤ) ^ 2 * Engine.writhe P.word) *
      (-1 : K) ^ (n * ((Eword P).length + 1)) = 1 := by
  obtain ⟨a, ha, hae⟩ := writhe_eq_platWrithe_add P
  have hI2 : I ^ (2 : ℤ) = -1 := by rw [zpow_two, hI]
  have hm1 : (-1 : K) ≠ 0 := by norm_num
  set wr := platWrithe P
  set E : ℕ := (Eword P).length
  rw [ha, show -((n : ℤ) ^ 2 + 2 * n) * wr + (n : ℤ) ^ 2 * (wr + 2 * a) = 2 * ((n : ℤ) ^ 2 * a - n * wr) by ring,
    zpow_mul, hI2, ← zpow_natCast (-1 : K), ← zpow_add₀ hm1]
  apply Even.neg_one_zpow
  have h1 : Even (a - wr + E + 1) := by
    unfold PlatParity at hpar
    rw [Int.even_iff] at hae hpar ⊢
    omega
  have h2 : Even ((n : ℤ) * (n - 1)) := Int.even_mul_pred_self n
  rw [show (n : ℤ) ^ 2 * a - n * wr + ((n * (E + 1) : ℕ) : ℤ) = (n : ℤ) * (n - 1) * a + n * (a - wr + E + 1) by
    push_cast; ring]
  exact (h2.mul_right a).add (h1.mul_left n)

/-! ### Markov closures -/

/-- On a nested plat every letter crosses two upward strands: no letter is counted by `platAnti`. -/
theorem platAnti_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) : platAnti (ofBraid (k + 1) w) = 0 := by
  unfold platAnti
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i hi
  have hi' : i < (ofBraid (k + 1) w).word.length := List.mem_range.1 hi
  simp only [ofBraid] at hi' ⊢
  have hl := hv _ (List.getD_eq_getElem w 0 hi' ▸ List.getElem_mem hi')
  have hpre : Valid k (w.take i) := fun l hl' => hv l (List.mem_of_mem_take hl')
  have hs : sameDir (ofBraid (k + 1) w) (w.take i) (w.getD i 0).natAbs = true := by
    unfold sameDir
    rw [upAt_ofBraid hv (thruInv_mem hpre (by omega)), upAt_ofBraid hv (thruInv_mem hpre (by omega))]
    rfl
  simp only [ofBraid] at hs
  rw [hs]; simp

theorem Eword_ofBraid_length (k : ℕ) (w : List ℤ) :
    (Eword (ofBraid (k + 1) w)).length = (k + 1) + 2 * (nestedPlan (k + 1)).sum := by
  simp only [Eword, ofBraid, cupPlan_nested, List.length_map]
  rw [ewordPlan0_length _ _ rfl, nestedPlan, List.length_reverse, List.length_range]
  ring

/-- **The plat parity of a Markov closure**: for a knot word on `k + 1` strands, the nested plat satisfies
`PlatParity`, from the Markov parity `Even (writhe w + k)`. -/
theorem platParity_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) :
    PlatParity (ofBraid (k + 1) w) := by
  have h := Recon.even_writhe_add_of_knotM k w hv hw
  unfold PlatParity
  rw [platWrithe_ofBraid k w hv, platAnti_ofBraid k w hv, Eword_ofBraid_length]
  rw [Int.even_iff] at h ⊢
  push_cast
  omega

end Engine.Plat

namespace TLC

/-! ### Counting the letters of a word -/

/-- The sign of a crossing letter (`0` on a cup–cap letter). -/
def Letter.xSign : Letter → ℤ
  | .X l => if 0 < l then 1 else -1
  | .E _ => 0

/-- `1` on a cup–cap letter, `0` on a crossing letter. -/
def Letter.eOne : Letter → ℕ
  | .X _ => 0
  | .E _ => 1

/-- The exponent sum of the crossing letters of a word. -/
def writheW (w : List Letter) : ℤ := (w.map Letter.xSign).sum

/-- The number of cup–cap letters of a word. -/
def ecountW (w : List Letter) : ℕ := (w.map Letter.eOne).sum

theorem writheW_cons (a : Letter) (w : List Letter) : writheW (a :: w) = a.xSign + writheW w := by
  simp [writheW]

theorem ecountW_cons (a : Letter) (w : List Letter) : ecountW (a :: w) = a.eOne + ecountW w := by
  simp [ecountW]

theorem writheW_platWord (P : Engine.Plat) : writheW (Engine.Plat.platWord P) = Engine.writhe P.word := by
  simp only [writheW, Engine.Plat.platWord, List.map_append, List.map_map, List.sum_append, Engine.writhe]
  have h1 : (Letter.xSign ∘ Letter.E) = fun _ => (0 : ℤ) := rfl
  have h2 : (Letter.xSign ∘ Letter.X) = fun l : ℤ => if 0 < l then (1 : ℤ) else -1 := rfl
  rw [h1, h2]; simp

theorem ecountW_platWord (P : Engine.Plat) : ecountW (Engine.Plat.platWord P) = (Engine.Plat.Eword P).length := by
  simp only [ecountW, Engine.Plat.platWord, List.map_append, List.map_map, List.sum_append]
  have h1 : (Letter.eOne ∘ Letter.E) = fun _ => (1 : ℕ) := rfl
  have h2 : (Letter.eOne ∘ Letter.X) = fun _ => (0 : ℕ) := rfl
  rw [h1, h2]; simp

universe u
namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K) (hT : OddZero T)
open Engine.Plat

/-! ### Nested cups and caps, the cabled cup–cap -/

/-- The sign exponent of `m` nested cups at position `q`: `q + (q + 1) + ⋯ + (q + m − 1)`. -/
def nestSgn (q m : ℕ) : ℕ := ∑ i ∈ Finset.range m, (q + i)

theorem nestSgn_succ (q m : ℕ) : nestSgn q (m + 1) = nestSgn q m + (q + m) := Finset.sum_range_succ _ _

theorem neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : K) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- `m` nested cups of the twist are `(−1)^{nestSgn q m}` times those of `T`. -/
theorem twist_cupsG (C q : ℕ) : ∀ m,
    ((T.twist hT).cupsG C q m : T.Hom C (C + 2 * m)) = ((-1 : K) ^ nestSgn q m) • T.cupsG C q m
  | 0 => by simp only [nestSgn, Finset.range_zero, Finset.sum_empty, pow_zero, one_smul]; rfl
  | m + 1 => by
    show T.comp (((-1 : K) ^ (q + m)) • T.cup (C + 2 * m) (q + m)) ((T.twist hT).cupsG C q m) = _
    rw [twist_cupsG C q m, T.comp_smul_left, T.comp_smul_right, smul_smul, nestSgn_succ]
    congr 1
    ring

/-- `m` nested caps of the twist are `(−1)^{m + nestSgn q m}` times those of `T`. -/
theorem twist_capsG (C q : ℕ) : ∀ m,
    ((T.twist hT).capsG C q m : T.Hom (C + 2 * m) C) = ((-1 : K) ^ (m + nestSgn q m)) • T.capsG C q m
  | 0 => by simp only [nestSgn, Finset.range_zero, Finset.sum_empty, pow_zero, add_zero, one_smul]; rfl
  | m + 1 => by
    show T.comp ((T.twist hT).capsG C q m) ((-(-1 : K) ^ (q + m)) • T.cap (C + 2 * m) (q + m)) = _
    rw [twist_capsG C q m, T.comp_smul_left, T.comp_smul_right, smul_smul, nestSgn_succ]
    congr 1
    ring

/-- **The cabled cup–cap of the twist is `(−1)^n` times the cabled cup–cap**, at every position. -/
theorem twist_Ecab (C q n : ℕ) :
    ((T.twist hT).Ecab C q n : T.End (C + 2 * n)) = ((-1 : K) ^ n) • T.Ecab C q n := by
  show T.comp ((T.twist hT).cupsG C q n) ((T.twist hT).capsG C q n) = _
  rw [twist_cupsG, twist_capsG, T.comp_smul_left, T.comp_smul_right, smul_smul, pow_add, ← mul_assoc,
    mul_comm _ ((-1 : K) ^ n), mul_assoc, neg_one_pow_mul_self, mul_one]
  rfl

theorem twist_eqH {a b : ℕ} (h : a = b) : ((T.twist hT).eqH h : T.Hom a b) = T.eqH h := by
  subst h; rfl

theorem twist_conjH {a b : ℕ} (h : a = b) (x : T.End a) : ((T.twist hT).conjH h x : T.End b) = T.conjH h x := by
  subst h; rfl

theorem conjH_smul {a b : ℕ} (h : a = b) (c : K) (x : T.End a) : T.conjH h (c • x) = c • T.conjH h x := by
  subst h; simp only [conjH, T.eqH_self, T.id_comp, T.comp_id]

/-- The cup–cap letter on `k + 2` cables picks up `(−1)^n`. -/
theorem twist_EcabM (n k j : ℕ) :
    ((T.twist hT).EcabM n (k + 1) j : T.End (NS n (k + 1))) = ((-1 : K) ^ n) • T.EcabM n (k + 1) j := by
  show (T.twist hT).conjH _ ((T.twist hT).Ecab (n * k) (n * (j - 1)) n) = _
  rw [twist_conjH, twist_Ecab, conjH_smul]; rfl

/-- A letter at `I·A`: a crossing picks up `I^{±n²}`, a cup–cap `(−1)^n`. -/
theorem twist_letterM {I : K} (hI : I * I = -1) (A : K) (n k : ℕ) (a : Letter) :
    ((T.twist hT).letterM (I * A) n (k + 1) a : T.End (NS n (k + 1))) =
      (I ^ (((n * n : ℕ) : ℤ) * a.xSign) * (-1 : K) ^ (n * a.eOne)) • T.letterM A n (k + 1) a := by
  cases a with
  | X l =>
    show (T.twist hT).crossM (I * A) n (k + 1) l = _
    rw [twist_crossM T hT hI, Letter.xSign, Letter.eOne, mul_zero, pow_zero, mul_one, ← zpow_natCast, ← zpow_mul,
      mul_comm]
    rfl
  | E j =>
    show (T.twist hT).EcabM n (k + 1) j = _
    rw [twist_EcabM, Letter.xSign, Letter.eOne, mul_zero, zpow_zero, one_mul, mul_one]
    rfl

/-- **The cabled braid–Temperley–Lieb word of the twist at `I·A`**, on `k + 2` cables:
`I^{n²·writheW w} (−1)^{n·ecountW w}` times the word at `A`. -/
theorem twist_cableW {I : K} (hI : I * I = -1) (A : K) (n k : ℕ) : ∀ w,
    ((T.twist hT).cableW (I * A) n (k + 1) w : T.End (NS n (k + 1))) =
      (I ^ (((n * n : ℕ) : ℤ) * writheW w) * (-1 : K) ^ (n * ecountW w)) • T.cableW A n (k + 1) w
  | [] => by
    simp only [writheW, ecountW, List.map_nil, List.sum_nil, mul_zero, zpow_zero, pow_zero, one_mul, one_smul]; rfl
  | a :: w => by
    have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
    show T.comp ((T.twist hT).cableW (I * A) n (k + 1) w) ((T.twist hT).letterM (I * A) n (k + 1) a) = _
    rw [twist_cableW hI A n k w, twist_letterM T hT hI, T.comp_smul_left, T.comp_smul_right, smul_smul,
      writheW_cons, ecountW_cons, mul_add, zpow_add₀ hI0, mul_add, pow_add]
    congr 1
    ring

/-! ### The picture: cabled cups and caps of the insertion plans, projectors, the cabled braid -/

/-- The sign exponent of the cabled cups of an insertion plan: `nestSgn (n m) n` for each cup after cable `m`. -/
def cupSgn (n : ℕ) (plan : List ℕ) : ℕ := (plan.map fun m => nestSgn (tgtN n m) n).sum

/-- The sign exponent of the cabled caps of an insertion plan: `n + nestSgn (n t) n` for each cap after cable `t`. -/
def capSgn (n : ℕ) (plan : List ℕ) : ℕ := (plan.map fun t => n + nestSgn (tgtN n t) n).sum

theorem twist_cupsNN (C q n : ℕ) :
    ((T.twist hT).cupsNN C q n : T.Hom C (C + n + n)) = ((-1 : K) ^ nestSgn q n) • T.cupsNN C q n := by
  show T.comp ((T.twist hT).eqH _) ((T.twist hT).cupsG C q n) = _
  rw [twist_eqH, twist_cupsG, T.comp_smul_right]; rfl

theorem twist_capsNN (C q n : ℕ) :
    ((T.twist hT).capsNN C q n : T.Hom (C + n + n) C) = ((-1 : K) ^ (n + nestSgn q n)) • T.capsNN C q n := by
  show T.comp ((T.twist hT).capsG C q n) ((T.twist hT).eqH _) = _
  rw [twist_eqH, twist_capsG, T.comp_smul_left]; rfl

theorem twist_insCK (n m K' : ℕ) (h : m ≤ K') :
    ((T.twist hT).insCK n m K' : T.Hom (tgtN n K') (tgtN n (K' + 2))) =
      ((-1 : K) ^ nestSgn (tgtN n m) n) • T.insCK n m K' := by
  rw [(T.twist hT).insCK_eq_NN n m K' h, T.insCK_eq_NN n m K' h, twist_cupsNN]; rfl

theorem twist_insCapK (n m K' : ℕ) (h : m ≤ K') :
    ((T.twist hT).insCapK n m K' : T.Hom (tgtN n (K' + 2)) (tgtN n K')) =
      ((-1 : K) ^ (n + nestSgn (tgtN n m) n)) • T.insCapK n m K' := by
  rw [(T.twist hT).insCapK_eq_NN n m K' h, T.insCapK_eq_NN n m K' h, twist_capsNN]; rfl

/-- **The cabled cups of an insertion plan** pick up `(−1)^{cupSgn n plan}`. -/
theorem twist_cupsOfK (n : ℕ) : ∀ plan : List ℕ, PlanOK plan →
    ((T.twist hT).cupsOfK n plan (2 * plan.length) : T.Hom 0 (tgtN n (2 * plan.length))) =
      ((-1 : K) ^ cupSgn n plan) • T.cupsOfK n plan (2 * plan.length)
  | [], _ => by simp only [cupSgn, List.map_nil, List.sum_nil, pow_zero, one_smul]; rfl
  | m :: plan, hp => by
    show T.comp ((T.twist hT).insCK n m (2 * plan.length)) ((T.twist hT).cupsOfK n plan (2 * plan.length)) =
      _ • T.comp (T.insCK n m (2 * plan.length)) (T.cupsOfK n plan (2 * plan.length))
    rw [twist_cupsOfK n plan hp.2, twist_insCK T hT n m _ hp.1, T.comp_smul_left, T.comp_smul_right, smul_smul]
    congr 1
    simp only [cupSgn, List.map_cons, List.sum_cons, pow_add]

theorem twist_cupsOfK' (n L : ℕ) (plan : List ℕ) (hp : PlanOK plan) (hL : 2 * plan.length = L) :
    ((T.twist hT).cupsOfK n plan L : T.Hom 0 (tgtN n L)) = ((-1 : K) ^ cupSgn n plan) • T.cupsOfK n plan L := by
  subst hL; exact twist_cupsOfK T hT n plan hp

/-- **The cabled caps of an insertion plan** pick up `(−1)^{capSgn n plan}`. -/
theorem twist_capsOfK (n : ℕ) : ∀ plan : List ℕ, PlanOK plan →
    ((T.twist hT).capsOfK n plan (2 * plan.length) : T.Hom (tgtN n (2 * plan.length)) 0) =
      ((-1 : K) ^ capSgn n plan) • T.capsOfK n plan (2 * plan.length)
  | [], _ => by simp only [capSgn, List.map_nil, List.sum_nil, pow_zero, one_smul]; rfl
  | m :: plan, hp => by
    show T.comp ((T.twist hT).capsOfK n plan (2 * plan.length)) ((T.twist hT).insCapK n m (2 * plan.length)) =
      _ • T.comp (T.capsOfK n plan (2 * plan.length)) (T.insCapK n m (2 * plan.length))
    rw [twist_capsOfK n plan hp.2, twist_insCapK T hT n m _ hp.1, T.comp_smul_left, T.comp_smul_right,
      smul_smul]
    congr 1
    simp only [capSgn, List.map_cons, List.sum_cons, pow_add]
    ring

theorem twist_capsOfK' (n L : ℕ) (plan : List ℕ) (hp : PlanOK plan) (hL : 2 * plan.length = L) :
    ((T.twist hT).capsOfK n plan L : T.Hom (tgtN n L) 0) = ((-1 : K) ^ capSgn n plan) • T.capsOfK n plan L := by
  subst hL; exact twist_capsOfK T hT n plan hp

/-- The projectors on the cables are unchanged by the twist. -/
theorem twist_PoutC (n : ℕ) : ∀ L, ((T.twist hT).PoutC n L : T.End (tgtN n L)) = T.PoutC n L
  | 0 => rfl
  | L + 1 => by
    show T.comp ((T.twist hT).wrn n ((T.twist hT).PoutC n L)) ((T.twist hT).fsh (tgtN n L + n) (tgtN n L) n) = _
    rw [twist_PoutC n L, twist_wrn, twist_fsh]; rfl

/-- A cabled letter on `tgtN` cables at `I·A` is `I^{±n²}` times the letter at `A`. -/
theorem twist_crossK {I : K} (hI : I * I = -1) (A : K) (n L : ℕ) (l : ℤ) :
    ((T.twist hT).crossK (I * A) n L l : T.End (tgtN n L)) =
      (I ^ (if 0 < l then (1 : ℤ) else -1)) ^ (n * n) • T.crossK A n L l := by
  have hIi : I⁻¹ = -I := inv_eq_of_mul_eq_one_right (by linear_combination -hI)
  unfold crossK
  by_cases hl : 0 < l
  · simp only [hl, if_true, zpow_one]
    exact twist_Xab T hT hI A _ _ _ _
  · simp only [hl, if_false, zpow_neg, zpow_one]
    rw [show (I * A)⁻¹ = (-I) * A⁻¹ by rw [mul_inv, hIi], hIi]
    exact twist_Xab T hT (c := -I) (by linear_combination hI) A⁻¹ _ _ _ _

/-- The cabled braid on `tgtN` cables at `I·A` picks up `I^{n²·writhe w}`. -/
theorem twist_cableK {I : K} (hI : I * I = -1) (A : K) (n L : ℕ) : ∀ w,
    ((T.twist hT).cableK (I * A) n L w : T.End (tgtN n L)) =
      (I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w)) • T.cableK A n L w
  | [] => by simp only [Engine.writhe, List.map_nil, List.sum_nil, mul_zero, zpow_zero, one_smul]; rfl
  | l :: w => by
    have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
    show T.comp ((T.twist hT).cableK (I * A) n L w) ((T.twist hT).crossK (I * A) n L l) = _
    rw [twist_cableK hI A n L w, twist_crossK T hT hI, T.comp_smul_left, T.comp_smul_right, smul_smul,
      Engine.writhe_cons, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hI0]
    congr 2
    push_cast; ring

/-- The plat bracket of two valid insertion plans on `L` cables, in the twist at `I·A`. -/
theorem twist_platBracketPlan {I : K} (hI : I * I = -1) (A : K) (n L : ℕ) (bot top : List ℕ) (w : List ℤ)
    (hb : PlanOK bot) (ht : PlanOK top) (hbL : 2 * bot.length = L) (htL : 2 * top.length = L) :
    (T.twist hT).platBracketPlan (I * A) n L bot top w =
      (I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w) * (-1 : K) ^ (cupSgn n bot + capSgn n top)) *
        T.platBracketPlan A n L bot top w := by
  show (((-1 : K) ^ 0) • T.tr 0) (T.comp ((T.twist hT).capsOfK n top L)
    (T.comp (T.comp (T.comp ((T.twist hT).PoutC n L) ((T.twist hT).cableK (I * A) n L w))
      ((T.twist hT).PoutC n L)) ((T.twist hT).cupsOfK n bot L))) = _
  rw [twist_capsOfK' T hT n L top ht htL, twist_cupsOfK' T hT n L bot hb hbL, twist_PoutC, twist_cableK T hT hI,
    pow_zero, one_smul]
  simp only [T.comp_smul_left, T.comp_smul_right, smul_smul, map_smul, smul_eq_mul]
  unfold platBracketPlan
  simp only [T.mul_def, pow_add]
  ring

/-- **The plat bracket in the twist at `I·A`**: `I^{n²ε} (−1)^{cupSgn + capSgn}` times the bracket at `A`. -/
theorem twist_platBracket {I : K} (hI : I * I = -1) (A : K) (n : ℕ) (P : Engine.Plat) (hP : IsPlat P) :
    (T.twist hT).platBracket (I * A) n P =
      (I ^ (((n * n : ℕ) : ℤ) * Engine.writhe P.word) *
        (-1 : K) ^ (cupSgn n (cupPlan (2 * P.b) P.bot) + capSgn n (cupPlan (2 * P.b) P.top))) *
        T.platBracket A n P := by
  obtain ⟨-, -, hbot, htop⟩ := hP
  obtain ⟨-, hb1, hb2⟩ := cupPlan_spec hbot
  obtain ⟨-, ht1, ht2⟩ := cupPlan_spec htop
  exact twist_platBracketPlan T hT hI A n _ _ _ _ hb1 ht1 hb2 ht2

/-! ### The sign of the cups and caps is `(−1)^{n |Eword|}` -/

theorem nestSgn_eq (q m : ℕ) : nestSgn q m = m * q + ∑ i ∈ Finset.range m, i := by
  rw [nestSgn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem cupSgn_eq (n : ℕ) : ∀ plan : List ℕ,
    cupSgn n plan = n * n * plan.sum + plan.length * ∑ i ∈ Finset.range n, i
  | [] => by simp [cupSgn]
  | m :: plan => by
    have ih := cupSgn_eq n plan
    simp only [cupSgn] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, nestSgn_eq, tgtN_eq, List.sum_cons, List.length_cons]
    ring

theorem capSgn_eq (n : ℕ) : ∀ plan : List ℕ,
    capSgn n plan = plan.length * n + n * n * plan.sum + plan.length * ∑ i ∈ Finset.range n, i
  | [] => by simp [capSgn]
  | m :: plan => by
    have ih := capSgn_eq n plan
    simp only [capSgn] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, nestSgn_eq, tgtN_eq, List.sum_cons, List.length_cons]
    ring

theorem zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

/-- **The cups and caps together give `(−1)^{n |Eword|}`.** -/
theorem neg_one_pow_cupSgn_add_capSgn (n : ℕ) (P : Engine.Plat) (hP : IsPlat P) :
    (-1 : K) ^ (cupSgn n (cupPlan (2 * P.b) P.bot) + capSgn n (cupPlan (2 * P.b) P.top)) =
      (-1) ^ (n * (Eword P).length) := by
  have hE := Eword_length P hP
  obtain ⟨-, -, hbot, htop⟩ := hP
  obtain ⟨-, -, hb2⟩ := cupPlan_spec hbot
  obtain ⟨-, -, ht2⟩ := cupPlan_spec htop
  apply neg_one_pow_congr
  rw [hE, cupSgn_eq, capSgn_eq, show (cupPlan (2 * P.b) P.bot).length = P.b by omega,
    show (cupPlan (2 * P.b) P.top).length = P.b by omega]
  set S := ∑ i ∈ Finset.range n, i
  set Sb := (cupPlan (2 * P.b) P.bot).sum
  set St := (cupPlan (2 * P.b) P.top).sum
  apply (ZMod.natCast_eq_natCast_iff' _ _ 2).1
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast
  linear_combination ((Sb : ZMod 2) + St) * zmod2_mul_self (n : ZMod 2) + ((P.b : ZMod 2) * S) * h2

/-! ### The Kauffman–Lins invariant of a plat in the twist -/

/-- **The plat invariant of the twist at `I·A`**: for a plat,
`(T.twist hT).klJonesP (I·A) n P = I^{−(n²+2n) wr + n² ε} (−1)^{n (|Eword P| + 1)} · T.klJonesP A n P`, with
`wr = platWrithe P` and `ε = Engine.writhe P.word`. -/
theorem twist_klJonesP {I : K} (hI : I * I = -1) (A : K) (n : ℕ) (P : Engine.Plat) (hP : IsPlat P) :
    (T.twist hT).klJonesP (I * A) n P =
      I ^ (-((n : ℤ) ^ 2 + 2 * n) * platWrithe P + (n : ℤ) ^ 2 * Engine.writhe P.word) *
        (-1) ^ (n * ((Eword P).length + 1)) * T.klJonesP A n P := by
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  unfold klJonesP
  rw [twist_platBracket T hT hI A n P hP, neg_one_pow_cupSgn_add_capSgn n P hP, twist_δ, Δ_neg, mul_pow]
  have hF : ((-1 : K) ^ n * (I ^ (n ^ 2 + 2 * n) * A ^ (n ^ 2 + 2 * n))) ^ (-platWrithe P) =
      I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -platWrithe P) * ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) := by
    rw [mul_left_comm, mul_zpow, ← zpow_natCast I, ← zpow_mul]
  have hexp : I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -platWrithe P) * I ^ (((n * n : ℕ) : ℤ) * Engine.writhe P.word) =
      I ^ (-((n : ℤ) ^ 2 + 2 * n) * platWrithe P + (n : ℤ) ^ 2 * Engine.writhe P.word) := by
    rw [← zpow_add₀ hI0]; congr 1; push_cast; ring
  have hinv : ((-1 : K) ^ n)⁻¹ = (-1) ^ n := by rw [← inv_pow, inv_neg_one]
  rw [hF, ← hexp, div_eq_mul_inv, div_eq_mul_inv, mul_inv, hinv, mul_add, mul_one, pow_add]
  ring

/-- **Under the plat parity the twist is invisible**: the plat invariant of the twist at `I·A` is the plat invariant
at `A`. -/
theorem twist_klJonesP_of_parity {I : K} (hI : I * I = -1) (A : K) (n : ℕ) (P : Engine.Plat) (hP : IsPlat P)
    (hpar : PlatParity P) : (T.twist hT).klJonesP (I * A) n P = T.klJonesP A n P := by
  rw [twist_klJonesP T hT hI A n P hP, platPhase_eq_one hI n P hpar, one_mul]

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.twist_Ecab
#print axioms JonesRec.TLC.TLCat.twist_cableW
#print axioms JonesRec.TLC.TLCat.twist_cupsOfK
#print axioms JonesRec.TLC.TLCat.twist_capsOfK
#print axioms JonesRec.TLC.TLCat.twist_platBracket
#print axioms JonesRec.TLC.TLCat.twist_klJonesP
#print axioms JonesRec.Engine.Plat.writhe_eq_platWrithe_add
#print axioms JonesRec.Engine.Plat.platPhase_eq_one
#print axioms JonesRec.TLC.TLCat.twist_klJonesP_of_parity
#print axioms JonesRec.Engine.Plat.platParity_ofBraid
