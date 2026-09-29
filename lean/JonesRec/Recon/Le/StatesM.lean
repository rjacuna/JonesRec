import JonesRec.Recon.TL3States
import JonesRec.TL.KLJonesM

/-!
# The circle counts `sAM`, `sBM` of the Markov closure of an `m`-strand braid

`TL3States.lean` counts the circles `sA w`, `sB w` of the all-A and all-B states of the Markov closure of a 3-braid
with a five-state automaton on the Temperley–Lieb monoid on three strands.  This file does the same on
`m = k + 1` strands, for every `k`, directly on the Markov (trace) closure; no plat is involved.

* **Arc systems.**  A planar diagram of cups, caps and through strands on `m` strands is stored as its pairing of
  endpoints `p : ℕ → ℕ`: the bottom end of strand `i` is the point `2i`, the top end `2i + 1`, and `p x` is the
  other end of the arc through `x`.  `init` is the identity diagram (`p (2i) = 2i + 1`).
* **Joining two ends.**  `join a b p` joins the free ends `a`, `b` by a small arc and forgets them: if they are the
  two ends of one arc a circle closes (loop count `1`), otherwise the arcs through `a` and `b` merge into one arc
  from `p a` to `p b`.  `capBelow a b` stacks the diagram on top of a cap-cup pair at the bottom ends `a`, `b`
  (join `a`, `b`, then pair them again by the new cap), keeping count of the circles closed.
* **`runM`, `closeN`, `stateCirclesM`, `sAM`, `sBM`.**  `runM k allA w` stacks the smoothings of the letters of `w`,
  first letter at the bottom (as `TL3.run`): the A-smoothing (`allA = true`) of a positive letter is the identity and
  of a non-positive letter `e_{|l|}`, the cap-cup pair at the bottom ends `2(|l| − 1)`, `2|l|`; the B-smoothing is the
  other one; a letter out of range (`¬ 1 ≤ |l| ≤ k`) acts as the identity.  `closeN r i p` closes strands
  `i, …, i + r − 1` one at a time (joins the top end `2j + 1` to the bottom end `2j`) and counts the circles closed.
  `stateCirclesM k allA w` is the circles closed while stacking plus those closed by the trace closure of all
  `k + 1` strands; `sAM k w`, `sBM k w` are its all-A and all-B values.  Everything is computable, and the values
  are decided by `decide` (examples below).
* **`one_le_sAM`, `one_le_sBM`.**  The pairing stays a fixed-point-free involution of the live ends (`Inv`,
  `inv_join`, `inv_capBelow`, `inv_runM`), so when one strand is left its top end is paired with its bottom end and
  closing it closes a circle (`one_le_closeN`).  No hypothesis on `w`.
* **`sAM_two : sAM 2 w = sA w`, `sBM_two`** for `Valid 2 w`.  The pairing of `runM 2 allA w` agrees on the six
  ends with the diagram of the state of `TL3.run allA w` (`agree_runM`), the circle counts closed on the way are
  the same, and the closure of the diagram of each of the five states of `TL3` closes `TL3.cl` circles.  The step
  and closure tables are checked by `decide`; `capBelow` and `closeN` read the pairing only at live ends
  (`capBelow_congr`, `closeN_congr`).

`Valid` is from `TL/KLJonesM.lean`; `TL3`, `stateCircles`, `sA`, `sB` from `TL3States.lean`.  The circle count
is not related here to the partition calculus of `TL/Match` for general `k` (for `k = 2` that is `LA_one` through
`sAM_two`).  Headlines: `sAM`, `sBM`, `one_le_sAM`, `one_le_sBM`, `sAM_two`, `sBM_two`; also `stateCirclesM`,
`stateCirclesM_two`.
-/

namespace JonesRec.Recon.Le
open JonesRec.TLC (Valid)

namespace ArcM

/-- The identity diagram: the bottom end `2i` of strand `i` is paired with its top end `2i + 1`. -/
def init (z : ℕ) : ℕ := if z % 2 = 0 then z + 1 else z - 1

/-- Join the free ends `a`, `b` of the arc system `p` and forget them: one circle closes when they are the two ends
of one arc; otherwise the arcs through `a` and `b` merge into an arc from `p a` to `p b`. -/
def join (a b : ℕ) (p : ℕ → ℕ) : (ℕ → ℕ) × ℕ :=
  if p a = b then (p, 1) else
    (fun z => if z = p a then p b else if z = p b then p a else p z, 0)

/-- Stack the diagram (with its loop count) on top of the cap-cup pair `e` at the bottom ends `a`, `b`: join `a`,
`b` (the cap), then pair them again (the cup), adding the circles closed. -/
def capBelow (a b : ℕ) (s : (ℕ → ℕ) × ℕ) : (ℕ → ℕ) × ℕ :=
  (fun z => if z = a then b else if z = b then a else (join a b s.1).1 z, s.2 + (join a b s.1).2)

/-- One letter of the smoothed word, stacked below the diagram so far: `e_{|l|}` (the cap-cup pair at the bottom ends
of strands `|l| − 1`, `|l|`) when `l` is in range and the smoothing is not the identity, the identity otherwise.  The
A-smoothing (`allA = true`) of a positive letter is the identity. -/
def step (k : ℕ) (allA : Bool) (l : ℤ) (s : (ℕ → ℕ) × ℕ) : (ℕ → ℕ) × ℕ :=
  if 1 ≤ l.natAbs ∧ l.natAbs ≤ k ∧ decide (0 < l) ≠ allA then
    capBelow (2 * (l.natAbs - 1)) (2 * l.natAbs) s else s

/-- The smoothed word, first letter at the bottom, with the circles closed while stacking. -/
def runM (k : ℕ) (allA : Bool) (w : List ℤ) : (ℕ → ℕ) × ℕ := w.foldr (step k allA) (init, 0)

/-- Close the strands `i, …, i + r − 1` one at a time (join the top end `2j + 1` of strand `j` to its bottom end
`2j`) and count the circles closed. -/
def closeN : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, _, _ => 0
  | r + 1, i, p => (join (2 * i + 1) (2 * i) p).2 + closeN r (i + 1) (join (2 * i + 1) (2 * i) p).1

end ArcM

open ArcM

/-- The number of circles of the Markov closure (`k + 1` strands) of the all-A (`allA = true`) or all-B
(`allA = false`) smoothing of the braid word `w`. -/
def stateCirclesM (k : ℕ) (allA : Bool) (w : List ℤ) : ℕ :=
  (runM k allA w).2 + closeN (k + 1) 0 (runM k allA w).1

/-- The circles of the all-A state of the Markov closure of the `(k + 1)`-braid `w`. -/
def sAM (k : ℕ) (w : List ℤ) : ℕ := stateCirclesM k true w

/-- The circles of the all-B state of the Markov closure of the `(k + 1)`-braid `w`. -/
def sBM (k : ℕ) (w : List ℤ) : ℕ := stateCirclesM k false w

example : sAM 0 [] = 1 := by decide
example : sAM 3 [] = 4 := by decide
example : sAM 2 [1, 2, 1, 2] = 3 ∧ sBM 2 [1, 2, 1, 2] = 1 := by decide
example : sAM 3 [1, -2, 3] = 3 ∧ sBM 3 [1, -2, 3] = 2 := by decide
example : sAM 4 [1, -2, 3, -4, 1, -2, 3, -4] = 5 ∧ sBM 4 [1, -2, 3, -4, 1, -2, 3, -4] = 5 := by decide

/-! ### The circle count is at least one -/

namespace ArcM

/-- `p` is a fixed-point-free involution of the live ends `S`. -/
def Inv (S : ℕ → Prop) (p : ℕ → ℕ) : Prop := ∀ z, S z → S (p z) ∧ p z ≠ z ∧ p (p z) = z

theorem Inv.congr {S S' : ℕ → Prop} {p : ℕ → ℕ} (h : Inv S p) (hS : ∀ z, S' z ↔ S z) : Inv S' p := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := h z ((hS z).1 hz)
  exact ⟨(hS _).2 h1, h2, h3⟩

theorem inv_join {S : ℕ → Prop} {p : ℕ → ℕ} {a b : ℕ} (h : Inv S p) (ha : S a) (hb : S b) (hab : a ≠ b) :
    Inv (fun z => S z ∧ z ≠ a ∧ z ≠ b) (join a b p).1 := by
  obtain ⟨ha1, ha2, ha3⟩ := h a ha
  obtain ⟨hb1, hb2, hb3⟩ := h b hb
  intro z ⟨hz, hza, hzb⟩
  obtain ⟨h1, h2, h3⟩ := h z hz
  unfold join
  split_ifs with hpa <;> grind

theorem inv_capBelow {S : ℕ → Prop} {s : (ℕ → ℕ) × ℕ} {a b : ℕ} (h : Inv S s.1) (ha : S a) (hb : S b)
    (hab : a ≠ b) : Inv S (capBelow a b s).1 := by
  have hj := inv_join h ha hb hab
  intro z hz
  have := hj z
  simp only [capBelow]
  grind

theorem inv_init (N : ℕ) : Inv (· < 2 * N) init := by
  intro z hz
  simp only [init]
  split_ifs <;> omega

theorem inv_runM (k : ℕ) (allA : Bool) (w : List ℤ) : Inv (· < 2 * (k + 1)) (runM k allA w).1 := by
  induction w with
  | nil => exact inv_init (k + 1)
  | cons l w ih =>
    change Inv _ (step k allA l (runM k allA w)).1
    unfold step
    split_ifs with hl
    · exact inv_capBelow ih (by omega) (by omega) (by omega)
    · exact ih

theorem one_le_closeN (r i : ℕ) (hr : 1 ≤ r) (p : ℕ → ℕ) (h : Inv (fun z => 2 * i ≤ z ∧ z < 2 * (i + r)) p) :
    1 ≤ closeN r i p := by
  induction r generalizing i p with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · obtain ⟨⟨h1, h1'⟩, h2, -⟩ := h (2 * i + 1) ⟨by omega, by omega⟩
      have : p (2 * i + 1) = 2 * i := by omega
      simp [closeN, join, this]
    · have hj := inv_join h (a := 2 * i + 1) (b := 2 * i) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
      have := ih (i + 1) hr' _ (hj.congr fun z => by omega)
      simp only [closeN]
      omega

end ArcM

theorem one_le_stateCirclesM (k : ℕ) (allA : Bool) (w : List ℤ) : 1 ≤ stateCirclesM k allA w :=
  (one_le_closeN (k + 1) 0 (by omega) _ ((inv_runM k allA w).congr fun z => by omega)).trans
    (Nat.le_add_left _ _)

theorem one_le_sAM (k : ℕ) (w : List ℤ) : 1 ≤ sAM k w := one_le_stateCirclesM k true w

theorem one_le_sBM (k : ℕ) (w : List ℤ) : 1 ≤ sBM k w := one_le_stateCirclesM k false w

/-! ### Three strands -/

namespace ArcM

/-- The pairing of the six ends of the diagram of a state of `TL3`: `e i j` has its cup at the top ends of
strands `i`, `i + 1`, its cap at the bottom ends of strands `j`, `j + 1`, and a through strand. -/
def enc : TL3 → ℕ → ℕ
  | .one => init
  | .e i j => fun z =>
      if z = 2 * i.val + 1 then 2 * i.val + 3 else if z = 2 * i.val + 3 then 2 * i.val + 1
      else if z = 2 * j.val then 2 * j.val + 2 else if z = 2 * j.val + 2 then 2 * j.val
      else if z % 2 = 1 then 4 - 4 * j.val else 5 - 4 * i.val

/-- `p` agrees with the diagram of `s` on the six ends. -/
def Agree (p : ℕ → ℕ) (s : TL3) : Prop := ∀ z < 6, p z = enc s z

theorem join_congr {N : ℕ} {p q : ℕ → ℕ} {a b : ℕ} (h : ∀ z < N, p z = q z) (ha : a < N) (hb : b < N) :
    (join a b p).2 = (join a b q).2 ∧ ∀ z < N, (join a b p).1 z = (join a b q).1 z := by
  unfold join
  rw [h a ha, h b hb]
  split_ifs
  · exact ⟨rfl, h⟩
  · refine ⟨rfl, fun z hz => ?_⟩
    dsimp only
    split_ifs <;> first | rfl | exact h z hz

theorem capBelow_congr {N : ℕ} {s t : (ℕ → ℕ) × ℕ} {a b : ℕ} (h : ∀ z < N, s.1 z = t.1 z) (ha : a < N)
    (hb : b < N) :
    (capBelow a b s).2 = s.2 + (join a b t.1).2 ∧ ∀ z < N, (capBelow a b s).1 z = (capBelow a b t).1 z := by
  obtain ⟨h1, h2⟩ := join_congr h ha hb
  refine ⟨by simp only [capBelow, h1], fun z hz => ?_⟩
  simp only [capBelow]
  split_ifs
  · rfl
  · rfl
  · exact h2 z hz

theorem closeN_congr (r : ℕ) : ∀ (i : ℕ) (p q : ℕ → ℕ), (∀ z < 2 * (i + r), p z = q z) →
    closeN r i p = closeN r i q := by
  induction r with
  | zero => intros; rfl
  | succ r ih =>
    intro i p q h
    obtain ⟨h1, h2⟩ := join_congr h (a := 2 * i + 1) (b := 2 * i) (by omega) (by omega)
    simp only [closeN, h1]
    congr 1
    exact ih (i + 1) _ _ fun z hz => h2 z (by omega)

/-- The step table: stacking the diagram of `s` on the cap-cup pair at gap `g` gives the diagram of
`s · e g g`, and closes the circles the product table records. -/
theorem capBelow_enc (s : TL3) (g : Fin 2) :
    (join (2 * g.val) (2 * g.val + 2) (enc s)).2 = (TL3.mul s (.e g g)).2 ∧
      Agree (capBelow (2 * g.val) (2 * g.val + 2) (enc s, 0)).1 (TL3.mul s (.e g g)).1 := by
  unfold Agree
  cases s with
  | one => fin_cases g <;> decide
  | e i j => fin_cases i <;> fin_cases j <;> fin_cases g <;> decide

/-- The closure table: the trace closure of the diagram of `s` has `TL3.cl s` circles. -/
theorem closeN_enc (s : TL3) : closeN 3 0 (enc s) = TL3.cl s := by
  cases s with
  | one => decide
  | e i j => fin_cases i <;> fin_cases j <;> decide

theorem agree_runM (allA : Bool) (w : List ℤ) (hv : Valid 2 w) :
    Agree (runM 2 allA w).1 (TL3.run allA w).1 ∧ (runM 2 allA w).2 = (TL3.run allA w).2 := by
  induction w with
  | nil => exact ⟨fun z _ => rfl, rfl⟩
  | cons l w ih =>
    obtain ⟨ih1, ih2⟩ := ih hv.tail
    obtain ⟨hl1, hl2⟩ := hv.head
    change Agree (step 2 allA l (runM 2 allA w)).1 (TL3.step allA l (TL3.run allA w)).1 ∧
      (step 2 allA l (runM 2 allA w)).2 = (TL3.step allA l (TL3.run allA w)).2
    unfold step TL3.step TL3.letter
    by_cases hd : decide (0 < l) = allA
    · have hm : ∀ s : TL3, TL3.mul s .one = (s, 0) := fun s => by cases s <;> rfl
      simp only [hd, ne_eq, not_true_eq_false, and_false, if_false, if_true, hm, add_zero]
      exact ⟨ih1, ih2⟩
    · set g : Fin 2 := TL3.gap l with hg
      have hgv : l.natAbs - 1 = g.val := by
        simp only [hg, TL3.gap]; split_ifs with h2 <;> simp <;> omega
      have hg2 : 2 * l.natAbs = 2 * g.val + 2 := by omega
      simp only [hd, if_false]
      rw [if_pos ⟨hl1, hl2, hd⟩, hgv, hg2]
      obtain ⟨c1, c2⟩ := capBelow_congr (N := 6) (s := runM 2 allA w) (t := (enc (TL3.run allA w).1, 0))
        (a := 2 * g.val) (b := 2 * g.val + 2) (fun z hz => ih1 z hz)
        (by have := g.isLt; omega) (by have := g.isLt; omega)
      obtain ⟨e1, e2⟩ := capBelow_enc (TL3.run allA w).1 g
      refine ⟨fun z hz => (c2 z hz).trans ?_, ?_⟩
      · have := e2 z hz
        simp only [capBelow] at this ⊢
        exact this
      · rw [c1, ih2, e1]

end ArcM

/-- On three strands the circle count is the one of `TL3States.lean`. -/
theorem stateCirclesM_two (allA : Bool) (w : List ℤ) (hv : Valid 2 w) :
    stateCirclesM 2 allA w = stateCircles allA w := by
  obtain ⟨h1, h2⟩ := agree_runM allA w hv
  unfold stateCirclesM stateCircles
  rw [h2, closeN_congr 3 0 _ (enc (TL3.run allA w).1) (fun z hz => h1 z (by omega)), closeN_enc]

theorem sAM_two (w : List ℤ) (hv : Valid 2 w) : sAM 2 w = sA w := stateCirclesM_two true w hv

theorem sBM_two (w : List ℤ) (hv : Valid 2 w) : sBM 2 w = sB w := stateCirclesM_two false w hv

end JonesRec.Recon.Le

#print axioms JonesRec.Recon.Le.one_le_sAM
#print axioms JonesRec.Recon.Le.one_le_sBM
#print axioms JonesRec.Recon.Le.sAM_two
#print axioms JonesRec.Recon.Le.sBM_two
