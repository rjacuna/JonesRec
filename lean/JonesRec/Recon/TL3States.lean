import JonesRec.Recon.LeBand

/-!
# The circle counts `sA`, `sB` of a 3-braid, and the loop totals at colour one

`LeBand.lean` bounds `jonesPoly w n` by `[−|w|n² − 2·LB w n − wr(n²+2n), |w|n² + 2·LA w n − wr(n²+2n)]`, where
`LA w n` and `LB w n` are loop totals of the all-A and all-B reference diagrams of the `n`-cabled, cut braid.  They
are defined through `nloops`, so they cannot be evaluated.  This file introduces the computable numbers they are
compared with, and proves the comparison at colour `n = 1`:

* **`stateCircles`, `sA`, `sB`.**  `sA w` (`sB w`) is the number of circles of the Markov closure (three strands)
  of the all-A (all-B) smoothing of the braid word `w`.  The A-smoothing of a positive letter is the identity and
  that of a non-positive letter is `e`; the B-smoothing is the other one.  A letter `l` acts in the second gap
  (`gap l = 1`) when `|l| = 2` and in the first otherwise, as in `crossR`.  These are computed by a five-state automaton on the
  planar diagrams of the Temperley–Lieb monoid on three strands (`TL3`: the identity and the four diagrams
  `e i j`, a cup at position `i` over a cap at position `j`, that is `e₁, e₂, e₁e₂, e₂e₁`).  The product table
  (`TL3.mul`) closes one loop exactly when a cap meets the cup at the same position (`e_i e_i = δ e_i`);
  the closure has `3` circles for the identity, `2` for `e₁, e₂` and `1` for `e₁e₂, e₂e₁` (`TL3.cl`).  So `sA`,
  `sB` are decidable and can be evaluated (`#eval` at the end of the file).
* **`LA_one : LA w 1 = sA w - 1`, `LB_one : LB w 1 = sB w - 1`**, for every word `w` (knot or not).  Since
  `1 ≤ sA w`, `1 ≤ sB w` (`one_le_sA`, `one_le_sB`), the truncated subtraction is harmless.

**The mathematics.**  At `n = 1` the reference of a cabled letter is the smoothing itself, `1` or `eP 1 p`, and
closes no loop (`crossRef_one`, `crossL_one`).  Every planar diagram met on the way is a word in cups and caps, and
the partition-level relations of `TL/Match/Relations.lean` (the loop, the two zigzags, far commutation of a cap and
a cup) compute every product with its loop count (`TL3.mul_spec`), so the references of the stacked word and their
loops follow the automaton (`cable_spec`).  The cut closes the last two strands (`pcP`, `pcL`): adding a strand
(`wrP`) keeps cups and caps, and the closing cap and cup are commuted or cancelled with the same relations
(`cutL_toP : cutL 1 (toP s) = TL3.cl s - 1`: the kept strand is the one circle not counted).  The bookkeeping uses
diagrams paired with a loop count, stacked by `TL3.mulL` (associative by `nloops_assoc`).  No kernel certificates
or path arguments are needed beyond those already in `TL/Match`.

Mathlib supplies only `Fin`, `Prod` and decidability; the partition calculus (`comp`, `nloops`, `nloops_assoc`,
`comp_assoc'`, `wrP_comp`, `nloops_wrP`, `wrP_idP`, `wrP_cupP`, `wrP_capP`, `nloops_cup`, `loop_comp`, `zig_comp`,
`zag_comp`, `cap_cup_comp`, `cup_cap_comp` and their loop counts) is the project's own (`TL/Match`), and `LA`,
`LB`, `crossRef`, `cableRef`, `pcP`, `pcL`, `cutL` are from `LeBand.lean`.  Headlines: `LA_one`, `LB_one`; also
`stateCircles`, `sA`, `sB`, `TL3.mul_spec`, `cable_spec`, `cutL_toP`.  The general-colour statement
`LA w n = n·(sA w − 1)` is **not** proved here.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.Match

/-! ### The five-state automaton -/

/-- The planar diagrams of the Temperley–Lieb monoid on three strands: the identity, and `e i j`, a cup at
position `i` on top of a cap at position `j` (`e 0 0 = e₁`, `e 1 1 = e₂`, `e 0 1 = e₁e₂`, `e 1 0 = e₂e₁`). -/
inductive TL3 : Type
  | one : TL3
  | e (i j : Fin 2) : TL3
  deriving DecidableEq, Repr

namespace TL3

/-- Stacking `x` on top of `y`: the product diagram and the number of loops closed. -/
def mul : TL3 → TL3 → TL3 × ℕ
  | one, y => (y, 0)
  | e i j, one => (e i j, 0)
  | e i j, e k l => (e i l, if j = k then 1 else 0)

/-- The number of circles of the closure of a diagram. -/
def cl : TL3 → ℕ
  | one => 3
  | e i j => if i = j then 2 else 1

/-- The position of a letter: `1` (the second gap) when `|l| = 2`, `0` otherwise (as in `crossR`). -/
def gap (l : ℤ) : Fin 2 := if l.natAbs = 2 then 1 else 0

/-- The smoothing of a letter: the A-smoothing for `dir = true` (identity for a positive letter, `e` otherwise),
the B-smoothing for `dir = false`. -/
def letter (dir : Bool) (l : ℤ) : TL3 := if decide (0 < l) = dir then one else e (gap l) (gap l)

/-- One step: the state `r` (the word so far, with its loops) stacked on top of the smoothing of `l`. -/
def step (dir : Bool) (l : ℤ) (r : TL3 × ℕ) : TL3 × ℕ :=
  ((mul r.1 (letter dir l)).1, r.2 + (mul r.1 (letter dir l)).2)

/-- The smoothed word, its first letter at the bottom (as in `cableR`), with the loops closed while stacking. -/
def run (dir : Bool) (w : List ℤ) : TL3 × ℕ := w.foldr (step dir) (one, 0)

theorem run_nil (dir : Bool) : run dir [] = (one, 0) := rfl

theorem run_cons (dir : Bool) (l : ℤ) (w : List ℤ) : run dir (l :: w) = step dir l (run dir w) := rfl

theorem one_le_cl (s : TL3) : 1 ≤ cl s := by
  cases s with
  | one => decide
  | e i j => simp only [cl]; split_ifs <;> omega

end TL3

/-- The number of circles of the Markov closure (three strands) of the all-A (`allA = true`) or all-B
(`allA = false`) smoothing of the braid word `w`. -/
def stateCircles (allA : Bool) (w : List ℤ) : ℕ := (TL3.run allA w).2 + (TL3.run allA w).1.cl

/-- The circles of the all-A state of the closed 3-braid `w`. -/
def sA (w : List ℤ) : ℕ := stateCircles true w

/-- The circles of the all-B state of the closed 3-braid `w`. -/
def sB (w : List ℤ) : ℕ := stateCircles false w

theorem one_le_stateCircles (allA : Bool) (w : List ℤ) : 1 ≤ stateCircles allA w :=
  (TL3.one_le_cl _).trans (Nat.le_add_left _ _)

theorem one_le_sA (w : List ℤ) : 1 ≤ sA w := one_le_stateCircles true w

theorem one_le_sB (w : List ℤ) : 1 ≤ sB w := one_le_stateCircles false w

/-! ### Diagrams with a loop count -/

namespace TL3

/-- A partition diagram together with a loop count. -/
abbrev LP (α β : Type*) := Part α β × ℕ

/-- Stacking with loop bookkeeping: `x` on top of `y`, adding the loops the stacking closes. -/
noncomputable def mulL {α β γ : Type*} (x : LP β γ) (y : LP α β) : LP α γ :=
  (comp x.1 y.1, x.2 + y.2 + nloops x.1 y.1)

@[inherit_doc] local infixr:70 " ⊚ " => mulL

theorem mulL_assoc {α β γ δ : Type*} [Finite α] [Finite β] [Finite γ] [Finite δ]
    (x : LP γ δ) (y : LP β γ) (z : LP α β) : (x ⊚ y) ⊚ z = x ⊚ (y ⊚ z) := by
  have h := nloops_assoc x.1 y.1 z.1
  simp only [mulL, comp_assoc', Prod.mk.injEq, true_and]; omega

theorem idl_mulL {α : Type*} (n a : ℕ) (y : LP α (Fin n)) : (idP n, a) ⊚ y = (y.1, a + y.2) := by
  simp [mulL, idP_comp, nloops_idP_left]

theorem mulL_idl {γ : Type*} (n a : ℕ) (x : LP (Fin n) γ) : x ⊚ (idP n, a) = (x.1, x.2 + a) := by
  simp [mulL, comp_idP, nloops_idP_right]

/-- The cup and the cap, with no loops. -/
noncomputable def cu (m i : ℕ) : LP (Fin m) (Fin (m + 2)) := (cupP m i, 0)
noncomputable def ca (m i : ℕ) : LP (Fin (m + 2)) (Fin m) := (capP m i, 0)

theorem cu_mulL {α : Type*} (m i : ℕ) (hi : i ≤ m) (y : LP α (Fin m)) :
    cu m i ⊚ y = (comp (cupP m i) y.1, y.2) := by
  simp [mulL, cu, nloops_cup m i hi]

theorem zagL (n i : ℕ) (hi : i ≤ n) : ca (n + 1) (i + 1) ⊚ cu (n + 1) i = (idP (n + 1), 0) := by
  simp [mulL, cu, ca, zag_comp n i hi, zag_nloops n i hi]

theorem zigL (n i : ℕ) (hi : i ≤ n) : ca (n + 1) i ⊚ cu (n + 1) (i + 1) = (idP (n + 1), 0) := by
  simp [mulL, cu, ca, zig_comp n i hi, zig_loops n i hi]

theorem loopL (n i : ℕ) (hi : i ≤ n) : ca n i ⊚ cu n i = (idP n, 1) := by
  simp [mulL, cu, ca, loop_comp n i hi, loop_nloops n i hi]

/-- A cap to the right of a cup commutes past it. -/
theorem capcupR (n i k : ℕ) (h : i + k ≤ n) :
    ca (n + 2) (i + 2 + k) ⊚ cu (n + 2) i = cu n i ⊚ ca n (i + k) := by
  simp [mulL, cu, ca, cap_cup_comp n i k h, cap_cup_nloops n i k h, nloops_cup n i (by omega)]

/-- A cap to the left of a cup commutes past it. -/
theorem capcupL (n i k : ℕ) (h : i + k ≤ n) :
    ca (n + 2) i ⊚ cu (n + 2) (i + 2 + k) = cu n (i + k) ⊚ ca n i := by
  simp [mulL, cu, ca, cup_cap_comp n i k h, cup_cap_nloops n i k h, nloops_cup n (i + k) h]

/-- A cap over a cup on one strand: one loop at the same position, a zigzag otherwise. -/
theorem ca_cu_one (j k : ℕ) (hj : j ≤ 1) (hk : k ≤ 1) :
    ca 1 j ⊚ cu 1 k = (idP 1, if j = k then 1 else 0) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact loopL 1 0 (by omega)
  · exact zigL 0 0 le_rfl
  · exact zagL 0 0 le_rfl
  · exact loopL 1 1 le_rfl

/-! ### The diagrams of the states -/

/-- The partition diagram of a state. -/
@[implicit_reducible] noncomputable def toP : TL3 → Part (Fin 3) (Fin 3)
  | one => idP 3
  | e i j => comp (cupP 1 i) (capP 1 j)

theorem toLP_e (i j : Fin 2) : ((toP (e i j), 0) : LP (Fin 3) (Fin 3)) = cu 1 i ⊚ ca 1 j := by
  rw [cu_mulL 1 i (by omega)]; rfl

/-- **The product table.**  Stacking the diagrams of two states gives the diagram of their product, and closes
the loops the table records. -/
theorem mulL_toP (x y : TL3) :
    ((toP x, 0) : LP (Fin 3) (Fin 3)) ⊚ (toP y, 0) = (toP (mul x y).1, (mul x y).2) := by
  cases x with
  | one => exact (idl_mulL 3 0 _).trans (by simp [mul])
  | e i j =>
    cases y with
    | one => exact (mulL_idl 3 0 _).trans (by simp [mul])
    | e k l =>
      rw [toLP_e, toLP_e, mulL_assoc, ← mulL_assoc (ca 1 j), ca_cu_one j k (by omega) (by omega), idl_mulL,
        cu_mulL 1 i (by omega)]
      simp only [mul, Fin.val_inj, ca, add_zero]
      rfl

theorem mul_spec (x y : TL3) :
    comp (toP x) (toP y) = toP (mul x y).1 ∧ nloops (toP x) (toP y) = (mul x y).2 := by
  have h := mulL_toP x y
  simp only [mulL, Prod.mk.injEq, zero_add] at h
  exact h

end TL3

open TL3

@[inherit_doc] local infixr:70 " ⊚ " => TL3.mulL

/-! ### The references at colour one follow the automaton -/

/-- At `n = 1` the reference of a cabled letter is its smoothing. -/
theorem crossRef_one (dir : Bool) (l : ℤ) : crossRef dir 1 l = toP (letter dir l) := by
  simp only [crossRef, XabRef, sOverRef, idP_comp, comp_idP, xRef, letter, add_zero]
  by_cases h : decide (0 < l) = dir
  · simp only [h, if_true]; rfl
  · simp only [h, if_false, toP, gap]
    by_cases hl : l.natAbs = 2
    · simp only [hl, if_true]; rfl
    · simp only [hl, if_false]; rfl

/-- At `n = 1` the reference of a cabled letter closes no loop. -/
theorem crossL_one (dir : Bool) (l : ℤ) : crossL dir 1 l = 0 := by
  simp [crossL, XabL, sOverL, XabRef, sOverRef, nloops_idP_left, nloops_idP_right]

/-- **The stacked references at colour one.**  The reference of the cabled braid is the diagram of the automaton's
state, and its loops are the automaton's count. -/
theorem cable_spec (dir : Bool) :
    ∀ w : List ℤ, cableRef dir 1 w = toP (run dir w).1 ∧ cableL dir 1 w = (run dir w).2
  | [] => ⟨rfl, rfl⟩
  | l :: w => by
    obtain ⟨h1, h2⟩ := cable_spec dir w
    obtain ⟨m1, m2⟩ := mul_spec (run dir w).1 (letter dir l)
    refine ⟨?_, ?_⟩
    · rw [cableRef, h1, crossRef_one, m1, run_cons, step]
    · rw [cableL, h2, crossL_one, h1, crossRef_one, m2, run_cons, step, add_zero]

/-! ### The cut at colour one -/

namespace TL3

/-- Closing the last strand, with loop bookkeeping. -/
theorem pc_spec {m : ℕ} (A : Part (Fin (m + 1)) (Fin (m + 1))) :
    ca m m ⊚ ((wrP A, 0) ⊚ cu m m) = (pcP A, pcL A) := by
  simp [mulL, ca, cu, pcP, pcL]

/-- At `n = 1` the cut closes strand `3`, then strand `2`. -/
theorem cutL_one (A : Part (Fin 3) (Fin 3)) :
    cutL 1 A = pcL (m := 2) A + pcL (m := 1) (pcP (m := 2) A) := rfl

/-- The cut at colour one, from the two closings computed with loop bookkeeping. -/
theorem cutL_of (A : Part (Fin 3) (Fin 3)) {B : Part (Fin 2) (Fin 2)} {C : Part (Fin 1) (Fin 1)} {k1 k2 : ℕ}
    (h1 : ca 2 2 ⊚ ((wrP A, 0) ⊚ cu 2 2) = (B, k1)) (h2 : ca 1 1 ⊚ ((wrP B, 0) ⊚ cu 1 1) = (C, k2)) :
    cutL 1 A = k1 + k2 := by
  have e1 := (pc_spec (m := 2) A).symm.trans h1
  have e2 := (pc_spec (m := 1) B).symm.trans h2
  simp only [Prod.mk.injEq] at e1 e2
  rw [cutL_one, e1.2, e1.1, e2.2]

/-- `e` on two strands: a cup over a cap. -/
@[implicit_reducible] noncomputable def e2P : Part (Fin 2) (Fin 2) := comp (cupP 0 0) (capP 0 0)

theorem wr_e (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    ((wrP (comp (cupP 1 i) (capP 1 j)), 0) : LP (Fin 4) (Fin 4)) = cu 2 i ⊚ ca 2 j := by
  rw [← wrP_comp, wrP_cupP 1 i hi, wrP_capP 1 j hj, cu_mulL 2 i (by omega)]; rfl

theorem wr_e2 : ((wrP e2P, 0) : LP (Fin 3) (Fin 3)) = cu 1 0 ⊚ ca 1 0 := by
  rw [e2P, ← wrP_comp, wrP_cupP 0 0 le_rfl, wrP_capP 0 0 le_rfl, cu_mulL 1 0 (by omega)]; rfl

theorem stage2_e2 : ca 1 1 ⊚ ((wrP e2P, 0) ⊚ cu 1 1) = (idP 1, 0) := by
  rw [wr_e2, mulL_assoc, ← mulL_assoc (ca 1 1), zagL 0 0 le_rfl, zigL 0 0 le_rfl, idl_mulL]; rfl

theorem stage2_id : ca 1 1 ⊚ ((wrP (idP 2), 0) ⊚ cu 1 1) = (idP 1, 1) := by
  rw [wrP_idP, idl_mulL]; exact loopL 1 1 le_rfl

theorem stage1_one : ca 2 2 ⊚ ((wrP (idP 3), 0) ⊚ cu 2 2) = (idP 2, 1) := by
  rw [wrP_idP, idl_mulL]; exact loopL 2 2 le_rfl

theorem ca22_cu20 : ca 2 2 ⊚ cu 2 0 = cu 0 0 ⊚ ca 0 0 := capcupR 0 0 0 le_rfl
theorem ca20_cu22 : ca 2 0 ⊚ cu 2 2 = cu 0 0 ⊚ ca 0 0 := capcupL 0 0 0 le_rfl

theorem stage1_e (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    ca 2 2 ⊚ ((wrP (comp (cupP 1 i) (capP 1 j)), 0) ⊚ cu 2 2) =
      (if i = 1 ∧ j = 1 then idP 2 else e2P, if i = 0 ∧ j = 0 then 1 else 0) := by
  rw [wr_e i j hi hj, mulL_assoc, ← mulL_assoc (ca 2 2)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · rw [ca22_cu20, ca20_cu22, mulL_assoc, ← mulL_assoc (ca 0 0), loopL 0 0 le_rfl, idl_mulL, cu_mulL 0 0 le_rfl]; rfl
  · rw [ca22_cu20, zigL 1 1 le_rfl, mulL_idl, cu_mulL 0 0 le_rfl]; rfl
  · rw [zagL 1 1 le_rfl, ca20_cu22, idl_mulL, cu_mulL 0 0 le_rfl]; rfl
  · rw [zagL 1 1 le_rfl, zigL 1 1 le_rfl, idl_mulL]; rfl

end TL3

/-- **The cut at colour one**: it closes all circles of the closure but the one through the kept strand. -/
theorem cutL_toP (s : TL3) : cutL 1 (toP s) = s.cl - 1 := by
  cases s with
  | one => exact (cutL_of _ stage1_one stage2_id).trans rfl
  | e i j =>
    change cutL 1 (comp (cupP 1 i) (capP 1 j)) = cl (e i j) - 1
    have hi := i.isLt
    have hj := j.isLt
    by_cases h11 : (i : ℕ) = 1 ∧ (j : ℕ) = 1
    · have h := stage1_e i j (by omega) (by omega)
      rw [if_pos h11, if_neg (by omega)] at h
      rw [cutL_of _ h stage2_id, cl, if_pos (Fin.ext (by omega))]
    · have h := stage1_e i j (by omega) (by omega)
      rw [if_neg h11] at h
      rw [cutL_of _ h stage2_e2, cl]
      by_cases h00 : (i : ℕ) = 0 ∧ (j : ℕ) = 0
      · rw [if_pos h00, if_pos (Fin.ext (by omega))]
      · rw [if_neg h00]
        by_cases hij : i = j
        · exact absurd hij (fun h => by have := congrArg Fin.val h; omega)
        · rw [if_neg hij]

/-! ### The loop totals at colour one -/

theorem loops_one (dir : Bool) (w : List ℤ) :
    cableL dir 1 w + cutL 1 (cableRef dir 1 w) = stateCircles dir w - 1 := by
  obtain ⟨h1, h2⟩ := cable_spec dir w
  rw [h2, h1, cutL_toP, stateCircles]
  have := one_le_cl (run dir w).1
  omega

/-- **`LA` at colour one.**  The loops of the all-A reference of the cut 1-cabled braid are `sA w − 1`: every
circle of the all-A state of the closure except the one through the kept strand. -/
theorem LA_one (w : List ℤ) : LA w 1 = sA w - 1 := loops_one true w

/-- **`LB` at colour one.** -/
theorem LB_one (w : List ℤ) : LB w 1 = sB w - 1 := loops_one false w

/-! ### Sanity values

`3_1` as `σ₁³σ₂`, the same knot as `σ₁σ₂σ₁σ₂`, `4_1` as `σ₁σ₂⁻¹σ₁σ₂⁻¹`, and the stored `8_5`, `8_10` words. -/

example : (sA [1, 1, 1, 2], sB [1, 1, 1, 2]) = (3, 3) := by decide
example : (sA [1, 2, 1, 2], sB [1, 2, 1, 2]) = (3, 1) := by decide
example : (sA [1, -2, 1, -2], sB [1, -2, 1, -2]) = (3, 3) := by decide
example : (sA [-1, 2, 2, 2, -1, 2, 2, 2], sB [-1, 2, 2, 2, -1, 2, 2, 2]) = (3, 7) := by decide
example : (sA [-1, -1, -1, 2, -1, -1, 2, 2], sB [-1, -1, -1, 2, -1, -1, 2, 2]) = (6, 4) := by decide

end JonesRec.Recon

#print axioms JonesRec.Recon.LA_one
#print axioms JonesRec.Recon.LB_one
#print axioms JonesRec.Recon.TL3.mul_spec
#print axioms JonesRec.Recon.cable_spec
#print axioms JonesRec.Recon.cutL_toP
