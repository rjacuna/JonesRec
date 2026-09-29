import JonesRec.Engine.Algorithm
import JonesRec.TL.KLJonesM

/-!
# Plats: the data of the general plat engine

A **plat** on `2b` strands is a braid word `w` in `σ₁^{±1}, …, σ_{2b−1}^{±1}` closed by `b` cups under it and `b`
caps over it, each set of cups a non-crossing perfect pairing of the positions `1, …, 2b`.  `skein/modjones.py`'s
`plat_closure_general` evaluates the coloured Jones invariant of such a diagram; `Engine/Plat/Algorithm.lean`
mirrors it.  This file holds the combinatorial data: the plat itself, the cup plans the engine peels, the
components of the closure and its writhe.

* **Plats.**  `Plat` has the bridge number `b`, the word, and the bottom and top pairings as lists of pairs of
  positions.  `nested m = [(1, 2m), (2, 2m−1), …, (m, m+1)]` and `Plat.ofBraid m w = ⟨m, w, nested m, nested m⟩`:
  the Markov closure of an `m`-braid, drawn with its return strands on the right, is this plat, with the same word
  and the same crossings.
* **Cup plans.**  `planOf L p` peels a pairing of `1, …, L` as `cup_plan` does: find the leftmost pair of adjacent
  remaining positions that `p` pairs, record its index `j` among the remaining positions, remove it, repeat.  The
  list of indices is the **insertion plan** the engine uses (`cupVec`): its head is the first cup peeled, i.e. the
  last one inserted, after cable `j`.  `PlanOK` says each index is at most twice the number of cups still to
  insert.  `planOf_spec`: a successful peel gives a `PlanOK` plan with `2 · length = L`; `planOf_nested`: the
  nested pairing peels to `nestedPlan m = [m−1, …, 1, 0]`.  `IsNCPairing L p` asks that `p` have `L / 2` pairs and
  that the peel succeed, which is the Python's test (`cup_plan` does not raise).
* **The closure as a permutation.**  `swapPos l` is the move of a position through the letter `l`, `thru w` the
  position at the top of the strand starting at a bottom position, `thruInv w` its inverse (`thruInv_thru`), and
  `partner p i` the position paired with `i`.  Going up from bottom position `s`, over the top at `thru w s`, along
  the cap and down to the bottom, then through the cup, one arrives going up at `retMap P s`.  The definitions rest
  on this picture: a component of the closure is traversed upward at the bottom positions of one `retMap`-orbit in
  one orientation and of another orbit in the other, so `platComponents P` is half the number of orbits on
  `1, …, 2b`, each orbit counted by its least element (`orbitMin`, taken over the first `2b + 1` iterates).  The
  picture is not a theorem here; for nested plats the count is proved below, and `Engine/Plat/Check.lean` compares
  all of these functions with the Python walk on the stored bridge presentations and on random plats.
* **Orientation and writhe.**  The Python walk (`plat_traverse`) starts each component at its least bottom
  position, going up.  Accordingly `upAt P s` (bottom position `s` is traversed upward) holds when the least element
  of the orbit of `s` is below that of the orbit of its cup partner.  A segment inherits the orientation of the
  bottom position of its strand, reached by `thruInv` of the letters below it.  `platWrithe P` sums, over the
  letters, the sign of the letter times `+1` when the two strands it crosses run the same way and `−1` otherwise
  (`plat_writhe_general`); `platAnti P` counts the letters of the second kind, `loopsBT P` is the component count of
  the pairings alone (the empty word), and `letterSum P` is the exponent sum.
* **Scope.**  `IsPlat P`: `b ≥ 1`, every letter in `1, …, 2b − 1`, both pairings `IsNCPairing`.  `IsPlatKnot P`:
  also one component.  Both are decidable.

**Markov closures** (headlines).  For a word `w` on `k + 1` strands (`TLC.Valid k w`):
* `platWrithe_ofBraid`: `platWrithe (Plat.ofBraid (k + 1) w) = Engine.writhe w`.  Every braid strand runs upward
  and every return strand downward, so each letter crosses two upward strands.
* `isPlatKnot_ofBraid`: if moreover `TLC.IsKnotWordM k w`, the nested plat is a knot.  On `1, …, k + 1` the return
  map is the word's permutation, on `k + 2, …, 2k + 2` it is conjugate to the inverse permutation, and a full cycle
  gives one orbit on each side.

Mathlib supplies `Equiv.Perm.SameCycle` and `SameCycle.exists_pow_eq` (a point of a cycle is reached within
`#support + 1` steps); the rest is list and arithmetic bookkeeping.
-/

namespace JonesRec.Engine

/-- A plat on `2b` strands: the word (letters `±j`, `1 ≤ j ≤ 2b − 1`) and the cups under it (`bot`) and the caps
over it (`top`), as pairs of positions in `1, …, 2b`. -/
structure Plat where
  b : ℕ
  word : List ℤ
  bot : List (ℕ × ℕ)
  top : List (ℕ × ℕ)
deriving DecidableEq, Repr

end JonesRec.Engine

namespace JonesRec.Engine.Plat

open TLC

/-- The index of the last cable, `2b − 1` (the strand-count index `NS n P.k` of `2b` cables). -/
def k (P : Plat) : ℕ := 2 * P.b - 1

/-- The nested pairing `(i, 2m + 1 − i)`, `i = 1, …, m`, of `1, …, 2m`. -/
def nested (m : ℕ) : List (ℕ × ℕ) := (List.range m).map fun i => (i + 1, 2 * m - i)

/-- The Markov closure of the `m`-braid `w`, drawn as a plat on `2m` strands with nested cups and caps. -/
def ofBraid (m : ℕ) (w : List ℤ) : Plat := ⟨m, w, nested m, nested m⟩

/-! ### Cup plans -/

/-- `p` pairs `a` with `c` (in either order). -/
def isPair (p : List (ℕ × ℕ)) (a c : ℕ) : Bool :=
  p.any fun q => (q.1 == a && q.2 == c) || (q.1 == c && q.2 == a)

/-- The index of the leftmost pair of adjacent entries of `pos` that `p` pairs. -/
def findAdj (p : List (ℕ × ℕ)) : List ℕ → Option ℕ
  | a :: c :: rest => if isPair p a c then some 0 else (findAdj p (c :: rest)).map (· + 1)
  | _ => none

/-- Remove the entries at indices `j`, `j + 1`. -/
def dropPair (j : ℕ) (pos : List ℕ) : List ℕ := pos.take j ++ pos.drop (j + 2)

/-- Peel adjacent pairs of `p` off the remaining positions `pos`, leftmost first (`cup_plan`); `none` when no
remaining adjacent pair is paired, or when the fuel runs out. -/
def peel (p : List (ℕ × ℕ)) : ℕ → List ℕ → Option (List ℕ)
  | _, [] => some []
  | 0, _ :: _ => none
  | f + 1, a :: pos =>
    match findAdj p (a :: pos) with
    | none => none
    | some j => (peel p f (dropPair j (a :: pos))).map (j :: ·)

/-- The insertion plan of a pairing of `1, …, L`: the peel indices, first peeled first. -/
def planOf (L : ℕ) (p : List (ℕ × ℕ)) : Option (List ℕ) := peel p L (List.range' 1 L)

/-- The insertion plan, `[]` when the peel fails. -/
def cupPlan (L : ℕ) (p : List (ℕ × ℕ)) : List ℕ := (planOf L p).getD []

/-- A valid insertion plan: the head goes after one of the `2 · (length of the tail)` cables already present. -/
def PlanOK : List ℕ → Prop
  | [] => True
  | m :: plan => m ≤ 2 * plan.length ∧ PlanOK plan

instance instDecidablePlanOK : (plan : List ℕ) → Decidable (PlanOK plan)
  | [] => isTrue trivial
  | m :: plan =>
    have := instDecidablePlanOK plan
    inferInstanceAs (Decidable (m ≤ 2 * plan.length ∧ PlanOK plan))

/-- The plan of the nested pairing on `2m` positions: cups after cables `m − 1, …, 1, 0`. -/
def nestedPlan (m : ℕ) : List ℕ := (List.range m).reverse

/-- A non-crossing perfect pairing of `1, …, L`: `L / 2` pairs, and the peel succeeds. -/
def IsNCPairing (L : ℕ) (p : List (ℕ × ℕ)) : Bool := p.length * 2 == L && (planOf L p).isSome

theorem findAdj_le (p : List (ℕ × ℕ)) : ∀ (pos : List ℕ) (j : ℕ), findAdj p pos = some j → j + 2 ≤ pos.length
  | a :: c :: rest, j, h => by
    simp only [findAdj] at h
    split_ifs at h with h1
    · cases h; simp
    · obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 h
      have := findAdj_le p (c :: rest) j' hj'
      simp only [List.length_cons] at this ⊢; omega
  | [], j, h => by simp [findAdj] at h
  | [_], j, h => by simp [findAdj] at h

theorem length_dropPair {j : ℕ} {pos : List ℕ} (h : j + 2 ≤ pos.length) :
    (dropPair j pos).length + 2 = pos.length := by
  simp [dropPair, List.length_take, List.length_drop]; omega

theorem peel_nil (p : List (ℕ × ℕ)) (f : ℕ) : peel p f [] = some [] := by cases f <;> rfl

theorem peel_spec (p : List (ℕ × ℕ)) :
    ∀ (f : ℕ) (pos plan : List ℕ), peel p f pos = some plan → PlanOK plan ∧ 2 * plan.length = pos.length
  | f, [], plan, h => by rw [peel_nil] at h; cases h; exact ⟨trivial, rfl⟩
  | 0, _ :: _, plan, h => by simp [peel] at h
  | f + 1, a :: pos, plan, h => by
    simp only [peel] at h
    split at h
    · cases h
    · rename_i j hj
      obtain ⟨plan', hp', rfl⟩ := Option.map_eq_some_iff.1 h
      have h1 := findAdj_le p _ j hj
      have h2 := length_dropPair h1
      obtain ⟨hok, hlen⟩ := peel_spec p f _ plan' hp'
      refine ⟨⟨by omega, hok⟩, ?_⟩
      simp only [List.length_cons] at h1 h2 ⊢; omega

/-- **A successful peel is a valid plan** with one cup per two positions. -/
theorem planOf_spec {L : ℕ} {p : List (ℕ × ℕ)} {plan : List ℕ} (h : planOf L p = some plan) :
    PlanOK plan ∧ 2 * plan.length = L := by
  have := peel_spec p L _ plan h
  simpa using this

theorem cupPlan_spec {L : ℕ} {p : List (ℕ × ℕ)} (h : IsNCPairing L p = true) :
    planOf L p = some (cupPlan L p) ∧ PlanOK (cupPlan L p) ∧ 2 * (cupPlan L p).length = L := by
  simp only [IsNCPairing, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨plan, hp⟩ := Option.isSome_iff_exists.1 h.2
  have hc : cupPlan L p = plan := by simp [cupPlan, hp]
  rw [hc]
  exact ⟨hp, planOf_spec hp⟩

theorem planOK_nested : ∀ m, PlanOK (nestedPlan m)
  | 0 => trivial
  | m + 1 => by
    have h : nestedPlan (m + 1) = m :: nestedPlan m := by simp [nestedPlan, List.range_succ]
    rw [h]
    refine ⟨?_, planOK_nested m⟩
    simp [nestedPlan]; omega

theorem length_nestedPlan (m : ℕ) : (nestedPlan m).length = m := by simp [nestedPlan]

/-- No run of `c + 1` consecutive positions contains a pair: the search passes over it. -/
theorem findAdj_range' (p : List (ℕ × ℕ)) (rest : List ℕ) :
    ∀ (c s : ℕ), (∀ t < c, isPair p (s + t) (s + t + 1) = false) →
      findAdj p (List.range' s (c + 1) ++ rest) = (findAdj p ((s + c) :: rest)).map (· + c)
  | 0, s, _ => by simp
  | c + 1, s, h => by
    have e : List.range' s (c + 1 + 1) ++ rest = s :: (s + 1) :: (List.range' (s + 2) c ++ rest) := by
      simp [List.range'_succ]
    have e' : List.range' (s + 1) (c + 1) ++ rest = (s + 1) :: (List.range' (s + 2) c ++ rest) := by
      simp [List.range'_succ]
    rw [e, findAdj, if_neg (by simpa using h 0 (by omega)), ← e',
      findAdj_range' p rest c (s + 1) (fun t ht => by
        have := h (t + 1) (by omega); rwa [show s + (t + 1) = s + 1 + t by omega] at this),
      Option.map_map, show s + 1 + c = s + (c + 1) by omega]
    congr 1

theorem isPair_nested_adj (m a : ℕ) (ha : a ≠ m) : isPair (nested m) a (a + 1) = false := by
  simp only [isPair, nested, List.any_map, List.any_eq_false, List.mem_range, Function.comp_apply,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and]
  intro i hi
  exact ⟨fun h1 h2 => by omega, fun h1 h2 => by omega⟩

theorem isPair_nested (m r : ℕ) (hr : r < m) : isPair (nested m) (r + 1) (2 * m - r) = true := by
  simp only [isPair, nested, List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨r, hr, Or.inl ⟨rfl, rfl⟩⟩

theorem peel_nested (m : ℕ) : ∀ r, r ≤ m → ∀ f, r ≤ f →
    peel (nested m) f (List.range' 1 r ++ List.range' (2 * m + 1 - r) r) = some (List.range r).reverse
  | 0, _, f, _ => by simp [peel_nil]
  | r + 1, hr, f + 1, hf => by
    have e : List.range' 1 (r + 1) ++ List.range' (2 * m + 1 - (r + 1)) (r + 1) =
        1 :: (List.range' 2 r ++ List.range' (2 * m - r) (r + 1)) := by
      rw [show 2 * m + 1 - (r + 1) = 2 * m - r by omega]; simp [List.range'_succ]
    have hfind : findAdj (nested m) (List.range' 1 (r + 1) ++ List.range' (2 * m - r) (r + 1)) = some r := by
      rw [findAdj_range' _ _ r 1 (fun t ht => isPair_nested_adj m _ (by omega))]
      have : List.range' (2 * m - r) (r + 1) = (2 * m - r) :: List.range' (2 * m - r + 1) r := by
        simp [List.range'_succ]
      rw [this, findAdj, if_pos (by rw [show 1 + r = r + 1 by omega]; exact isPair_nested m r (by omega))]
      simp
    have hdrop : dropPair r (List.range' 1 (r + 1) ++ List.range' (2 * m - r) (r + 1)) =
        List.range' 1 r ++ List.range' (2 * m + 1 - r) r := by
      have e2 : List.range' 1 (r + 1) ++ List.range' (2 * m - r) (r + 1) =
          List.range' 1 r ++ ((r + 1) :: (2 * m - r) :: List.range' (2 * m - r + 1) r) := by
        rw [List.range'_concat]; simp [List.range'_succ]; omega
      rw [e2, dropPair, List.take_left' (by simp), List.drop_append, List.length_range',
        List.drop_eq_nil_of_le (by simp), List.nil_append, show r + 2 - r = 2 by omega]
      simp only [List.drop_succ_cons, List.drop_zero]
      rw [show 2 * m - r + 1 = 2 * m + 1 - r by omega]
    rw [show 2 * m + 1 - (r + 1) = 2 * m - r by omega] at e ⊢
    rw [e, peel, ← e, hfind]
    simp only
    rw [hdrop, peel_nested m r (by omega) f (by omega)]
    simp [List.range_succ]

/-- **The nested pairing peels to the nested plan.** -/
theorem planOf_nested (m : ℕ) : planOf (2 * m) (nested m) = some (nestedPlan m) := by
  have := peel_nested m m le_rfl (2 * m) (by omega)
  rw [show 2 * m + 1 - m = 1 + 1 * m by omega, List.range'_append, show m + m = 2 * m by omega] at this
  exact this

theorem cupPlan_nested (m : ℕ) : cupPlan (2 * m) (nested m) = nestedPlan m := by
  simp [cupPlan, planOf_nested]

theorem isNCPairing_nested (m : ℕ) : IsNCPairing (2 * m) (nested m) = true := by
  rw [IsNCPairing, planOf_nested]
  simp [nested, Nat.mul_comm]

/-! ### The closure as a permutation of the bottom positions -/

/-- The position after the letter `l`: `|l|` and `|l| + 1` are exchanged. -/
def swapPos (l : ℤ) (x : ℕ) : ℕ := if x = l.natAbs then l.natAbs + 1 else if x = l.natAbs + 1 then l.natAbs else x

/-- The top position of the strand starting at bottom position `x` (first letter first). -/
def thru (w : List ℤ) (x : ℕ) : ℕ := w.foldl (fun x l => swapPos l x) x

/-- The bottom position of the strand ending at top position `x`. -/
def thruInv (w : List ℤ) (x : ℕ) : ℕ := w.foldr swapPos x

/-- The position paired with `i` (the first pair containing it; `i` itself when there is none). -/
def partner (p : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (p.filterMap fun q => if q.1 = i then some q.2 else if q.2 = i then some q.1 else none).headD i

/-- Up from bottom position `s`, along the cap, down, and through the cup: the next bottom position traversed
upward. -/
def retMap (P : Plat) (s : ℕ) : ℕ := partner P.bot (thruInv P.word (partner P.top (thru P.word s)))

/-- The least of `s, f s, …, f^[L] s`. -/
def orbitMin (f : ℕ → ℕ) (L s : ℕ) : ℕ := ((List.range (L + 1)).map fun t => f^[t] s).foldl min s

/-- The number of `s ∈ 1, …, L` that are least in their orbit. -/
def orbitCount (f : ℕ → ℕ) (L : ℕ) : ℕ := ((List.range' 1 L).filter fun s => orbitMin f L s == s).length

/-- The number of components of the closure: half the number of `retMap`-orbits. -/
def platComponents (P : Plat) : ℕ := orbitCount (retMap P) (2 * P.b) / 2

/-- Bottom position `s` is traversed upward in the Python walk's orientation. -/
def upAt (P : Plat) (s : ℕ) : Bool :=
  decide (orbitMin (retMap P) (2 * P.b) s < orbitMin (retMap P) (2 * P.b) (partner P.bot s))

/-- The two strands at positions `j`, `j + 1` above the letters `pre` run the same way. -/
def sameDir (P : Plat) (pre : List ℤ) (j : ℕ) : Bool := upAt P (thruInv pre j) == upAt P (thruInv pre (j + 1))

/-- The writhe of the closure in the walk's orientation (`plat_writhe_general`). -/
def platWrithe (P : Plat) : ℤ :=
  ((List.range P.word.length).map fun i =>
    (if 0 < P.word.getD i 0 then (1 : ℤ) else -1) *
      (if sameDir P (P.word.take i) (P.word.getD i 0).natAbs then 1 else -1)).sum

/-- The number of letters crossing two strands that run opposite ways. -/
def platAnti (P : Plat) : ℕ :=
  ((List.range P.word.length).filter fun i => !sameDir P (P.word.take i) (P.word.getD i 0).natAbs).length

/-- The number of circles of the two pairings alone. -/
def loopsBT (P : Plat) : ℕ := platComponents { P with word := [] }

/-- The exponent sum of the word. -/
def letterSum (P : Plat) : ℤ := Engine.writhe P.word

/-- A plat: at least one cup, letters in range, non-crossing perfect pairings. -/
def IsPlat (P : Plat) : Prop :=
  1 ≤ P.b ∧ (∀ l ∈ P.word, 1 ≤ l.natAbs ∧ l.natAbs ≤ 2 * P.b - 1) ∧
    IsNCPairing (2 * P.b) P.bot = true ∧ IsNCPairing (2 * P.b) P.top = true

/-- A plat whose closure is a knot. -/
def IsPlatKnot (P : Plat) : Prop := IsPlat P ∧ platComponents P = 1

instance : DecidablePred IsPlat := fun P => by unfold IsPlat; infer_instance
instance : DecidablePred IsPlatKnot := fun P => by unfold IsPlatKnot; infer_instance

-- `4_1` as a 4-plat (`cont_frac_odd` of `BRIDGE['4_1']`) and `9_42` as a 6-plat (its stored bridge presentation)
-- are plat knots, and so is `8_5` drawn as a nested 6-plat.
example : IsPlatKnot ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ := by decide
example : IsPlatKnot ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩ := by
  decide
example : IsPlatKnot (ofBraid 3 [-1, 2, 2, 2, -1, 2, 2, 2]) := by decide
example : platWrithe ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩ = 1 := by
  decide
-- A two-component plat, a crossing pairing and an out-of-range letter are refused.
example : ¬ IsPlatKnot ⟨3, [-1, 5], [(1, 4), (2, 3), (5, 6)], [(1, 4), (2, 3), (5, 6)]⟩ := by decide
example : ¬ IsPlat ⟨2, [2], [(1, 3), (2, 4)], [(1, 2), (3, 4)]⟩ := by decide
example : ¬ IsPlat ⟨2, [4], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ := by decide

/-! ### Markov closures: writhe and components of the nested plat -/

section Markov

theorem thru_cons (l : ℤ) (w : List ℤ) (x : ℕ) : thru (l :: w) x = thru w (swapPos l x) := rfl
theorem thruInv_cons (l : ℤ) (w : List ℤ) (x : ℕ) : thruInv (l :: w) x = swapPos l (thruInv w x) := rfl

theorem swapPos_swapPos (l : ℤ) (x : ℕ) : swapPos l (swapPos l x) = x := by
  unfold swapPos; split_ifs <;> omega

/-- `thruInv` undoes `thru`. -/
theorem thruInv_thru : ∀ (w : List ℤ) (x : ℕ), thruInv w (thru w x) = x
  | [], _ => rfl
  | l :: w, x => by rw [thru_cons, thruInv_cons, thruInv_thru w, swapPos_swapPos]

theorem swapPos_mem {k : ℕ} {l : ℤ} (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) {x : ℕ} (hx : 1 ≤ x ∧ x ≤ k + 1) :
    1 ≤ swapPos l x ∧ swapPos l x ≤ k + 1 := by
  unfold swapPos; split_ifs <;> omega

theorem swapPos_high {k : ℕ} {l : ℤ} (hl : l.natAbs ≤ k) {x : ℕ} (hx : k + 1 < x) : swapPos l x = x := by
  unfold swapPos; split_ifs <;> omega

theorem thru_mem {k : ℕ} : ∀ {w : List ℤ}, Valid k w → ∀ {x : ℕ}, 1 ≤ x ∧ x ≤ k + 1 →
    1 ≤ thru w x ∧ thru w x ≤ k + 1
  | [], _, _, hx => hx
  | _ :: _, hv, _, hx => by rw [thru_cons]; exact thru_mem hv.tail (swapPos_mem hv.head hx)

theorem thruInv_mem {k : ℕ} : ∀ {w : List ℤ}, Valid k w → ∀ {x : ℕ}, 1 ≤ x ∧ x ≤ k + 1 →
    1 ≤ thruInv w x ∧ thruInv w x ≤ k + 1
  | [], _, _, hx => hx
  | _ :: _, hv, _, hx => by rw [thruInv_cons]; exact swapPos_mem hv.head (thruInv_mem hv.tail hx)

theorem thru_high {k : ℕ} : ∀ {w : List ℤ}, Valid k w → ∀ {x : ℕ}, k + 1 < x → thru w x = x
  | [], _, _, _ => rfl
  | _ :: _, hv, _, hx => by rw [thru_cons, swapPos_high hv.head.2 hx]; exact thru_high hv.tail hx

theorem thruInv_high {k : ℕ} : ∀ {w : List ℤ}, Valid k w → ∀ {x : ℕ}, k + 1 < x → thruInv w x = x
  | [], _, _, _ => rfl
  | _ :: _, hv, _, hx => by rw [thruInv_cons, thruInv_high hv.tail hx, swapPos_high hv.head.2 hx]

theorem thruInv_iter_mem {k : ℕ} {w : List ℤ} (hv : Valid k w) {x : ℕ} (hx : 1 ≤ x ∧ x ≤ k + 1) :
    ∀ t, 1 ≤ (thruInv w)^[t] x ∧ (thruInv w)^[t] x ≤ k + 1
  | 0 => hx
  | t + 1 => by rw [Function.iterate_succ_apply']; exact thruInv_mem hv (thruInv_iter_mem hv hx t)

theorem thru_iter_mem {k : ℕ} {w : List ℤ} (hv : Valid k w) {x : ℕ} (hx : 1 ≤ x ∧ x ≤ k + 1) :
    ∀ t, 1 ≤ (thru w)^[t] x ∧ (thru w)^[t] x ≤ k + 1
  | 0 => hx
  | t + 1 => by rw [Function.iterate_succ_apply']; exact thru_mem hv (thru_iter_mem hv hx t)

/-- `partner p i = j` when some pair contains `i` and every pair containing `i` pairs it with `j`. -/
theorem partner_eq {p : List (ℕ × ℕ)} {i j : ℕ} (hall : ∀ q ∈ p, (q.1 = i → q.2 = j) ∧ (q.2 = i → q.1 = j))
    (hex : ∃ q ∈ p, q.1 = i ∨ q.2 = i) : partner p i = j := by
  unfold partner
  set L := p.filterMap fun q => if q.1 = i then some q.2 else if q.2 = i then some q.1 else none with hL
  have hmem : ∀ a ∈ L, a = j := by
    intro a ha
    rw [hL, List.mem_filterMap] at ha
    obtain ⟨q, hq, hqa⟩ := ha
    split_ifs at hqa with h1 h2
    · cases hqa; exact (hall q hq).1 h1
    · cases hqa; exact (hall q hq).2 h2
  obtain ⟨q, hq, hqi⟩ := hex
  have hne : L ≠ [] := by
    intro h
    have : (if q.1 = i then some q.2 else if q.2 = i then some q.1 else none) = none :=
      (List.filterMap_eq_nil_iff.1 (hL ▸ h)) q hq
    split_ifs at this with h1 h2
    rcases hqi with h | h <;> contradiction
  obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne
  rw [hat, List.headD_cons]
  exact hmem a (by rw [hat]; exact List.mem_cons_self)

theorem partner_nested (m i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 2 * m) : partner (nested m) i = 2 * m + 1 - i := by
  refine partner_eq (fun q hq => ?_) ?_
  · simp only [nested, List.mem_map, List.mem_range] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    exact ⟨fun h => by simp only at h ⊢; omega, fun h => by simp only at h ⊢; omega⟩
  · by_cases hi : i ≤ m
    · exact ⟨(i - 1 + 1, 2 * m - (i - 1)), by simp [nested]; omega, Or.inl (by simp only; omega)⟩
    · exact ⟨(2 * m - i + 1, 2 * m - (2 * m - i)), by simp [nested]; omega, Or.inr (by simp only; omega)⟩

variable {k : ℕ} {w : List ℤ}

/-- On the braid positions the return map of the nested plat is the word's permutation. -/
theorem retMap_low (hv : Valid k w) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ k + 1) :
    retMap (ofBraid (k + 1) w) s = thru w s := by
  have ht := thru_mem hv hs
  simp only [retMap, ofBraid]
  rw [partner_nested (k + 1) (thru w s) (by omega) (by omega),
    thruInv_high hv (x := 2 * (k + 1) + 1 - thru w s) (by omega),
    partner_nested (k + 1) (2 * (k + 1) + 1 - thru w s) (by omega) (by omega)]
  omega

/-- On the return positions it is the inverse permutation, reflected. -/
theorem retMap_high (hv : Valid k w) {s : ℕ} (hs : k + 1 < s ∧ s ≤ 2 * (k + 1)) :
    retMap (ofBraid (k + 1) w) s = 2 * (k + 1) + 1 - thruInv w (2 * (k + 1) + 1 - s) := by
  have ht := thruInv_mem hv (x := 2 * (k + 1) + 1 - s) (by omega)
  simp only [retMap, ofBraid]
  rw [thru_high hv hs.1, partner_nested (k + 1) s (by omega) (by omega),
    partner_nested (k + 1) (thruInv w (2 * (k + 1) + 1 - s)) (by omega) (by omega)]

theorem retMap_iter_low (hv : Valid k w) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ k + 1) :
    ∀ t, (retMap (ofBraid (k + 1) w))^[t] s = (thru w)^[t] s
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', retMap_iter_low hv hs t,
      retMap_low hv (thru_iter_mem hv hs t)]

theorem retMap_iter_high (hv : Valid k w) {s : ℕ} (hs : k + 1 < s ∧ s ≤ 2 * (k + 1)) :
    ∀ t, (retMap (ofBraid (k + 1) w))^[t] s = 2 * (k + 1) + 1 - (thruInv w)^[t] (2 * (k + 1) + 1 - s)
  | 0 => by simp; omega
  | t + 1 => by
    have hm := thruInv_iter_mem hv (x := 2 * (k + 1) + 1 - s) (by omega) t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', retMap_iter_high hv hs t,
      retMap_high hv (by omega)]
    congr 2; omega

/-! The word's permutation on `Fin (k + 1)` (`TLC.wordPermM`) is `thru` shifted by one. -/

theorem letterPermM_val {l : ℤ} (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) (i : Fin (k + 1)) :
    ((letterPermM k l i : Fin (k + 1)) : ℕ) + 1 = swapPos l (i + 1) := by
  unfold letterPermM swapPos
  rw [dif_pos hl, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp only [Fin.ext_iff] at * <;> omega

theorem thru_perm : ∀ {w : List ℤ}, Valid k w → ∀ i : Fin (k + 1),
    thru w (i + 1) = ((wordPermM k w i : Fin (k + 1)) : ℕ) + 1
  | [], _, _ => rfl
  | l :: w, hv, i => by
    rw [thru_cons, ← letterPermM_val hv.head, thru_perm hv.tail]
    rfl

theorem thru_iter_perm (hv : Valid k w) (i : Fin (k + 1)) :
    ∀ t, (thru w)^[t] (i + 1) = (((wordPermM k w ^ t) i : Fin (k + 1)) : ℕ) + 1
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', thru_iter_perm hv i t, thru_perm hv, pow_succ', Equiv.Perm.mul_apply]

theorem thruInv_perm (hv : Valid k w) (i : Fin (k + 1)) :
    thruInv w (i + 1) = (((wordPermM k w)⁻¹ i : Fin (k + 1)) : ℕ) + 1 := by
  have h := thru_perm hv ((wordPermM k w)⁻¹ i)
  rw [show wordPermM k w ((wordPermM k w)⁻¹ i) = i by simp] at h
  rw [← h, thruInv_thru]

theorem thruInv_iter_perm (hv : Valid k w) (i : Fin (k + 1)) :
    ∀ t, (thruInv w)^[t] (i + 1) = ((((wordPermM k w)⁻¹ ^ t) i : Fin (k + 1)) : ℕ) + 1
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', thruInv_iter_perm hv i t, thruInv_perm hv, pow_succ',
      Equiv.Perm.mul_apply]

/-! Least elements of orbits. -/

theorem foldl_min_le_init : ∀ (l : List ℕ) (a : ℕ), l.foldl min a ≤ a
  | [], _ => le_rfl
  | x :: l, a => (foldl_min_le_init l (min a x)).trans (min_le_left _ _)

theorem foldl_min_le_mem : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → l.foldl min a ≤ x
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: l, a, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (foldl_min_le_init l _).trans (min_le_right _ _)
    · exact foldl_min_le_mem l _ x h

theorem le_foldl_min : ∀ (l : List ℕ) (a c : ℕ), c ≤ a → (∀ x ∈ l, c ≤ x) → c ≤ l.foldl min a
  | [], _, _, h, _ => h
  | y :: l, a, c, h, hl => by
    rw [List.foldl_cons]
    exact le_foldl_min l _ c (le_min h (hl y List.mem_cons_self)) (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem orbitMin_le_self (f : ℕ → ℕ) (L s : ℕ) : orbitMin f L s ≤ s := foldl_min_le_init _ _

theorem orbitMin_le_iter (f : ℕ → ℕ) {L t : ℕ} (s : ℕ) (ht : t ≤ L) : orbitMin f L s ≤ f^[t] s :=
  foldl_min_le_mem _ _ _ (List.mem_map.2 ⟨t, List.mem_range.2 (by omega), rfl⟩)

theorem le_orbitMin (f : ℕ → ℕ) (L : ℕ) {s c : ℕ} (hs : c ≤ s) (h : ∀ t ≤ L, c ≤ f^[t] s) : c ≤ orbitMin f L s :=
  le_foldl_min _ _ _ hs fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact h t (by simp at ht; omega)

/-- Every braid position is traversed upward. -/
theorem upAt_ofBraid (hv : Valid k w) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ k + 1) : upAt (ofBraid (k + 1) w) s = true := by
  unfold upAt
  refine decide_eq_true (lt_of_le_of_lt ((orbitMin_le_self _ _ s).trans hs.2) ?_)
  have hp : partner (ofBraid (k + 1) w).bot s = 2 * (k + 1) + 1 - s := partner_nested _ _ hs.1 (by omega)
  rw [hp]
  refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_orbitMin _ _ (by omega) fun t _ => ?_)
  have hm := thruInv_iter_mem hv (x := 2 * (k + 1) + 1 - (2 * (k + 1) + 1 - s)) (by omega) t
  rw [retMap_iter_high hv (by omega)]
  omega

theorem map_range_getD (w : List ℤ) (f : ℤ → ℤ) :
    (List.range w.length).map (fun i => f (w.getD i 0)) = w.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- **The writhe of a Markov closure drawn as a nested plat is the exponent sum** of the braid word. -/
theorem platWrithe_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) :
    platWrithe (ofBraid (k + 1) w) = Engine.writhe w := by
  unfold platWrithe Engine.writhe
  simp only [ofBraid]
  rw [← map_range_getD w]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < w.length := List.mem_range.1 hi
  have hl := hv _ (List.getD_eq_getElem w 0 hi' ▸ List.getElem_mem hi')
  have hpre : Valid k (w.take i) := fun l hl' => hv l (List.mem_of_mem_take hl')
  have hs : sameDir (ofBraid (k + 1) w) (w.take i) (w.getD i 0).natAbs = true := by
    unfold sameDir
    rw [upAt_ofBraid hv (thruInv_mem hpre (by omega)), upAt_ofBraid hv (thruInv_mem hpre (by omega))]
    rfl
  simp only [ofBraid] at hs
  rw [if_pos hs, mul_one]
  split_ifs <;> rfl

/-- On a knot word the braid positions form one orbit, least element `1`. -/
theorem orbitMin_low (hv : Valid k w) (hw : IsKnotWordM k w) {s : ℕ} (hs : 1 ≤ s ∧ s ≤ k + 1) :
    orbitMin (retMap (ofBraid (k + 1) w)) (2 * (k + 1)) s = 1 := by
  refine le_antisymm ?_ (le_orbitMin _ _ hs.1 fun t _ => ?_)
  · obtain ⟨t, ht, h0⟩ := hw ⟨s - 1, by omega⟩
    have := thru_iter_perm hv ⟨s - 1, by omega⟩ t
    rw [h0, show ((⟨s - 1, by omega⟩ : Fin (k + 1)) : ℕ) + 1 = s by simp; omega] at this
    refine (orbitMin_le_iter _ s (t := t) (by omega)).trans ?_
    rw [retMap_iter_low hv hs, this]; simp
  · rw [retMap_iter_low hv hs]; exact (thru_iter_mem hv hs t).1

/-- On a knot word the return positions form one orbit, least element `k + 2`. -/
theorem orbitMin_high (hv : Valid k w) (hw : IsKnotWordM k w) {s : ℕ} (hs : k + 1 < s ∧ s ≤ 2 * (k + 1)) :
    orbitMin (retMap (ofBraid (k + 1) w)) (2 * (k + 1)) s = k + 2 := by
  set π := wordPermM k w
  refine le_antisymm ?_ (le_orbitMin _ _ (by omega) fun t _ => ?_)
  · set y : Fin (k + 1) := ⟨2 * (k + 1) - s, by omega⟩
    have hsc : ∀ i : Fin (k + 1), π.SameCycle i 0 := fun i => by
      obtain ⟨t, -, ht⟩ := hw i
      exact ⟨t, by rw [zpow_natCast]; exact ht⟩
    obtain ⟨t, -, htle, ht⟩ := Equiv.Perm.SameCycle.exists_pow_eq π ((hsc (Fin.last k)).trans (hsc y).symm)
    have hcard : (π.cycleOf (Fin.last k)).support.card ≤ k + 1 := by
      simpa using Finset.card_le_univ (π.cycleOf (Fin.last k)).support
    have hinv : ((π⁻¹ ^ t) y) = Fin.last k := by
      rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, ht]
    refine (orbitMin_le_iter _ s (t := t) (by omega)).trans ?_
    have := thruInv_iter_perm hv y t
    rw [hinv, show ((y : Fin (k + 1)) : ℕ) + 1 = 2 * (k + 1) + 1 - s by simp [y]; omega] at this
    rw [retMap_iter_high hv hs, this]; simp; omega
  · have hm := thruInv_iter_mem hv (x := 2 * (k + 1) + 1 - s) (by omega) t
    rw [retMap_iter_high hv hs]; omega

/-- **A Markov closure of a knot word, drawn as a nested plat, is a plat knot.** -/
theorem isPlatKnot_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) :
    IsPlatKnot (ofBraid (k + 1) w) := by
  refine ⟨⟨by simp [ofBraid], fun l hl => ?_, isNCPairing_nested _, isNCPairing_nested _⟩, ?_⟩
  · have := hv l hl; simp only [ofBraid]; omega
  · unfold platComponents orbitCount
    simp only [ofBraid]
    have e : List.range' 1 (2 * (k + 1)) = 1 :: List.range' 2 k ++ (k + 2) :: List.range' (k + 3) k := by
      rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, ← List.range'_append]
      simp [List.range'_succ]; omega
    have h1 : orbitMin (retMap (ofBraid (k + 1) w)) (2 * (k + 1)) 1 = 1 := orbitMin_low hv hw (by omega)
    have h2 : orbitMin (retMap (ofBraid (k + 1) w)) (2 * (k + 1)) (k + 2) = k + 2 :=
      orbitMin_high hv hw (by omega)
    rw [e, List.filter_append, List.filter_cons, List.filter_cons]
    simp only [ofBraid] at h1 h2
    rw [h1, h2]
    rw [List.filter_eq_nil_iff.2 (fun s hs => ?_), List.filter_eq_nil_iff.2 (fun s hs => ?_)]
    · simp
    · rw [List.mem_range'_1] at hs
      have := orbitMin_high hv hw (s := s) (by omega)
      simp only [ofBraid] at this
      rw [this]; simp; omega
    · rw [List.mem_range'_1] at hs
      have := orbitMin_low hv hw (s := s) (by omega)
      simp only [ofBraid] at this
      rw [this]; simp; omega

end Markov

end JonesRec.Engine.Plat

#print axioms JonesRec.Engine.Plat.planOf_spec
#print axioms JonesRec.Engine.Plat.cupPlan_spec
#print axioms JonesRec.Engine.Plat.planOf_nested
#print axioms JonesRec.Engine.Plat.platWrithe_ofBraid
#print axioms JonesRec.Engine.Plat.isPlatKnot_ofBraid
