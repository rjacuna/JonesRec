import JonesRec.Recon.Le.StatesM
import JonesRec.Engine.Plat.Data

/-!
# The circle counts `platSA`, `platSB` of a plat closure

`StatesM.lean` counts the circles `sAM k w`, `sBM k w` of the all-A and all-B states of the Markov closure of an
`m`-strand braid with the arc systems `ArcM`.  This file does the same for a plat `P` (`Engine/Plat/Data.lean`): the
word `P.word` on `2b` strands, closed by the cups `P.bot` under it and the caps `P.top` over it, the diagram the plat
engine evaluates.  The count is the one `skein/modjones.py`'s `state_circles(word, 2b, 'plat', allA, bot, top)`
computes by union-find; the two are compared on the stored plats and on random plats by a script outside the library.

* **Arc systems on plat positions.**  A state is a pairing `p : ℕ → ℕ` of the positions `1, …, 2b` at the current
  level (the diagram above that level is a cap diagram) with the circles closed so far.  It starts as the caps,
  `Plat.partner P.top`.  `ArcP.step L allA l` stacks the smoothing of the letter `l` below the diagram: the
  A-smoothing (`allA = true`) of a positive letter is the identity and of a non-positive letter `e_{|l|}`, the
  cap-cup pair at the positions `|l|`, `|l| + 1`, which is `ArcM.capBelow |l| (|l| + 1)`; the B-smoothing is the other
  one; a letter out of range (`¬ 1 ≤ |l| ≤ L − 1`) acts as the identity.  `ArcP.run` stacks the whole word, last
  letter first, so that the first letter is at the bottom.  `ArcP.closeP ps p` joins the pairs of `ps` one at a time
  (`ArcM.join`) and counts the circles closed; at the bottom it closes the cups.
* **`platStateCircles`, `platSA`, `platSB`.**  The circles closed while stacking plus those closed by the cups.
  Computable; the values are decided by `decide` (examples below).
* **Pairings.**  `pairFlat ps` lists the positions of the pairs of `ps`.  A non-crossing pairing that the engine
  accepts (`Plat.IsNCPairing L p`) pairs each of `1, …, L` exactly once: `pairFlat p` is a permutation of
  `1, …, L` (`pairFlat_perm_of_isNCPairing`).  The peel finds `L / 2` pairs of `p` whose positions are `1, …, L`
  (`peel_found`), they are distinct as unordered pairs, and `p` has only `L / 2` entries, so `p` consists of them
  (`List.Subperm.perm_of_length_le`).  Then `Plat.partner p` is a fixed-point-free involution of `1, …, L`
  (`inv_partner`).
* **`one_le_platSA`, `one_le_platSB`** for `IsPlat P`.  Stacking keeps the pairing a fixed-point-free involution of
  the positions (`ArcM.inv_capBelow`), and joining the pairs of a perfect pairing of the live positions closes a
  circle at the last pair (`one_le_closeP`).
* **Markov closures** (`platSA_ofBraid`, `platSB_ofBraid`).  For `Valid k w`, the nested plat
  `Plat.ofBraid (k + 1) w` has the circle counts of the Markov closure:
  `platSA (Plat.ofBraid (k + 1) w) = sAM k w`, `platSB (Plat.ofBraid (k + 1) w) = sBM k w`.  The position `j ≤ m`
  of the nested plat on `2m` strands is the bottom end `2 (j − 1)` of strand `j − 1` of `ArcM`, and its return
  position `2m + 1 − j` is the top end `2 (j − 1) + 1` (`phi`).  Under this relabelling the caps are the identity
  diagram `ArcM.init`, each letter stacks the same cap-cup pair (`capBelow_rel`, from `join_rel`), and the nested cups
  join the same ends as `ArcM.closeN`, in the other order within each pair (`join_swap`).

`Valid` is from `TL/KLJonesM.lean`; `Plat`, `partner`, `nested`, `IsNCPairing`, `IsPlat` from
`Engine/Plat/Data.lean`; `ArcM`, `sAM`, `sBM` from `StatesM.lean`.  Mathlib supplies `List.Perm`,
`List.subperm_of_subset`, `List.Subperm.perm_of_length_le` and `List.nodup_flatMap`.  Headlines: `platSA`,
`platSB`, `one_le_platSA`, `one_le_platSB`, `platSA_ofBraid`, `platSB_ofBraid`; also
`pairFlat_perm_of_isNCPairing`, `platStateCircles_ofBraid`.
-/

namespace JonesRec.Recon.Le
open JonesRec.TLC (Valid)
open JonesRec.Engine
open ArcM

namespace ArcP

/-- One letter of the smoothed plat word on `L` positions, stacked below the diagram so far: `e_{|l|}` (the cap-cup
pair at the positions `|l|`, `|l| + 1`) when `l` is in range and the smoothing is not the identity, the identity
otherwise.  The A-smoothing (`allA = true`) of a positive letter is the identity. -/
def step (L : ℕ) (allA : Bool) (l : ℤ) (s : (ℕ → ℕ) × ℕ) : (ℕ → ℕ) × ℕ :=
  if 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ L ∧ decide (0 < l) ≠ allA then capBelow l.natAbs (l.natAbs + 1) s else s

/-- The smoothed word stacked below the pairing `p` (the caps), first letter at the bottom, with the circles closed
while stacking. -/
def run (L : ℕ) (allA : Bool) (w : List ℤ) (p : ℕ → ℕ) : (ℕ → ℕ) × ℕ := w.foldr (step L allA) (p, 0)

/-- Join the pairs of `ps` one at a time and count the circles closed. -/
def closeP : List (ℕ × ℕ) → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | q :: ps, p => (join q.1 q.2 p).2 + closeP ps (join q.1 q.2 p).1

end ArcP

open ArcP

/-- The number of circles of the all-A (`allA = true`) or all-B (`allA = false`) state of the plat closure of `P`:
the caps `P.top`, the smoothed word, the cups `P.bot`. -/
def platStateCircles (P : Plat) (allA : Bool) : ℕ :=
  (run (2 * P.b) allA P.word (Plat.partner P.top)).2 +
    closeP P.bot (run (2 * P.b) allA P.word (Plat.partner P.top)).1

/-- The circles of the all-A state of the plat closure of `P`. -/
def platSA (P : Plat) : ℕ := platStateCircles P true

/-- The circles of the all-B state of the plat closure of `P`. -/
def platSB (P : Plat) : ℕ := platStateCircles P false

-- `4_1` as a 4-plat, `9_42` as a 6-plat, `8_5` as a nested 6-plat (the values of `state_circles`).
example : platSA ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ = 3 ∧
    platSB ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ = 3 := by decide
example : platSA ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩ = 4 ∧
    platSB ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩ = 5 := by
  decide
example : platSA (Plat.ofBraid 3 [-1, 2, 2, 2, -1, 2, 2, 2]) = 3 ∧
    platSB (Plat.ofBraid 3 [-1, 2, 2, 2, -1, 2, 2, 2]) = 7 := by decide

/-! ### Pairings -/

namespace ArcP

/-- The positions of the pairs of `ps`, in order. -/
def pairFlat (ps : List (ℕ × ℕ)) : List ℕ := ps.flatMap fun q => [q.1, q.2]

theorem pairFlat_nil : pairFlat [] = [] := rfl

theorem pairFlat_cons (q : ℕ × ℕ) (ps : List (ℕ × ℕ)) : pairFlat (q :: ps) = q.1 :: q.2 :: pairFlat ps := by
  simp [pairFlat]

theorem mem_pairFlat {ps : List (ℕ × ℕ)} {z : ℕ} : z ∈ pairFlat ps ↔ ∃ q ∈ ps, z = q.1 ∨ z = q.2 := by
  induction ps with
  | nil => simp [pairFlat_nil]
  | cons q ps ih =>
    rw [pairFlat_cons]
    simp only [List.mem_cons, ih, exists_eq_or_imp]
    exact or_assoc.symm

theorem pairFlat_perm {ps ps' : List (ℕ × ℕ)} (h : ps.Perm ps') : (pairFlat ps).Perm (pairFlat ps') :=
  List.Perm.flatMap_right _ h

/-- The pair `q` as an unordered pair. -/
def key (q : ℕ × ℕ) : ℕ × ℕ := (min q.1 q.2, max q.1 q.2)

theorem pairFlat_perm_key : ∀ ps : List (ℕ × ℕ), (pairFlat ps).Perm (pairFlat (ps.map key))
  | [] => List.Perm.refl _
  | q :: ps => by
    rw [List.map_cons, pairFlat_cons, pairFlat_cons]
    rcases le_total q.1 q.2 with hq | hq
    · simp only [key, min_eq_left hq, max_eq_right hq]
      exact ((pairFlat_perm_key ps).cons _).cons _
    · simp only [key, min_eq_right hq, max_eq_left hq]
      exact (List.Perm.swap q.2 q.1 _).trans (((pairFlat_perm_key ps).cons _).cons _)

theorem nodup_map_key : ∀ {ps : List (ℕ × ℕ)}, (pairFlat ps).Nodup → (ps.map key).Nodup
  | [], _ => List.nodup_nil
  | q :: ps, h => by
    rw [pairFlat_cons] at h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 h2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hk => ?_, nodup_map_key h4⟩
    obtain ⟨q', hq', he⟩ := List.mem_map.1 hk
    simp only [key, Prod.mk.injEq] at he
    have a1 : q'.1 ∈ pairFlat ps := mem_pairFlat.2 ⟨q', hq', Or.inl rfl⟩
    have a2 : q'.2 ∈ pairFlat ps := mem_pairFlat.2 ⟨q', hq', Or.inr rfl⟩
    rcases le_total q.1 q.2 with hq | hq <;> rcases le_total q'.1 q'.2 with hq2 | hq2
    · exact h1 (List.mem_cons_of_mem _ (by rw [show q.1 = q'.1 by omega]; exact a1))
    · exact h1 (List.mem_cons_of_mem _ (by rw [show q.1 = q'.2 by omega]; exact a2))
    · exact h1 (List.mem_cons_of_mem _ (by rw [show q.1 = q'.2 by omega]; exact a2))
    · exact h1 (List.mem_cons_of_mem _ (by rw [show q.1 = q'.1 by omega]; exact a1))

theorem key_mem_of_isPair {p : List (ℕ × ℕ)} {x y : ℕ} (h : Plat.isPair p x y = true) : key (x, y) ∈ p.map key := by
  simp only [Plat.isPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨q, hq, h⟩ := h
  refine List.mem_map.2 ⟨q, hq, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [key, h1, h2]
  · simp [key, h1, h2, min_comm, max_comm]

theorem findAdj_spec (p : List (ℕ × ℕ)) : ∀ (pos : List ℕ) (j : ℕ), Plat.findAdj p pos = some j →
    ∃ pre x y post, pos = pre ++ x :: y :: post ∧ pre.length = j ∧ Plat.isPair p x y = true
  | a :: c :: rest, j, h => by
    simp only [Plat.findAdj] at h
    split_ifs at h with h1
    · cases h; exact ⟨[], a, c, rest, rfl, rfl, h1⟩
    · obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨pre, x, y, post, e, hl, hp⟩ := findAdj_spec p (c :: rest) j' hj'
      exact ⟨a :: pre, x, y, post, by rw [e]; rfl, by simp [hl], hp⟩
  | [], j, h => by simp [Plat.findAdj] at h
  | [_], j, h => by simp [Plat.findAdj] at h

theorem dropPair_split (pre post : List ℕ) (x y : ℕ) :
    Plat.dropPair pre.length (pre ++ x :: y :: post) = pre ++ post := by
  simp [Plat.dropPair]

/-- A successful peel finds as many pairs of `p` as the plan has entries, and their positions are the positions
peeled. -/
theorem peel_found (p : List (ℕ × ℕ)) : ∀ (f : ℕ) (pos plan : List ℕ), Plat.peel p f pos = some plan →
    ∃ found : List (ℕ × ℕ), found.length = plan.length ∧ (∀ q ∈ found, Plat.isPair p q.1 q.2 = true) ∧
      (pairFlat found).Perm pos
  | f, [], plan, h => by
    rw [Plat.peel_nil] at h; cases h
    exact ⟨[], rfl, by simp, List.Perm.refl _⟩
  | 0, _ :: _, plan, h => by simp [Plat.peel] at h
  | f + 1, a :: pos, plan, h => by
    simp only [Plat.peel] at h
    split at h
    · cases h
    · rename_i j hj
      obtain ⟨plan', hp', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨pre, x, y, post, e, rfl, hxy⟩ := findAdj_spec p _ _ hj
      rw [e, dropPair_split] at hp'
      obtain ⟨found, h1, h2, h3⟩ := peel_found p f _ plan' hp'
      refine ⟨(x, y) :: found, by simp [h1], fun q hq => ?_, ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hxy
        · exact h2 q hq
      · rw [e, pairFlat_cons]
        exact ((h3.cons y).cons x).trans ((List.perm_middle.cons x).symm.trans List.perm_middle.symm)

/-- **A non-crossing pairing the engine accepts pairs each of `1, …, L` exactly once.** -/
theorem pairFlat_perm_of_isNCPairing {L : ℕ} {p : List (ℕ × ℕ)} (h : Plat.IsNCPairing L p = true) :
    (pairFlat p).Perm (List.range' 1 L) := by
  obtain ⟨hp, -, hlen⟩ := Plat.cupPlan_spec h
  have hlp : p.length * 2 = L := by
    simp only [Plat.IsNCPairing, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  obtain ⟨found, h1, h2, h3⟩ := peel_found p L _ _ hp
  have hnd : (pairFlat found).Nodup := h3.nodup_iff.2 List.nodup_range'
  have hsub : (found.map key).Subperm (p.map key) :=
    List.subperm_of_subset (nodup_map_key hnd) fun z hz => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
      exact key_mem_of_isPair (h2 q hq)
  have hperm : (found.map key).Perm (p.map key) := hsub.perm_of_length_le (by simp; omega)
  exact (pairFlat_perm_key p).trans ((pairFlat_perm hperm.symm).trans ((pairFlat_perm_key found).symm.trans h3))

theorem ne_of_nodup {ps : List (ℕ × ℕ)} (hnd : (pairFlat ps).Nodup) {q : ℕ × ℕ} (hq : q ∈ ps) : q.1 ≠ q.2 := by
  have := (List.nodup_flatMap.1 hnd).1 q hq
  simpa using this

theorem disjoint_of_nodup : ∀ {ps : List (ℕ × ℕ)}, (pairFlat ps).Nodup → ∀ {q q' : ℕ × ℕ}, q ∈ ps → q' ∈ ps →
    q ≠ q' → q'.1 ≠ q.1 ∧ q'.2 ≠ q.1 ∧ q'.1 ≠ q.2 ∧ q'.2 ≠ q.2
  | [], _, _, _, hq, _, _ => absurd hq List.not_mem_nil
  | q0 :: ps, hnd, q, q', hq, hq', hne => by
    have hnd' := hnd
    rw [pairFlat_cons] at hnd'
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hnd'
    obtain ⟨n3, n4⟩ := List.nodup_cons.1 n2
    have m1 : ∀ r ∈ ps, r.1 ∈ pairFlat ps := fun r hr => mem_pairFlat.2 ⟨r, hr, Or.inl rfl⟩
    have m2 : ∀ r ∈ ps, r.2 ∈ pairFlat ps := fun r hr => mem_pairFlat.2 ⟨r, hr, Or.inr rfl⟩
    have o1 : q0.1 ∉ pairFlat ps := fun h => n1 (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.1 hq with rfl | r1 <;> rcases List.mem_cons.1 hq' with rfl | r2
    · exact absurd rfl hne
    · refine ⟨fun e => o1 (e ▸ m1 _ r2), fun e => o1 (e ▸ m2 _ r2), fun e => n3 (e ▸ m1 _ r2),
        fun e => n3 (e ▸ m2 _ r2)⟩
    · refine ⟨fun e => o1 (e.symm ▸ m1 _ r1), fun e => n3 (e.symm ▸ m1 _ r1), fun e => o1 (e.symm ▸ m2 _ r1),
        fun e => n3 (e.symm ▸ m2 _ r1)⟩
    · exact disjoint_of_nodup n4 r1 r2 hne

theorem partner_of_mem {ps : List (ℕ × ℕ)} (hnd : (pairFlat ps).Nodup) {q : ℕ × ℕ} (hq : q ∈ ps) :
    Plat.partner ps q.1 = q.2 ∧ Plat.partner ps q.2 = q.1 := by
  have hne := ne_of_nodup hnd hq
  constructor
  · refine Plat.partner_eq (fun q' hq' => ?_) ⟨q, hq, Or.inl rfl⟩
    by_cases e : q = q'
    · subst e; exact ⟨fun _ => rfl, fun h => absurd h.symm hne⟩
    · have := disjoint_of_nodup hnd hq hq' e
      exact ⟨fun h => absurd h this.1, fun h => absurd h this.2.1⟩
  · refine Plat.partner_eq (fun q' hq' => ?_) ⟨q, hq, Or.inr rfl⟩
    by_cases e : q = q'
    · subst e; exact ⟨fun h => absurd h hne, fun _ => rfl⟩
    · have := disjoint_of_nodup hnd hq hq' e
      exact ⟨fun h => absurd h this.2.2.1, fun h => absurd h this.2.2.2⟩

/-- On a pairing with distinct positions, `Plat.partner` is a fixed-point-free involution of its positions. -/
theorem inv_partner {ps : List (ℕ × ℕ)} (hnd : (pairFlat ps).Nodup) : Inv (· ∈ pairFlat ps) (Plat.partner ps) := by
  intro z hz
  obtain ⟨q, hq, hz⟩ := mem_pairFlat.1 hz
  have hne := ne_of_nodup hnd hq
  obtain ⟨h1, h2⟩ := partner_of_mem hnd hq
  rcases hz with rfl | rfl
  · exact ⟨mem_pairFlat.2 ⟨q, hq, by rw [h1]; exact Or.inr rfl⟩, by rw [h1]; exact hne.symm, by rw [h1, h2]⟩
  · exact ⟨mem_pairFlat.2 ⟨q, hq, by rw [h2]; exact Or.inl rfl⟩, by rw [h2]; exact hne, by rw [h2, h1]⟩

/-- Joining the pairs of a perfect pairing of the live ends closes at least one circle (at the last pair). -/
theorem one_le_closeP : ∀ (ps : List (ℕ × ℕ)) (p : ℕ → ℕ), ps ≠ [] → (pairFlat ps).Nodup →
    Inv (· ∈ pairFlat ps) p → 1 ≤ closeP ps p
  | [], _, h, _, _ => absurd rfl h
  | [q], p, _, hnd, hinv => by
    obtain ⟨h1, h2, -⟩ := hinv q.1 (by simp [pairFlat_cons])
    have hq : p q.1 = q.2 := by simp [pairFlat_cons, pairFlat_nil] at h1; tauto
    simp [closeP, join, hq]
  | q :: q' :: ps, p, _, hnd, hinv => by
    have hnd' := hnd
    rw [pairFlat_cons] at hnd'
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hnd'
    obtain ⟨n3, n4⟩ := List.nodup_cons.1 n2
    have hj := inv_join hinv (a := q.1) (b := q.2) (by simp [pairFlat_cons]) (by simp [pairFlat_cons])
      (fun e => n1 (by rw [e]; exact List.mem_cons_self))
    have := one_le_closeP (q' :: ps) _ (List.cons_ne_nil _ _) n4 (hj.congr fun z => by
      rw [pairFlat_cons q]
      constructor
      · intro hz
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz), fun e => n1 (List.mem_cons_of_mem _ (e ▸ hz)),
          fun e => n3 (e ▸ hz)⟩
      · rintro ⟨hz, e1, e2⟩
        simpa [e1, e2] using hz)
    show 1 ≤ (join q.1 q.2 p).2 + closeP (q' :: ps) (join q.1 q.2 p).1
    omega

/-- Stacking keeps the pairing a fixed-point-free involution of the positions `1, …, L`. -/
theorem inv_run (L : ℕ) (allA : Bool) {p : ℕ → ℕ} (h : Inv (fun z => 1 ≤ z ∧ z ≤ L) p) :
    ∀ w : List ℤ, Inv (fun z => 1 ≤ z ∧ z ≤ L) (run L allA w p).1
  | [] => h
  | l :: w => by
    change Inv _ (step L allA l (run L allA w p)).1
    unfold step
    split_ifs with hl
    · exact inv_capBelow (inv_run L allA h w) (by omega) (by omega) (by omega)
    · exact inv_run L allA h w

end ArcP

theorem one_le_platStateCircles (P : Plat) (hP : Plat.IsPlat P) (allA : Bool) : 1 ≤ platStateCircles P allA := by
  obtain ⟨hb, -, hbot, htop⟩ := hP
  have pb := pairFlat_perm_of_isNCPairing hbot
  have pt := pairFlat_perm_of_isNCPairing htop
  have hmem : ∀ {ps : List (ℕ × ℕ)}, (pairFlat ps).Perm (List.range' 1 (2 * P.b)) →
      ∀ z, z ∈ pairFlat ps ↔ 1 ≤ z ∧ z ≤ 2 * P.b := fun h z => by
    rw [h.mem_iff, List.mem_range'_1]; omega
  have h0 : Inv (fun z => 1 ≤ z ∧ z ≤ 2 * P.b) (Plat.partner P.top) :=
    (inv_partner (pt.nodup_iff.2 List.nodup_range')).congr fun z => (hmem pt z).symm
  have h1 := (inv_run (2 * P.b) allA h0 P.word).congr (S' := (· ∈ pairFlat P.bot)) fun z => hmem pb z
  have hne : P.bot ≠ [] := by
    intro h
    rw [h] at pb
    have := pb.length_eq
    simp [pairFlat_nil] at this; omega
  exact (one_le_closeP P.bot _ hne (pb.nodup_iff.2 List.nodup_range') h1).trans (Nat.le_add_left _ _)

/-- **The all-A state of a plat closure has at least one circle.** -/
theorem one_le_platSA (P : Plat) (hP : Plat.IsPlat P) : 1 ≤ platSA P := one_le_platStateCircles P hP true

/-- **The all-B state of a plat closure has at least one circle.** -/
theorem one_le_platSB (P : Plat) (hP : Plat.IsPlat P) : 1 ≤ platSB P := one_le_platStateCircles P hP false

/-! ### Markov closures: the nested plat -/

namespace ArcP

/-- A relabelling `φ`, injective on the live ends `S` of `q`, carrying `q` to `p`: joining two live ends of `q`
closes a circle exactly when joining their images does, and the results are again carried to each other. -/
theorem join_rel {S : ℕ → Prop} {φ : ℕ → ℕ} {q p : ℕ → ℕ} {a b : ℕ}
    (hinj : ∀ x y, S x → S y → φ x = φ y → x = y) (hq : Inv S q) (hR : ∀ z, S z → φ (q z) = p (φ z))
    (ha : S a) (hb : S b) :
    (join a b q).2 = (join (φ a) (φ b) p).2 ∧
      ∀ z, S z → φ ((join a b q).1 z) = (join (φ a) (φ b) p).1 (φ z) := by
  have hqa := (hq a ha).1
  have hqb := (hq b hb).1
  have e1 : p (φ a) = φ (q a) := (hR a ha).symm
  have e2 : p (φ b) = φ (q b) := (hR b hb).symm
  have hc : q a = b ↔ p (φ a) = φ b := by
    rw [e1]; exact ⟨fun h => congrArg φ h, hinj _ _ hqa hb⟩
  unfold join
  by_cases h : q a = b
  · rw [if_pos h, if_pos (hc.1 h)]; exact ⟨rfl, hR⟩
  · rw [if_neg h, if_neg (mt hc.2 h)]
    refine ⟨rfl, fun z hz => ?_⟩
    simp only
    rw [e1, e2]
    have i1 : φ z = φ (q a) ↔ z = q a := ⟨hinj _ _ hz hqa, fun h => congrArg φ h⟩
    have i2 : φ z = φ (q b) ↔ z = q b := ⟨hinj _ _ hz hqb, fun h => congrArg φ h⟩
    by_cases h1 : z = q a
    · rw [if_pos h1, if_pos (i1.2 h1)]
    · rw [if_neg h1, if_neg (mt i1.1 h1)]
      by_cases h2 : z = q b
      · rw [if_pos h2, if_pos (i2.2 h2)]
      · rw [if_neg h2, if_neg (mt i2.1 h2), hR z hz]

/-- The same for stacking a cap-cup pair below the diagram. -/
theorem capBelow_rel {S : ℕ → Prop} {φ : ℕ → ℕ} {s t : (ℕ → ℕ) × ℕ} {a b : ℕ}
    (hinj : ∀ x y, S x → S y → φ x = φ y → x = y) (hq : Inv S s.1) (hR : ∀ z, S z → φ (s.1 z) = t.1 (φ z))
    (ha : S a) (hb : S b) (hab : a ≠ b) :
    (capBelow a b s).2 = s.2 + (join (φ a) (φ b) t.1).2 ∧
      ∀ z, S z → φ ((capBelow a b s).1 z) = (capBelow (φ a) (φ b) t).1 (φ z) := by
  obtain ⟨j1, j2⟩ := join_rel hinj hq hR ha hb
  refine ⟨by simp only [capBelow, j1], fun z hz => ?_⟩
  simp only [capBelow]
  by_cases h1 : z = a
  · subst h1; simp
  · have n1 : φ z ≠ φ a := fun e => h1 (hinj _ _ hz ha e)
    rw [if_neg h1, if_neg n1]
    by_cases h2 : z = b
    · subst h2; simp
    · have n2 : φ z ≠ φ b := fun e => h2 (hinj _ _ hz hb e)
      rw [if_neg h2, if_neg n2]
      exact j2 z hz

theorem join_swap {a b : ℕ} {p : ℕ → ℕ} (h1 : p a ≠ p b) (h2 : p a = b ↔ p b = a) : join a b p = join b a p := by
  unfold join
  by_cases h : p a = b
  · rw [if_pos h, if_pos (h2.1 h)]
  · rw [if_neg h, if_neg (mt h2.2 h)]
    congr 1
    funext z
    split_ifs <;> grind

/-- Position `j` of the nested plat on `2m` strands as an end of the `m`-strand arc systems: `j ≤ m` is the bottom
end `2 (j − 1)` of strand `j − 1`, and `2m + 1 − j` is its top end. -/
def phi (m j : ℕ) : ℕ := if j ≤ m then 2 * (j - 1) else 2 * (2 * m - j) + 1

theorem phi_inj {m x y : ℕ} (hx : 1 ≤ x ∧ x ≤ 2 * m) (hy : 1 ≤ y ∧ y ≤ 2 * m) (h : phi m x = phi m y) : x = y := by
  unfold phi at h; split_ifs at h <;> omega

theorem phi_nested (m : ℕ) {z : ℕ} (hz : 1 ≤ z ∧ z ≤ 2 * m) :
    phi m (Plat.partner (Plat.nested m) z) = init (phi m z) := by
  rw [Plat.partner_nested m z hz.1 hz.2]
  unfold phi init
  split_ifs <;> omega

theorem inv_nested (m : ℕ) : Inv (fun z => 1 ≤ z ∧ z ≤ 2 * m) (Plat.partner (Plat.nested m)) := by
  intro z hz
  rw [Plat.partner_nested m z hz.1 hz.2, Plat.partner_nested m _ (by omega) (by omega)]
  omega

/-- Stacking the word on the nested plat and on the `m`-strand arc systems keeps the states related by `phi`. -/
theorem run_rel (k : ℕ) (allA : Bool) : ∀ w : List ℤ, Valid k w →
    (∀ z, 1 ≤ z ∧ z ≤ 2 * (k + 1) →
      phi (k + 1) ((run (2 * (k + 1)) allA w (Plat.partner (Plat.nested (k + 1)))).1 z) =
        (runM k allA w).1 (phi (k + 1) z)) ∧
      (run (2 * (k + 1)) allA w (Plat.partner (Plat.nested (k + 1)))).2 = (runM k allA w).2
  | [], _ => ⟨fun z hz => phi_nested (k + 1) hz, rfl⟩
  | l :: w, hv => by
    obtain ⟨ih1, ih2⟩ := run_rel k allA w hv.tail
    obtain ⟨hl1, hl2⟩ := hv.head
    have hinv := inv_run (2 * (k + 1)) allA (inv_nested (k + 1)) w
    change (∀ z, 1 ≤ z ∧ z ≤ 2 * (k + 1) →
      phi (k + 1) ((step (2 * (k + 1)) allA l (run (2 * (k + 1)) allA w (Plat.partner (Plat.nested (k + 1))))).1 z) =
        (ArcM.step k allA l (runM k allA w)).1 (phi (k + 1) z)) ∧
      (step (2 * (k + 1)) allA l (run (2 * (k + 1)) allA w (Plat.partner (Plat.nested (k + 1))))).2 =
        (ArcM.step k allA l (runM k allA w)).2
    unfold step ArcM.step
    by_cases hd : decide (0 < l) ≠ allA
    · rw [if_pos ⟨hl1, by omega, hd⟩, if_pos ⟨hl1, hl2, hd⟩]
      have pa : phi (k + 1) l.natAbs = 2 * (l.natAbs - 1) := by unfold phi; rw [if_pos (by omega)]
      have pb : phi (k + 1) (l.natAbs + 1) = 2 * l.natAbs := by unfold phi; rw [if_pos (by omega)]; omega
      obtain ⟨c1, c2⟩ := capBelow_rel (S := fun z => 1 ≤ z ∧ z ≤ 2 * (k + 1)) (φ := phi (k + 1))
        (t := runM k allA w) (a := l.natAbs) (b := l.natAbs + 1)
        (fun x y hx hy h => phi_inj hx hy h) hinv ih1 (by omega) (by omega) (by omega)
      rw [pa, pb] at c1 c2
      exact ⟨c2, by rw [c1, ih2]; rfl⟩
    · rw [if_neg (fun h => hd h.2.2), if_neg (fun h => hd h.2.2)]
      exact ⟨ih1, ih2⟩

/-- The nested cups close the same circles as the trace closure of `ArcM.closeN`. -/
theorem closeP_rel (m : ℕ) : ∀ (r i : ℕ) (q p : ℕ → ℕ), i + r = m →
    Inv (fun z => i + 1 ≤ z ∧ z ≤ 2 * m - i) q →
    (∀ z, i + 1 ≤ z ∧ z ≤ 2 * m - i → phi m (q z) = p (phi m z)) →
    closeP ((List.range r).map fun t => (i + t + 1, 2 * m - (i + t))) q = closeN r i p
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, i, q, p, hm, hq, hR => by
    have e : (List.range (r + 1)).map (fun t => (i + t + 1, 2 * m - (i + t))) =
        (i + 1, 2 * m - i) :: (List.range r).map (fun t => (i + 1 + t + 1, 2 * m - (i + 1 + t))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq]
      omega
    have hinj : ∀ x y, (i + 1 ≤ x ∧ x ≤ 2 * m - i) → (i + 1 ≤ y ∧ y ≤ 2 * m - i) → phi m x = phi m y → x = y :=
      fun x y hx hy h => phi_inj (by omega) (by omega) h
    have ha : i + 1 ≤ i + 1 ∧ i + 1 ≤ 2 * m - i := by omega
    have hb : i + 1 ≤ 2 * m - i ∧ 2 * m - i ≤ 2 * m - i := by omega
    have pa : phi m (i + 1) = 2 * i := by unfold phi; rw [if_pos (by omega)]; omega
    have pb : phi m (2 * m - i) = 2 * i + 1 := by unfold phi; rw [if_neg (by omega)]; omega
    obtain ⟨j1, j2⟩ := join_rel hinj hq hR ha hb
    rw [pa, pb] at j1 j2
    -- the two orders of joining agree
    obtain ⟨qa1, qa2, qa3⟩ := hq _ ha
    obtain ⟨qb1, qb2, qb3⟩ := hq _ hb
    have e1 : p (2 * i) = phi m (q (i + 1)) := by rw [← pa]; exact (hR _ ha).symm
    have e2 : p (2 * i + 1) = phi m (q (2 * m - i)) := by rw [← pb]; exact (hR _ hb).symm
    have hsw : join (2 * i + 1) (2 * i) p = join (2 * i) (2 * i + 1) p := by
      refine (join_swap (fun h => ?_) ?_).symm
      · rw [e1, e2] at h
        have := hinj _ _ qa1 qb1 h
        have : i + 1 = 2 * m - i := by rw [← qa3, this, qb3]
        omega
      · rw [e1, e2, ← pb, ← pa]
        constructor
        · intro h
          have h' := hinj _ _ qa1 hb h
          rw [← h', qa3]
        · intro h
          have h' := hinj _ _ qb1 ha h
          rw [← h', qb3]
    rw [e, closeP, closeN, hsw, j1]
    congr 1
    refine closeP_rel m r (i + 1) _ _ (by omega)
      ((inv_join hq ha hb (by omega)).congr fun z => by omega) fun z hz => ?_
    rw [j2 z (by omega)]

end ArcP

/-- **The nested plat of a braid has the circle counts of its Markov closure.** -/
theorem platStateCircles_ofBraid (k : ℕ) (allA : Bool) (w : List ℤ) (hv : Valid k w) :
    platStateCircles (Plat.ofBraid (k + 1) w) allA = stateCirclesM k allA w := by
  obtain ⟨h1, h2⟩ := run_rel k allA w hv
  have hinv := inv_run (2 * (k + 1)) allA (inv_nested (k + 1)) w
  have hn : Plat.nested (k + 1) =
      (List.range (k + 1)).map fun t => (0 + t + 1, 2 * (k + 1) - (0 + t)) := by
    simp [Plat.nested]
  have hc := closeP_rel (k + 1) (k + 1) 0 _ _ (by omega) (hinv.congr fun z => by omega)
    (fun z hz => h1 z (by omega))
  rw [← hn] at hc
  unfold platStateCircles stateCirclesM
  simp only [Plat.ofBraid]
  rw [h2, hc]

theorem platSA_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) : platSA (Plat.ofBraid (k + 1) w) = sAM k w :=
  platStateCircles_ofBraid k true w hv

theorem platSB_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) : platSB (Plat.ofBraid (k + 1) w) = sBM k w :=
  platStateCircles_ofBraid k false w hv

end JonesRec.Recon.Le

#print axioms JonesRec.Recon.Le.one_le_platSA
#print axioms JonesRec.Recon.Le.one_le_platSB
#print axioms JonesRec.Recon.Le.platSA_ofBraid
#print axioms JonesRec.Recon.Le.platSB_ofBraid
#print axioms JonesRec.Recon.Le.ArcP.pairFlat_perm_of_isNCPairing
