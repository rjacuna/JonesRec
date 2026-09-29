import JonesRec.Recon.MStrand.Twist
import JonesRec.Recon.MStrand.Cut
import JonesRec.Recon.MatchAug

/-!
# The sign isomorphism: the twist of `matchCat δ` is `matchCat (−δ)`

`Recon/Twist.lean` builds the sign twist `T.twist hT` of a Temperley–Lieb category (loop value `−δ`, the same homs,
`cup' = (−1)^i cup`, `cap' = −(−1)^i cap`).  For the matchings model this file writes down an explicit strict
functor from the twist of `matchCat δ` to `matchCat (−δ)`: every non-crossing diagram `d` goes to `(−1)^{sgnE d} d`.
It is what lets `Recon/MStrand/QVariable.lean` compare the Kauffman–Lins invariant at `I·A` with the one at `A`
without an engine.

**The sign of a diagram.**  Number the boundary points counterclockwise (`pos`: bottom left to right, then top
right to left).  `minSum d` is the sum, over the arcs of `d`, of the position of the arc's first end, and
`sgnE d = minSum d + (0 + 1 + ⋯ + (n − 1))` for `n` bottom points.  Modulo `2`:
* `sgnE_idP`: the identity has `sgnE ≡ 0`;
* `sgnE_cup`: a cup on top at position `i` adds `i`;
* `sgnE_cap`: a cap on top at position `i` adds `i + 1 + (loops closed)`;
* `sgnE_wrP`: a strand on the right adds nothing.
The cup and the strand move points by `2` and add one arc.  The cap either closes a loop or reroutes two arcs into
one; which case occurs is read off the partner function of the matching, the configuration where the two arcs cross
is excluded by planarity (`IsNC.nc`), and the remaining parity comes from `IsNC.odd_pos_add`: the two ends of an arc
are an odd distance apart, since the points between them are matched among themselves
(`even_card_of_involutive`).

**Headlines.**
* `signIso_compD` (namespace `JonesRec.TLC.Match`): `d ↦ (−1)^{sgnE d} d` turns stacking with loop value `δ` into
  stacking with loop value `−δ`.  Every diagram is a word in cups and caps (`word_single`), and a cup or cap on top
  changes the sign as above (`signIso_compD_cup`, `signIso_compD_cap`).
* `TLFun` (namespace `JonesRec.TLC`): strict functors of Temperley–Lieb categories (linear, keeping composition,
  identities, positional cups and caps and `wr`), and their action on the constructions of the `m`-strand
  invariant: `map_e`, `map_X`, `map_Xab`, `map_crossM`, `map_cableM`, `map_pc`, `map_pcIter`, `map_cutM`.
* `signFun δ : TLFun ((matchCat δ).twist _) (matchCat (−δ))` and `idCoeff_signFun`: it keeps the identity
  coefficient.
* `twist_pc`, `twist_pcIter`, `twist_cutM` (namespace `JonesRec.Recon`, any `T` with `OddZero`): a partial closure
  of the twist is `−1` times the partial closure, so cutting `k` cables of `n` strands gives `(−1)^{nk}`.
* `idCoeff_cutM_cableM_mul_I`: for `I * I = -1` and any `δ`, `A`,
  `idCoeff (−δ) (cut of the cabled braid at I·A in matchCat (−δ)) =
   (−1)^{nk} I^{n²·writhe w} · idCoeff δ (cut of the cabled braid at A in matchCat δ)`.

**Sources.**  Mathlib supplies `Finset`, `Fintype.sum_eq_add`, `Fin.sum_univ_succAbove`, `ZMod 2` and
`Finsupp.linearCombination`.  From this project: `pos`, `IsNC`, `IsNC.partnerFun`, `IsNC.cap_top`, `comp_cup`,
`comp_cap`, `nloops_cup`, `nloops_cap_of_reach`, `nloops_cap_of_not_reach`, `sup_pairS_iff`, `wrP`, `ncdiag_parity`,
`compD`, `word_single` (`TL/Match/*`, `TL/Match.lean`, `Recon/Twist.lean`), `idCoeff` (`Recon/MatchAug.lean`),
`pc`, `pcIter` (`Recon/CutOpen.lean`), `cutM` (`Recon/MStrand/Cut.lean`) and `twist_cableM`
(`Recon/MStrand/Twist.lean`).
-/

namespace JonesRec.TLC.Match
open Function

/-! ### Positions on the boundary circle -/

theorem pos_surj {n m : ℕ} (q : ℕ) (hq : q < n + m) : ∃ u : Fin n ⊕ Fin m, pos u = q := by
  by_cases h : q < n
  · exact ⟨Sum.inl ⟨q, h⟩, rfl⟩
  · exact ⟨Sum.inr ⟨n + m - 1 - q, by omega⟩, by show n + m - 1 - (n + m - 1 - q) = q; omega⟩

theorem pos_inr {n m : ℕ} (j : Fin m) : pos (Sum.inr j : Fin n ⊕ Fin m) = n + m - 1 - j := rfl
theorem pos_inl {n m : ℕ} (j : Fin n) : pos (Sum.inl j : Fin n ⊕ Fin m) = j := rfl

/-- A fixed-point-free involution preserving a finite set: the set has even size. -/
theorem even_card_of_involutive {V : Type*} [DecidableEq V] (f : V → V) (hf : ∀ x, f (f x) = x)
    (hne : ∀ x, f x ≠ x) : ∀ (k : ℕ) (S : Finset V), S.card = k → (∀ x ∈ S, f x ∈ S) → Even k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp only [Finset.card_empty] at hk; subst hk; exact ⟨0, rfl⟩
    · have hfx : f x ∈ S.erase x := Finset.mem_erase.2 ⟨hne x, hS x hx⟩
      set S' := (S.erase x).erase (f x)
      have h1 : S'.card = (S.erase x).card - 1 := Finset.card_erase_of_mem hfx
      have h2 := Finset.card_erase_of_mem hx
      have h3 : 1 ≤ (S.erase x).card := Finset.card_pos.2 ⟨_, hfx⟩
      have hS' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        obtain ⟨hy1, hy2, hy3⟩ := hy
        refine ⟨fun e => hy2 ?_, fun e => hy1 ?_, hS y hy3⟩
        · rw [← hf y, e, hf]
        · rw [← hf y, e]
      have := ih S'.card (by omega) S' rfl hS'
      have hk' : k = S'.card + 2 := by omega
      rw [hk']; exact this.add even_two

/-- **The two ends of an arc of a non-crossing matching are an odd distance apart** on the boundary circle: the
points strictly between them are matched among themselves. -/
theorem IsNC.odd_pos_add {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p) {u w : Fin n ⊕ Fin m}
    (h : p u w) (hne : w ≠ u) : Odd (pos u + pos w) := by
  classical
  obtain ⟨π, hπ, hπne, hππ⟩ := hp.partnerFun
  have key : ∀ u w : Fin n ⊕ Fin m, p u w → w ≠ u → pos u < pos w → Odd (pos u + pos w) := by
    intro u w h hne hlt
    have hw : w = π u := ((hπ u w).1 h).resolve_left hne
    let S := Finset.univ.filter (fun v : Fin n ⊕ Fin m => pos u < pos v ∧ pos v < pos w)
    have hS : ∀ v ∈ S, π v ∈ S := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hvx : p v (π v) := (hπ v _).2 (Or.inr rfl)
      have hxu : π v ≠ u := by
        intro e
        have : v = w := by rw [hw, ← e, hππ]
        subst this; omega
      have hxw : π v ≠ w := by
        intro e
        have : v = u := by rw [← hππ v, e, hw, hππ]
        subst this; omega
      have hpu : pos (π v) ≠ pos u := fun e => hxu (pos_inj e)
      have hpw : pos (π v) ≠ pos w := fun e => hxw (pos_inj e)
      refine ⟨?_, ?_⟩
      · by_contra hc
        exact hp.nc (π v) u v w (p.symm' hvx) h (by omega) hv.1 hv.2
      · by_contra hc
        exact hp.nc u v w (π v) h hvx hv.1 hv.2 (by omega)
    have hev := even_card_of_involutive π hππ hπne S.card S rfl hS
    have hcard : S.card = (Finset.Ioo (pos u) (pos w)).card := by
      refine Finset.card_bij (fun v _ => pos v) ?_ ?_ ?_
      · intro v hv
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_Ioo.2 hv
      · intro v _ v' _ e; exact pos_inj e
      · intro q hq
        rw [Finset.mem_Ioo] at hq
        obtain ⟨v, hv⟩ := pos_surj (n := n) (m := m) q (by have := pos_lt w; omega)
        exact ⟨v, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega, hv⟩
    rw [hcard, Nat.card_Ioo] at hev
    obtain ⟨r, hr⟩ := hev
    exact ⟨pos u + r, by omega⟩
  rcases lt_trichotomy (pos u) (pos w) with hlt | heq | hgt
  · exact key u w h hne hlt
  · exact absurd (pos_inj heq).symm hne
  · rw [add_comm]; exact key w u (p.symm' h) (Ne.symm hne) hgt

/-! ### Skipping two top points -/

section Skip
variable {a n : ℕ}

theorem pos_skip (i : ℕ) (hi : i ≤ n) (v : Fin a ⊕ Fin n) :
    pos (Sum.map id (skip n i) v : Fin a ⊕ Fin (n + 2)) = if pos v < a + n - i then pos v else pos v + 2 := by
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩
  · simp only [Sum.map_inl, id, pos_inl]; rw [if_pos (by omega)]
  · simp only [Sum.map_inr, skip, pos_inr]
    by_cases h : j < i
    · rw [if_pos h, if_neg (by omega)]; show a + (n + 2) - 1 - j = _; omega
    · rw [if_neg h, if_pos (by omega)]; show a + (n + 2) - 1 - (j + 2) = _; omega

theorem pos_skip_lt_iff (i : ℕ) (hi : i ≤ n) (v w : Fin a ⊕ Fin n) :
    pos (Sum.map id (skip n i) v : Fin a ⊕ Fin (n + 2)) < pos (Sum.map id (skip n i) w : Fin a ⊕ Fin (n + 2)) ↔
      pos v < pos w := by
  rw [pos_skip i hi, pos_skip i hi]; split_ifs <;> omega

theorem cast_pos_skip (i : ℕ) (hi : i ≤ n) (v : Fin a ⊕ Fin n) :
    ((pos (Sum.map id (skip n i) v : Fin a ⊕ Fin (n + 2)) : ℕ) : ZMod 2) = pos v := by
  rw [pos_skip i hi]; split_ifs
  · rfl
  · push_cast; rw [show (2 : ZMod 2) = 0 from rfl, add_zero]

theorem pos_skip_ne (i : ℕ) (hi : i ≤ n) (v : Fin a ⊕ Fin n) :
    pos (Sum.map id (skip n i) v : Fin a ⊕ Fin (n + 2)) ≠ a + n - i ∧
      pos (Sum.map id (skip n i) v : Fin a ⊕ Fin (n + 2)) ≠ a + n - i + 1 := by
  rw [pos_skip i hi]
  have := pos_lt v
  split_ifs with h
  · omega
  · refine ⟨by omega, ?_⟩
    rcases v with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp only [pos_inl] at h ⊢; omega
    · simp only [pos_inr] at h ⊢; omega

theorem pos_c0 (i : ℕ) (hi : i ≤ n) :
    pos (Sum.inr ⟨i, by omega⟩ : Fin a ⊕ Fin (n + 2)) = a + n - i + 1 := by
  show a + (n + 2) - 1 - i = _; omega

theorem pos_c1 (i : ℕ) (hi : i ≤ n) :
    pos (Sum.inr ⟨i + 1, by omega⟩ : Fin a ⊕ Fin (n + 2)) = a + n - i := by
  show a + (n + 2) - 1 - (i + 1) = _; omega

theorem skip_inj (i : ℕ) : Injective (Sum.map id (skip n i) : Fin a ⊕ Fin n → Fin a ⊕ Fin (n + 2)) := by
  intro v w h
  have := pos_inj (congrArg pos h)
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
    simp only [Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, skip] at h ⊢
  · exact h
  · split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> ext <;> simp <;> omega

theorem skip_cover (i : ℕ) (hi : i ≤ n) (u : Fin a ⊕ Fin (n + 2)) :
    (∃ v, Sum.map id (skip n i) v = u) ∨ u = Sum.inr ⟨i, by omega⟩ ∨ u = Sum.inr ⟨i + 1, by omega⟩ := by
  rcases u with b | ⟨j, hj⟩
  · exact Or.inl ⟨Sum.inl b, rfl⟩
  · by_cases h1 : j < i
    · refine Or.inl ⟨Sum.inr ⟨j, by omega⟩, ?_⟩
      simp only [Sum.map_inr, skip, h1, if_true]
    · by_cases h2 : j = i
      · subst h2; exact Or.inr (Or.inl rfl)
      · by_cases h3 : j = i + 1
        · subst h3; exact Or.inr (Or.inr rfl)
        · refine Or.inl ⟨Sum.inr ⟨j - 2, by omega⟩, ?_⟩
          have h4 : ¬ (j - 2 < i) := by omega
          simp only [Sum.map_inr, skip, h4, if_false, Sum.inr.injEq, Fin.mk.injEq]
          omega

theorem sum_skip {M : Type*} [AddCommMonoid M] (i : ℕ) (hi : i ≤ n) (f : Fin a ⊕ Fin (n + 2) → M) :
    ∑ u, f u = ∑ v : Fin a ⊕ Fin n, f (Sum.map id (skip n i) v) + f (Sum.inr ⟨i, by omega⟩) +
      f (Sum.inr ⟨i + 1, by omega⟩) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.map_inl, Sum.map_inr, id]
  rw [Fin.sum_univ_succAbove (fun j => f (Sum.inr j)) ⟨i, by omega⟩,
    Fin.sum_univ_succAbove (fun j => f (Sum.inr (Fin.succAbove ⟨i, by omega⟩ j))) ⟨i, by omega⟩]
  have e1 : (Fin.succAbove (⟨i, by omega⟩ : Fin (n + 2)) ⟨i, by omega⟩ : Fin (n + 2)) = ⟨i + 1, by omega⟩ := by
    ext; simp [Fin.succAbove]
  have e2 : ∀ j : Fin n, (Fin.succAbove (⟨i, by omega⟩ : Fin (n + 2))
      (Fin.succAbove (⟨i, by omega⟩ : Fin (n + 1)) j)) = skip n i j := by
    intro ⟨j, hj⟩
    ext
    simp only [Fin.succAbove, skip, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> (simp_all; try omega)
  rw [e1]; simp only [e2]; abel

end Skip

/-! ### The sign exponent of a diagram -/

open Classical in
/-- The sum, over the arcs of a diagram, of the circle position of the arc's first end. -/
noncomputable def minSum {n m : ℕ} (p : Part (Fin n) (Fin m)) : ℕ :=
  ∑ u : Fin n ⊕ Fin m, if ∃ w, p u w ∧ pos u < pos w then pos u else 0

/-- **The sign exponent**: `minSum p + (0 + 1 + ⋯ + (n − 1))` for a diagram with `n` bottom points. -/
noncomputable def sgnE {n m : ℕ} (p : Part (Fin n) (Fin m)) : ℕ := minSum p + ∑ j ∈ Finset.range n, j

theorem zmod2_eq {x y : ℕ} (h : x % 2 = y % 2) : (x : ZMod 2) = y := (ZMod.natCast_eq_natCast_iff' x y 2).2 h

/-- For a non-crossing matching with partner function `π`, the first-end test of `u` is `pos u < pos (π u)`. -/
theorem first_iff {n m : ℕ} {p : Part (Fin n) (Fin m)} {π : Fin n ⊕ Fin m → Fin n ⊕ Fin m}
    (hπ : ∀ u w, p u w ↔ w = u ∨ w = π u) (u : Fin n ⊕ Fin m) :
    (∃ w, p u w ∧ pos u < pos w) ↔ pos u < pos (π u) := by
  constructor
  · rintro ⟨w, hw, hlt⟩
    rcases (hπ u w).1 hw with rfl | rfl
    · omega
    · exact hlt
  · intro h; exact ⟨π u, (hπ u _).2 (Or.inr rfl), h⟩

/-- **A cup on top**: `sgnE (cup_i ∘ y) ≡ sgnE y + i` (mod 2). -/
theorem sgnE_cup {a n : ℕ} (i : ℕ) (hi : i ≤ n) (y : Part (Fin a) (Fin n)) (hy : IsNC y) :
    (sgnE (comp (cupP n i) y) : ZMod 2) = sgnE y + i := by
  classical
  have hpar : a % 2 = n % 2 := ncdiag_parity (⟨y, hy⟩ : NCDiag a n)
  set D := comp (cupP n i) y with hD
  have hrel : ∀ u w, D u w ↔ addPt y (cupπ n i hi u) (cupπ n i hi w) := by
    intro u w; rw [hD, comp_cup n i hi]; exact Iff.rfl
  have hπs : ∀ v, cupπ n i hi (Sum.map id (skip n i) v : Fin a ⊕ Fin (n + 2)) = Sum.inl v := by
    rintro (b | ⟨j, hj⟩)
    · rfl
    · simp only [Sum.map_inr, skip]
      split_ifs with h
      · rw [cupπ_lt n i hi j (by omega) h]
      · rw [cupπ_ge n i hi (j + 2) (by omega) (by omega)]; rfl
  have hπ0 : cupπ n i hi (Sum.inr ⟨i, by omega⟩ : Fin a ⊕ Fin (n + 2)) = Sum.inr () :=
    cupπ_mid n i hi i (by omega) (by omega)
  have hπ1 : cupπ n i hi (Sum.inr ⟨i + 1, by omega⟩ : Fin a ⊕ Fin (n + 2)) = Sum.inr () :=
    cupπ_mid n i hi (i + 1) (by omega) (by omega)
  have tv : ∀ v, (∃ w, D (Sum.map id (skip n i) v) w ∧ pos (Sum.map id (skip n i) v) < pos w) ↔
      (∃ w, y v w ∧ pos v < pos w) := by
    intro v
    constructor
    · rintro ⟨w, hw, hlt⟩
      rcases skip_cover i hi w with ⟨w', rfl⟩ | rfl | rfl
      · rw [hrel, hπs, hπs, addPt_inl_inl] at hw
        exact ⟨w', hw, (pos_skip_lt_iff i hi v w').1 hlt⟩
      · rw [hrel, hπs, hπ0] at hw; exact absurd hw (addPt_inl_inr _ _ _)
      · rw [hrel, hπs, hπ1] at hw; exact absurd hw (addPt_inl_inr _ _ _)
    · rintro ⟨w, hw, hlt⟩
      refine ⟨Sum.map id (skip n i) w, ?_, (pos_skip_lt_iff i hi v w).2 hlt⟩
      rw [hrel, hπs, hπs, addPt_inl_inl]; exact hw
  have t0 : ¬ ∃ w, D (Sum.inr ⟨i, by omega⟩) w ∧ pos (Sum.inr ⟨i, by omega⟩ : Fin a ⊕ Fin (n + 2)) < pos w := by
    rintro ⟨w, hw, hlt⟩
    rw [pos_c0 i hi] at hlt
    rcases skip_cover i hi w with ⟨w', rfl⟩ | rfl | rfl
    · rw [hrel, hπs, hπ0] at hw; exact absurd hw (addPt_inr_inl _ _ _)
    · rw [pos_c0 i hi] at hlt; omega
    · rw [pos_c1 i hi] at hlt; omega
  have t1 : ∃ w, D (Sum.inr ⟨i + 1, by omega⟩) w ∧
      pos (Sum.inr ⟨i + 1, by omega⟩ : Fin a ⊕ Fin (n + 2)) < pos w := by
    refine ⟨Sum.inr ⟨i, by omega⟩, ?_, ?_⟩
    · rw [hrel, hπ0, hπ1]
    · rw [pos_c0 i hi, pos_c1 i hi]; omega
  unfold sgnE minSum
  rw [sum_skip i hi]
  simp only [tv, t0, t1, if_true, if_false]
  push_cast
  simp only [cast_pos_skip i hi, pos_c1 i hi, add_zero]
  have hP : ((a + n - i : ℕ) : ZMod 2) = i := zmod2_eq (by omega)
  rw [hP]; ring

/-- **The identity**: `sgnE (id) ≡ 0` (mod 2). -/
theorem sgnE_idP (a : ℕ) : (sgnE (idP a) : ZMod 2) = 0 := by
  classical
  have hrel : ∀ u w, idP a u w ↔ idL a u = idL a w := fun _ _ => Iff.rfl
  have tl : ∀ j : Fin a, ∃ w, idP a (Sum.inl j) w ∧ pos (Sum.inl j : Fin a ⊕ Fin a) < pos w := by
    intro j
    refine ⟨Sum.inr j, (hrel _ _).2 rfl, ?_⟩
    rw [pos_inl, pos_inr]; omega
  have tr : ∀ j : Fin a, ¬ ∃ w, idP a (Sum.inr j) w ∧ pos (Sum.inr j : Fin a ⊕ Fin a) < pos w := by
    rintro j ⟨w, hw, hlt⟩
    rw [hrel] at hw
    rcases w with w | w <;> simp only [idL, Sum.elim_inl, Sum.elim_inr] at hw <;>
      simp only [pos_inl, pos_inr] at hlt <;> omega
  unfold sgnE minSum
  rw [Fintype.sum_sum_type]
  simp only [tl, tr, if_true, if_false, Finset.sum_const_zero, add_zero]
  simp only [pos_inl]
  rw [Fin.sum_univ_eq_sum_range (fun j => j) a]
  push_cast
  rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- **A strand on the right**: `sgnE (wr p) ≡ sgnE p` (mod 2). -/
theorem sgnE_wrP {a m : ℕ} (p : Part (Fin a) (Fin m)) : (sgnE (wrP p) : ZMod 2) = sgnE p := by
  classical
  set ι : Fin a ⊕ Fin m → Fin (a + 1) ⊕ Fin (m + 1) := Sum.map Fin.castSucc Fin.castSucc with hι
  have hrel : ∀ u w, wrP p u w ↔ addPt p (wrπ a m u) (wrπ a m w) := fun _ _ => Iff.rfl
  have hπs : ∀ v, wrπ a m (ι v) = Sum.inl v := by
    rintro (⟨j, hj⟩ | ⟨j, hj⟩) <;> simp [hι, wrπ, hj]
  have hπl : wrπ a m (Sum.inl (Fin.last a)) = Sum.inr () := by simp [wrπ]
  have hπr : wrπ a m (Sum.inr (Fin.last m)) = Sum.inr () := by simp [wrπ]
  have hpos : ∀ v, pos (ι v) = if pos v < a then pos v else pos v + 2 := by
    rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · simp only [hι, Sum.map_inl, pos_inl, Fin.val_castSucc]; rw [if_pos hj]
    · simp only [hι, Sum.map_inr, pos_inr, Fin.val_castSucc]; rw [if_neg (by omega)]; omega
  have hlt : ∀ v w, pos (ι v) < pos (ι w) ↔ pos v < pos w := by
    intro v w; rw [hpos, hpos]; split_ifs <;> omega
  have hcov : ∀ u : Fin (a + 1) ⊕ Fin (m + 1), (∃ v, ι v = u) ∨ u = Sum.inl (Fin.last a) ∨
      u = Sum.inr (Fin.last m) := by
    rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · by_cases h : j < a
      · exact Or.inl ⟨Sum.inl ⟨j, h⟩, rfl⟩
      · exact Or.inr (Or.inl (by simp only [Sum.inl.injEq]; ext; simp; omega))
    · by_cases h : j < m
      · exact Or.inl ⟨Sum.inr ⟨j, h⟩, rfl⟩
      · exact Or.inr (Or.inr (by simp only [Sum.inr.injEq]; ext; simp; omega))
  have pl : pos (Sum.inl (Fin.last a) : Fin (a + 1) ⊕ Fin (m + 1)) = a := rfl
  have pr : pos (Sum.inr (Fin.last m) : Fin (a + 1) ⊕ Fin (m + 1)) = a + 1 := by
    show a + 1 + (m + 1) - 1 - m = _; omega
  have tv : ∀ v, (∃ w, wrP p (ι v) w ∧ pos (ι v) < pos w) ↔ (∃ w, p v w ∧ pos v < pos w) := by
    intro v
    constructor
    · rintro ⟨w, hw, hl⟩
      rcases hcov w with ⟨w', rfl⟩ | rfl | rfl
      · rw [hrel, hπs, hπs, addPt_inl_inl] at hw; exact ⟨w', hw, (hlt v w').1 hl⟩
      · rw [hrel, hπs, hπl] at hw; exact absurd hw (addPt_inl_inr _ _ _)
      · rw [hrel, hπs, hπr] at hw; exact absurd hw (addPt_inl_inr _ _ _)
    · rintro ⟨w, hw, hl⟩
      exact ⟨ι w, by rw [hrel, hπs, hπs, addPt_inl_inl]; exact hw, (hlt v w).2 hl⟩
  have tl : ∃ w, wrP p (Sum.inl (Fin.last a)) w ∧ pos (Sum.inl (Fin.last a) : Fin (a + 1) ⊕ Fin (m + 1)) < pos w :=
    ⟨Sum.inr (Fin.last m), by rw [hrel, hπl, hπr], by rw [pl, pr]; omega⟩
  have tr : ¬ ∃ w, wrP p (Sum.inr (Fin.last m)) w ∧
      pos (Sum.inr (Fin.last m) : Fin (a + 1) ⊕ Fin (m + 1)) < pos w := by
    rintro ⟨w, hw, hl⟩
    rw [pr] at hl
    rcases hcov w with ⟨w', rfl⟩ | rfl | rfl
    · rw [hrel, hπs, hπr] at hw; exact absurd hw (addPt_inr_inl _ _ _)
    · rw [pl] at hl; omega
    · rw [pr] at hl; omega
  have hsum : ∀ f : Fin (a + 1) ⊕ Fin (m + 1) → ℕ,
      ∑ u, f u = ∑ v, f (ι v) + f (Sum.inl (Fin.last a)) + f (Sum.inr (Fin.last m)) := by
    intro f
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [hι, Sum.map_inl, Sum.map_inr]
    abel
  unfold sgnE minSum
  rw [hsum]
  simp only [tv, tl, tr, if_true, if_false, add_zero, Finset.sum_range_succ]
  push_cast
  have hc : ∀ v, ((pos (ι v) : ℕ) : ZMod 2) = pos v := by
    intro v; rw [hpos]; split_ifs
    · rfl
    · push_cast; rw [show (2 : ZMod 2) = 0 from rfl, add_zero]
  simp only [hc, pl]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (a : ZMod 2) * h2

/-- **A cap on top**: `sgnE (cap_i ∘ y) ≡ sgnE y + i + 1 + (loops closed)` (mod 2). -/
theorem sgnE_cap {a n : ℕ} (i : ℕ) (hi : i ≤ n) (y : Part (Fin a) (Fin (n + 2))) (hy : IsNC y) :
    (sgnE (comp (capP n i) y) : ZMod 2) = sgnE y + i + 1 + nloops (capP n i) y := by
  classical
  have hpar : a % 2 = n % 2 := by have := ncdiag_parity (⟨y, hy⟩ : NCDiag a (n + 2)); omega
  obtain ⟨π, hπ, hπne, hππ⟩ := hy.partnerFun
  obtain ⟨ρ, hρ, hρne, hρρ⟩ := (hy.cap_top i hi).partnerFun
  have hrel0 : ∀ v w, comp (capP n i) y v w ↔
      (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩)) (Sum.map id (skip n i) v)
        (Sum.map id (skip n i) w) := by
    intro v w; rw [comp_cap n i hi]; exact Iff.rfl
  unfold sgnE minSum
  rw [sum_skip i hi]
  simp only [first_iff hπ, first_iff hρ]
  have hlt := pos_skip_lt_iff (a := a) i hi
  have hcast := cast_pos_skip (a := a) i hi
  have hne := pos_skip_ne (a := a) i hi
  have hcov := skip_cover (a := a) i hi
  have hinj := skip_inj (a := a) (n := n) i
  have hp0 := pos_c0 (a := a) i hi
  have hp1 := pos_c1 (a := a) i hi
  generalize hι : (Sum.map id (skip n i) : Fin a ⊕ Fin n → Fin a ⊕ Fin (n + 2)) = ι at *
  generalize hc0 : (Sum.inr ⟨i, by omega⟩ : Fin a ⊕ Fin (n + 2)) = c0 at *
  generalize hc1 : (Sum.inr ⟨i + 1, by omega⟩ : Fin a ⊕ Fin (n + 2)) = c1 at *
  have hrel : ∀ v w, comp (capP n i) y v w ↔
      (y (ι v) (ι w) ∨ (y (ι v) c0 ∧ y c1 (ι w)) ∨ (y (ι v) c1 ∧ y c0 (ι w))) := by
    intro v w; rw [hrel0]; exact sup_pairS_iff _ _ _ _ _
  have hne0 : ∀ v, ι v ≠ c0 := fun v e => (hne v).2 ((congrArg pos e).trans hp0)
  have hne1 : ∀ v, ι v ≠ c1 := fun v e => (hne v).1 ((congrArg pos e).trans hp1)
  have hc01 : c0 ≠ c1 := fun e => by rw [e, hp1] at hp0; omega
  have hρ_of : ∀ v w, ι w = π (ι v) → ρ v = w := by
    intro v w h
    have hvw : comp (capP n i) y v w := (hrel v w).2 (Or.inl ((hπ _ _).2 (Or.inr h)))
    have hwv : w ≠ v := by
      intro e; subst e; exact hπne (ι w) h.symm
    exact (((hρ v w).1 hvw).resolve_left hwv).symm
  by_cases hloop : π c0 = c1
  · have hπ1 : π c1 = c0 := by rw [← hloop, hππ]
    have hℓ : nloops (capP n i) y = 1 := by
      apply nloops_cap_of_not_reach n i hi
      rw [hι, hc0, hc1]
      rintro ⟨v, hv⟩
      rw [sup_pairS_iff] at hv
      have h0 : ¬ y c0 (ι v) := by
        rw [hπ]; rintro (e | e)
        · exact hne0 v e
        · exact hne1 v (e.trans hloop)
      have h1 : ¬ y c1 (ι v) := by
        rw [hπ]; rintro (e | e)
        · exact hne1 v e
        · exact hne0 v (e.trans hπ1)
      rcases hv with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact h0 h
      · exact h1 h
      · exact h0 h
    have hcv : ∀ v, ∃ w, ι w = π (ι v) := by
      intro v
      rcases hcov (π (ι v)) with h | h | h
      · exact h
      · exact absurd (by rw [← hππ (ι v), h, hloop]) (hne1 v)
      · exact absurd (by rw [← hππ (ι v), h, hπ1]) (hne0 v)
    have hterm : ∀ v, pos v < pos (ρ v) ↔ pos (ι v) < pos (π (ι v)) := by
      intro v
      obtain ⟨w, hw⟩ := hcv v
      rw [hρ_of v w hw, ← hw, hlt]
    simp only [hterm, hloop, hπ1, hp0, hp1, hℓ]
    rw [if_neg (by omega), if_pos (by omega)]
    push_cast
    simp only [hcast, add_zero]
    have hP : ((a + n - i : ℕ) : ZMod 2) = i := zmod2_eq (by omega)
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [hP]
    linear_combination (-(i : ZMod 2) - 1) * h2
  · have hπ1 : π c1 ≠ c0 := fun e => hloop (by rw [← e, hππ])
    obtain ⟨v0, hv0⟩ : ∃ v0, ι v0 = π c0 := by
      rcases hcov (π c0) with h | h | h
      · exact h
      · exact absurd h (hπne c0)
      · exact absurd h hloop
    obtain ⟨v1, hv1⟩ : ∃ v1, ι v1 = π c1 := by
      rcases hcov (π c1) with h | h | h
      · exact h
      · exact absurd h hπ1
      · exact absurd h (hπne c1)
    have hv01 : v0 ≠ v1 := by
      intro e; subst e
      exact hc01 (by rw [← hππ c0, ← hv0, hv1, hππ])
    have hℓ : nloops (capP n i) y = 0 := by
      apply nloops_cap_of_reach n i hi
      rw [hι, hc0, hc1]
      exact ⟨v0, (le_sup_left : y ≤ _) ((hπ _ _).2 (Or.inr hv0))⟩
    have hρ0 : ρ v0 = v1 := by
      have h : comp (capP n i) y v0 v1 := (hrel v0 v1).2 (Or.inr (Or.inl
        ⟨(hπ _ _).2 (Or.inr (by rw [hv0, hππ])), (hπ _ _).2 (Or.inr hv1)⟩))
      exact (((hρ v0 v1).1 h).resolve_left (Ne.symm hv01)).symm
    have hρ1 : ρ v1 = v0 := by rw [← hρ0, hρρ]
    have hcv : ∀ v, v ≠ v0 → v ≠ v1 → ∃ w, ι w = π (ι v) := by
      intro v h0 h1
      rcases hcov (π (ι v)) with h | h | h
      · exact h
      · exact absurd (hinj (by rw [hv0, ← h, hππ])) h0
      · exact absurd (hinj (by rw [hv1, ← h, hππ])) h1
    have hy0 : y (π c0) c0 := y.symm' ((hπ _ _).2 (Or.inr rfl))
    have hy1 : y (π c1) c1 := y.symm' ((hπ _ _).2 (Or.inr rfl))
    have hy0' : y c0 (π c0) := (hπ _ _).2 (Or.inr rfl)
    have hy1' : y c1 (π c1) := (hπ _ _).2 (Or.inr rfl)
    have odd0 := hy.odd_pos_add hy0' (hπne c0)
    have odd1 := hy.odd_pos_add hy1' (hπne c1)
    rw [hp0] at odd0; rw [hp1] at odd1
    have nc1 : ¬ (pos (π c0) < a + n - i ∧ a + n - i + 1 < pos (π c1)) := fun h =>
      hy.nc (π c0) c1 c0 (π c1) hy0 hy1' (by rw [hp1]; exact h.1) (by rw [hp1, hp0]; omega)
        (by rw [hp0]; exact h.2)
    have nc2 : ¬ (pos (π c1) < pos (π c0) ∧ pos (π c0) < a + n - i) := fun h =>
      hy.nc (π c1) (π c0) c1 c0 hy1 hy0 h.1 (by rw [hp1]; exact h.2) (by rw [hp1, hp0]; omega)
    have nc3 : ¬ (a + n - i + 1 < pos (π c1) ∧ pos (π c1) < pos (π c0)) := fun h =>
      hy.nc c1 c0 (π c1) (π c0) hy1' hy0' (by rw [hp1, hp0]; omega) (by rw [hp0]; exact h.1) h.2
    have hq0 := hne v0
    have hq1 := hne v1
    rw [hv0] at hq0; rw [hv1] at hq1
    have hq01 : pos (π c0) ≠ pos (π c1) := fun e => hv01 (hinj (by rw [hv0, hv1]; exact pos_inj e))
    have hdiff : (∑ v, if pos v < pos (ρ v) then (pos v : ZMod 2) else 0) =
        (∑ v, if pos (ι v) < pos (π (ι v)) then (pos (ι v) : ZMod 2) else 0) +
          (((if pos v0 < pos (ρ v0) then (pos v0 : ZMod 2) else 0) -
            (if pos (ι v0) < pos (π (ι v0)) then (pos (ι v0) : ZMod 2) else 0)) +
          ((if pos v1 < pos (ρ v1) then (pos v1 : ZMod 2) else 0) -
            (if pos (ι v1) < pos (π (ι v1)) then (pos (ι v1) : ZMod 2) else 0))) := by
      have h := Fintype.sum_eq_add v0 v1 hv01 (f := fun v =>
        (if pos v < pos (ρ v) then (pos v : ZMod 2) else 0) -
          (if pos (ι v) < pos (π (ι v)) then (pos (ι v) : ZMod 2) else 0)) (by
        rintro v ⟨h0, h1⟩
        obtain ⟨w, hw⟩ := hcv v h0 h1
        simp only [hρ_of v w hw, ← hw, hlt, hcast, sub_self])
      rw [← h, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have e01 : pos v0 < pos v1 ↔ pos (π c0) < pos (π c1) := by rw [← hv0, ← hv1, hlt]
    have e10 : pos v1 < pos v0 ↔ pos (π c1) < pos (π c0) := by rw [← hv0, ← hv1, hlt]
    have f0 : (pos v0 : ZMod 2) = pos (π c0) := by rw [← hv0, hcast]
    have f1 : (pos v1 : ZMod 2) = pos (π c1) := by rw [← hv1, hcast]
    push_cast
    rw [hdiff]
    simp only [hρ0, hρ1, hv0, hv1, hππ, hp0, hp1, hℓ, e01, e10, f0, f1]
    have key : ((if pos (π c0) < pos (π c1) then pos (π c0) else 0) +
        (if pos (π c1) < pos (π c0) then pos (π c1) else 0)) % 2 =
        ((if pos (π c0) < a + n - i + 1 then pos (π c0) else 0) +
          (if pos (π c1) < a + n - i then pos (π c1) else 0) +
          (if a + n - i + 1 < pos (π c0) then a + n - i + 1 else 0) +
          (if a + n - i < pos (π c1) then a + n - i else 0) + i + 1) % 2 := by
      obtain ⟨r0, hr0⟩ := odd0
      obtain ⟨r1, hr1⟩ := odd1
      split_ifs <;> omega
    have key' := zmod2_eq key
    push_cast at key' ⊢
    linear_combination key'

/-! ### The sign isomorphism `matchCat δ` (twisted) `→ matchCat (−δ)` -/

section Iso
variable {K : Type*} [Field K]

theorem neg_one_pow_of_zmod {x y : ℕ} (h : (x : ZMod 2) = y) : (-1 : K) ^ x = (-1) ^ y := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := y), (ZMod.natCast_eq_natCast_iff' x y 2).1 h]

/-- The sign `(−1)^{sgnE d}` of a non-crossing diagram. -/
noncomputable def dsign {n m : ℕ} (d : NCDiag n m) : K := (-1) ^ sgnE d.1

theorem dsign_did (n : ℕ) : (dsign (did admissible_nc n : NCDiag n n) : K) = 1 := by
  rw [dsign, neg_one_pow_of_zmod (y := 0)
    (by show ((sgnE (idP n) : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2); rw [sgnE_idP]; rfl), pow_zero]

theorem dsign_cup {a n : ℕ} (i : ℕ) (hi : i ≤ n) (y : NCDiag a n) :
    (dsign (dcomp admissible_nc ⟨cupP n i, admissible_nc.cup n i hi⟩ y) : K) = (-1) ^ i * dsign y := by
  rw [dsign, dsign, neg_one_pow_of_zmod (y := sgnE y.1 + i) (by push_cast; exact sgnE_cup i hi y.1 y.2),
    pow_add, mul_comm]

theorem dsign_cap {a n : ℕ} (i : ℕ) (hi : i ≤ n) (y : NCDiag a (n + 2)) :
    (dsign (dcomp admissible_nc ⟨capP n i, admissible_nc.cap n i hi⟩ y) : K) =
      -(-1) ^ i * (-1) ^ nloops (capP n i) y.1 * dsign y := by
  rw [dsign, dsign, neg_one_pow_of_zmod (y := sgnE y.1 + i + 1 + nloops (capP n i) y.1)
    (by push_cast; exact sgnE_cap i hi y.1 y.2), pow_add, pow_add, pow_add]
  ring

theorem dsign_dwr {n m : ℕ} (y : NCDiag n m) : (dsign (dwr admissible_nc y) : K) = dsign y := by
  exact neg_one_pow_of_zmod (sgnE_wrP y.1)

/-- **The sign isomorphism** on the free module of diagrams: `d ↦ (−1)^{sgnE d} d`. -/
noncomputable def signIso (n m : ℕ) : (NCDiag n m →₀ K) →ₗ[K] (NCDiag n m →₀ K) :=
  Finsupp.linearCombination K (fun d => Finsupp.single d (dsign d))

theorem signIso_single {n m : ℕ} (d : NCDiag n m) (c : K) :
    signIso n m (Finsupp.single d c) = Finsupp.single d (dsign d * c) := by
  rw [signIso, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_comm]

theorem signIso_apply_did {n : ℕ} (x : NCDiag n n →₀ K) :
    signIso n n x (did admissible_nc n) = x (did admissible_nc n) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single d c =>
    rw [signIso_single]
    by_cases h : d = did admissible_nc n
    · subst h; rw [Finsupp.single_eq_same, Finsupp.single_eq_same, dsign_did, one_mul]
    · simp [h]

variable (δ : K)

theorem signIso_compD_cup {n m : ℕ} (i : ℕ) (hi : i ≤ m) (Y : NCDiag n m →₀ K) :
    signIso n (m + 2) (compD admissible_nc δ (cupD admissible_nc m i) Y) =
      ((-1 : K) ^ i) • compD admissible_nc (-δ) (cupD admissible_nc m i) (signIso n m Y) := by
  rw [cupD_of_le admissible_nc m i hi]
  induction Y using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single y b =>
    rw [compD_single, signIso_single, signIso_single, compD_single, Finsupp.smul_single, dsign_cup i hi,
      nloops_cup m i hi]
    simp only [pow_zero, mul_one, one_mul, smul_eq_mul]
    congr 1; ring

theorem signIso_compD_cap {n m : ℕ} (i : ℕ) (hi : i ≤ m) (Y : NCDiag n (m + 2) →₀ K) :
    signIso n m (compD admissible_nc δ (capD admissible_nc m i) Y) =
      (-(-1 : K) ^ i) • compD admissible_nc (-δ) (capD admissible_nc m i) (signIso n (m + 2) Y) := by
  rw [capD_of_le admissible_nc m i hi]
  induction Y using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single y b =>
    rw [compD_single, signIso_single, signIso_single, compD_single, Finsupp.smul_single, dsign_cap i hi]
    congr 1
    rw [smul_eq_mul, neg_pow δ]
    ring

theorem signIso_wrD {n m : ℕ} (X : NCDiag n m →₀ K) :
    signIso (n + 1) (m + 1) (wrD admissible_nc X) = wrD admissible_nc (signIso n m X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single y b => rw [wrD_single, signIso_single, signIso_single, wrD_single, dsign_dwr]

theorem signIso_id (n : ℕ) :
    signIso n n (Finsupp.single (did admissible_nc n) (1 : K)) = Finsupp.single (did admissible_nc n) 1 := by
  rw [signIso_single, dsign_did, one_mul]

end Iso



section Mult
variable {K : Type*} [Field K] (δ : K)

/-- **The sign isomorphism is multiplicative**, from loop value `δ` to loop value `−δ`: every diagram is a word
in cups and caps (`word_single`), and a cup or cap on top changes the sign as `sgnE_cup`, `sgnE_cap` say. -/
theorem signIso_compD {n m k : ℕ} (X : NCDiag m k →₀ K) (Y : NCDiag n m →₀ K) :
    signIso n k (compD admissible_nc δ X Y) = compD admissible_nc (-δ) (signIso m k X) (signIso n m Y) := by
  have hword : ∀ {m k : ℕ} (X : (matchCat δ).Hom m k), (matchCat δ).Word m k X →
      ∀ {n : ℕ} (Y : NCDiag n m →₀ K),
        signIso n k (compD admissible_nc δ X Y) = compD admissible_nc (-δ) (signIso m k X) (signIso n m Y) := by
    intro m k X hX
    induction hX with
    | id =>
      intro n Y
      show signIso n m (compD admissible_nc δ (Finsupp.single (did admissible_nc m) 1) Y) =
        compD admissible_nc (-δ) (signIso m m (Finsupp.single (did admissible_nc m) 1)) (signIso n m Y)
      rw [compD_id_left, signIso_id, compD_id_left]
    | @cup k' i hi x _ ih =>
      intro n Y
      show signIso n (k' + 2) (compD admissible_nc δ (compD admissible_nc δ (cupD admissible_nc k' i) x) Y) =
        compD admissible_nc (-δ) (signIso m (k' + 2) (compD admissible_nc δ (cupD admissible_nc k' i) x))
          (signIso n m Y)
      rw [compD_assoc, signIso_compD_cup δ i hi, ih, signIso_compD_cup δ i hi, map_smul,
        LinearMap.smul_apply, compD_assoc]
    | @cap k' i hi x _ ih =>
      intro n Y
      show signIso n k' (compD admissible_nc δ (compD admissible_nc δ (capD admissible_nc k' i) x) Y) =
        compD admissible_nc (-δ) (signIso m k' (compD admissible_nc δ (capD admissible_nc k' i) x))
          (signIso n m Y)
      rw [compD_assoc, signIso_compD_cap δ i hi, ih, signIso_compD_cap δ i hi, map_smul,
        LinearMap.smul_apply, compD_assoc]
  induction X using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single d a =>
    rw [← Finsupp.smul_single_one d a]
    simp only [map_smul, LinearMap.smul_apply]
    rw [hword _ (word_single δ d) Y]

end Mult

end JonesRec.TLC.Match

/-! ### Strict functors of Temperley–Lieb categories -/

namespace JonesRec.TLC
universe u v

/-- A strict functor of Temperley–Lieb categories: linear on each `Hom`, and it keeps composition, identities,
the positional cups and caps and `wr`.  The loop values may differ. -/
structure TLFun {K : Type*} [Field K] (T : TLCat.{u} K) (T' : TLCat.{v} K) where
  F : ∀ n m, T.Hom n m →ₗ[K] T'.Hom n m
  map_comp : ∀ {n m k : ℕ} (x : T.Hom m k) (y : T.Hom n m), F n k (T.comp x y) = T'.comp (F m k x) (F n m y)
  map_id : ∀ n, F n n (T.id n) = T'.id n
  map_cup : ∀ n i, i ≤ n → F n (n + 2) (T.cup n i) = T'.cup n i
  map_cap : ∀ n i, i ≤ n → F (n + 2) n (T.cap n i) = T'.cap n i
  map_wr : ∀ {n m : ℕ} (x : T.Hom n m), F (n + 1) (m + 1) (T.wr x) = T'.wr (F n m x)

namespace TLFun
variable {K : Type*} [Field K] {T : TLCat.{u} K} {T' : TLCat.{v} K} (Φ : TLFun T T')

theorem map_mul {n : ℕ} (x y : T.End n) : Φ.F n n (x * y) = Φ.F n n x * Φ.F n n y := Φ.map_comp x y

theorem map_one (n : ℕ) : Φ.F n n (1 : T.End n) = 1 := Φ.map_id n

theorem map_e : ∀ n i, Φ.F n n (T.e n i) = T'.e n i
  | 0, _ => map_zero _
  | 1, _ => map_zero _
  | n + 2, i => by
    show Φ.F _ _ (if 1 ≤ i ∧ i ≤ n + 1 then T.comp (T.cup n (i - 1)) (T.cap n (i - 1)) else 0) =
      (if 1 ≤ i ∧ i ≤ n + 1 then T'.comp (T'.cup n (i - 1)) (T'.cap n (i - 1)) else 0)
    split_ifs with h
    · rw [Φ.map_comp, Φ.map_cup _ _ (by omega), Φ.map_cap _ _ (by omega)]
    · exact map_zero _

theorem map_X (B : K) (n i : ℕ) : Φ.F n n (T.X B n i) = T'.X B n i := by
  rw [TLCat.X, TLCat.X, map_add, map_smul, map_smul, Φ.map_one, Φ.map_e]

theorem map_sOver (B : K) (n k : ℕ) : ∀ b, Φ.F n n (T.sOver B n k b) = T'.sOver B n k b
  | 0 => Φ.map_one n
  | b + 1 => by rw [TLCat.sOver, TLCat.sOver, Φ.map_mul, Φ.map_X, map_sOver B n k b]

theorem map_Xab (B : K) (n k b : ℕ) : ∀ a, Φ.F n n (T.Xab B n k a b) = T'.Xab B n k a b
  | 0 => Φ.map_one n
  | a + 1 => by rw [TLCat.Xab_succ, TLCat.Xab_succ, Φ.map_mul, map_Xab B n k b a, Φ.map_sOver]

theorem map_crossM (A : K) (n k : ℕ) (l : ℤ) : Φ.F _ _ (T.crossM A n k l) = T'.crossM A n k l := by
  unfold TLCat.crossM; exact Φ.map_Xab _ _ _ _ _

theorem map_cableM (A : K) (n k : ℕ) : ∀ w, Φ.F _ _ (T.cableM A n k w) = T'.cableM A n k w
  | [] => Φ.map_one _
  | l :: w => by rw [TLCat.cableM, TLCat.cableM, Φ.map_mul, map_cableM A n k w, Φ.map_crossM]

theorem map_pc {m : ℕ} (Z : T.End (m + 1)) : Φ.F m m (Recon.pc T Z) = Recon.pc T' (Φ.F _ _ Z) := by
  rw [Recon.pc, Recon.pc, Φ.map_comp, Φ.map_comp, Φ.map_cap _ _ le_rfl, Φ.map_cup _ _ le_rfl, Φ.map_wr]

theorem map_pcIter {m : ℕ} : ∀ k (Z : T.End (m + k)), Φ.F m m (Recon.pcIter T k Z) = Recon.pcIter T' k (Φ.F _ _ Z)
  | 0, _ => rfl
  | k + 1, Z => by rw [Recon.pcIter, Recon.pcIter, map_pcIter k, Φ.map_pc]; rfl

theorem map_cutM (n : ℕ) : ∀ k (Z : T.End (NS n k)), Φ.F n n (Recon.cutM T n k Z) = Recon.cutM T' n k (Φ.F _ _ Z)
  | 0, _ => rfl
  | k + 1, Z => by rw [Recon.cutM, Recon.cutM, map_cutM n k, Φ.map_pcIter]; rfl

end TLFun
end JonesRec.TLC

/-! ### The sign isomorphism as a functor, and the twist of the partial closures -/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match

section Fun
variable {K : Type*} [Field K]

/-- **The sign functor** from the sign twist of `matchCat δ` to `matchCat (−δ)`: `d ↦ (−1)^{sgnE d} d`. -/
noncomputable def signFun (δ : K) : TLFun ((matchCat δ).twist (matchCat_oddZero δ)) (matchCat (-δ)) where
  F n m := signIso n m
  map_comp x y := signIso_compD δ x y
  map_id n := signIso_id n
  map_cup n i hi := by
    show signIso n (n + 2) ((((-1 : K) ^ i) • (cupD admissible_nc n i : NCDiag n (n + 2) →₀ K) :
      NCDiag n (n + 2) →₀ K)) = cupD admissible_nc n i
    have h := signIso_compD_cup δ i hi (Finsupp.single (did admissible_nc n) 1)
    rw [compD_id_right, signIso_id, compD_id_right] at h
    rw [map_smul, h, smul_smul, neg_one_pow_mul_self, one_smul]
  map_cap n i hi := by
    show signIso (n + 2) n (((-(-1 : K) ^ i) • (capD admissible_nc n i : NCDiag (n + 2) n →₀ K) :
      NCDiag (n + 2) n →₀ K)) = capD admissible_nc n i
    have h := signIso_compD_cap δ i hi (Finsupp.single (did admissible_nc (n + 2)) 1)
    rw [compD_id_right, signIso_id, compD_id_right] at h
    rw [map_smul, h, smul_smul, neg_mul_neg, neg_one_pow_mul_self, one_smul]
  map_wr x := signIso_wrD x

theorem idCoeff_signFun (δ : K) {n : ℕ} (x : (matchCat δ).End n) :
    idCoeff (-δ) ((signFun δ).F n n x) = idCoeff δ x :=
  signIso_apply_did x

end Fun

section Twist
variable {K : Type*} [Field K] (T : TLCat K) (hT : TLCat.OddZero T)

theorem pc_smul {m : ℕ} (c : K) (Z : T.End (m + 1)) : pc T (c • Z) = c • pc T Z := by
  rw [pc, pc, T.wr_smul, T.comp_smul_left, T.comp_smul_right]

theorem pcIter_smul {m : ℕ} (c : K) : ∀ k (Z : T.End (m + k)), pcIter T k (c • Z) = c • pcIter T k Z
  | 0, _ => rfl
  | k + 1, Z => by rw [pcIter, pcIter, pc_smul, pcIter_smul c k]

theorem cutM_smul (n : ℕ) (c : K) : ∀ k (Z : T.End (NS n k)), cutM T n k (c • Z) = c • cutM T n k Z
  | 0, _ => rfl
  | k + 1, Z => by
    rw [cutM, cutM, show pcIter T (m := NS n k) n (c • Z) = c • pcIter T n Z from pcIter_smul T c n Z,
      cutM_smul n c k]

/-- The partial closure of the twist is minus the partial closure: the cup and the cap carry `(−1)^m` and
`−(−1)^m`. -/
theorem twist_pc {m : ℕ} (Z : T.End (m + 1)) : (pc (T.twist hT) Z : T.End m) = (-1 : K) • pc T Z := by
  show T.comp ((-(-1 : K) ^ m) • T.cap m m) (T.comp (T.wr Z) (((-1 : K) ^ m) • T.cup m m)) = _
  rw [T.comp_smul_right, T.comp_smul_left, T.comp_smul_right, smul_smul, pc]
  congr 1
  rw [neg_mul, neg_one_pow_mul_self]

theorem twist_pcIter {m : ℕ} : ∀ k (Z : T.End (m + k)),
    (pcIter (T.twist hT) k Z : T.End m) = ((-1 : K) ^ k) • pcIter T k Z
  | 0, Z => by rw [pow_zero, one_smul]; rfl
  | k + 1, Z => by
    show pcIter (T.twist hT) k (pc (T.twist hT) Z) = _
    rw [twist_pcIter k, twist_pc T hT, pcIter_smul, smul_smul, pcIter, pow_succ]

theorem twist_cutM (n : ℕ) : ∀ k (Z : T.End (NS n k)),
    (cutM (T.twist hT) n k Z : T.End n) = ((-1 : K) ^ (n * k)) • cutM T n k Z
  | 0, Z => by rw [mul_zero, pow_zero, one_smul]; rfl
  | k + 1, Z => by
    show cutM (T.twist hT) n k (pcIter (T.twist hT) (m := NS n k) n Z) = _
    rw [twist_cutM n k, twist_pcIter T hT, cutM_smul, smul_smul, cutM, ← pow_add, mul_add_one]

end Twist

/-- **The cut cabled braid at `I·A` in the matching model with loop value `−δ`** is `(−1)^{nk} I^{n²·writhe w}`
times the one at `A` with loop value `δ`, in the identity coefficient; `δ` and `A` are unrelated here. -/
theorem idCoeff_cutM_cableM_mul_I {K : Type*} [Field K] {I : K} (hI : I * I = -1) (δ A : K) (n k : ℕ)
    (w : List ℤ) :
    idCoeff (-δ) (cutM (matchCat (-δ)) n k ((matchCat (-δ)).cableM (I * A) n k w)) =
      (-1 : K) ^ (n * k) * I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w) *
        idCoeff δ (cutM (matchCat δ) n k ((matchCat δ).cableM A n k w)) := by
  rw [← (signFun δ).map_cableM, ← (signFun δ).map_cutM, idCoeff_signFun,
    twist_cutM _ (matchCat_oddZero δ), twist_cableM _ (matchCat_oddZero δ) hI, cutM_smul, smul_smul, idCoeff_smul]

end JonesRec.Recon

#print axioms JonesRec.TLC.Match.IsNC.odd_pos_add
#print axioms JonesRec.TLC.Match.sgnE_cup
#print axioms JonesRec.TLC.Match.sgnE_cap
#print axioms JonesRec.TLC.Match.sgnE_wrP
#print axioms JonesRec.TLC.Match.sgnE_idP
#print axioms JonesRec.TLC.Match.signIso_compD
#print axioms JonesRec.TLC.TLFun.map_cableM
#print axioms JonesRec.TLC.TLFun.map_cutM
#print axioms JonesRec.Recon.signFun
#print axioms JonesRec.Recon.idCoeff_signFun
#print axioms JonesRec.Recon.twist_cutM
#print axioms JonesRec.Recon.idCoeff_cutM_cableM_mul_I
