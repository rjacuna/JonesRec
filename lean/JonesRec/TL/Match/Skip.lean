import JonesRec.TL.Match.NC
import JonesRec.TL.Match.Gens

/-!
# The matchings model: boundary positions and skipping two top points

Helpers on the counterclockwise boundary position `pos` (`TL/Match/NC.lean`: bottom left to right, then top right to
left) and on `skip n i : Fin n → Fin (n + 2)` (`TL/Match/Gens.lean`: the top points of `y` under a cap at `i`, which
skips positions `i, i + 1`).  They are shared by the sign isomorphism (`Recon/MStrand/SignIso.lean`) and the
leading-term argument for faithfulness of the tensor model.

* `pos_surj`, `pos_inl`, `pos_inr`: every position below `n + m` is hit, and `pos` on the two sides.
* `pos_skip`, `pos_skip_lt_iff`, `pos_skip_ne`: skipping the two top points `i, i + 1` shifts the positions at or
  after them by `2`, keeps the order and avoids the two skipped positions, which are `a + n - i + 1` and
  `a + n - i` (`pos_c0`, `pos_c1`).
* `skip_inj`, `skip_cover`, `sum_skip`: `Sum.map id (skip n i)` is injective, and together with the two skipped
  points it covers `Fin a ⊕ Fin (n + 2)`; so a sum over the boundary splits accordingly.
* `first_iff`: for a matching with partner function `π`, "`u` is the first end of its arc" is
  `pos u < pos (π u)`.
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

/-! ### First ends of arcs -/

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


end JonesRec.TLC.Match
