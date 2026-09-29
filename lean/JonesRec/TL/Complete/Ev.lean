import JonesRec.TL.Match

/-!
# Completeness, part 1: loop-free derivations and their values

The completeness of the relations of `Cat.lean` (`TL/Complete.lean`) rests on one relation. `Ev T n m p x` says that
`x : T.Hom n m` is the value, in an arbitrary `TLCat` `T`, of a **loop-free derivation** of the diagram `p`: `p` is
built from the identity by cups on top and caps underneath exactly as in `LF` (`Match/NC.lean`), and `x` is the
same word evaluated in `T`. No normal form is chosen; the point is that the value does not depend on the derivation.

* **Existence** (`ev_exists`): every non-crossing matching has a loop-free derivation (`IsNC.lf`).
* **Coherence** (`Ev.unique`): two derivations of the same diagram have the same value in every `T`. This is a
  diamond lemma, by strong induction on `n + m`, splitting on the last step of each derivation:
  - the same cup (or the same cap) on both sides: cancel it, `capP ∘ cupP = idP` (`cup_cancel`, `capB_cancel`);
  - a cup on top against a cap underneath: associativity, through `r := p ∘ cupP j` (`ev_cup_capB`);
  - two cups at distance `≥ 2` (or two caps): the common refinement `r` is obtained by capping (`cap_cup_comp`,
    `cup_cap_comp`, `loop_comp`), existence gives a derivation of `r`, and `cup_cup` (`cap_cap`) closes
    (`ev_cupcup_far`, `ev_capcap_far`);
  - two adjacent cups (or caps), or the identity against a cup or a cap, cannot derive the same diagram: capping
    closes one loop in one case and none in the other (`nloops_assoc`; `cup_cup_sep`, `capB_capB_sep`,
    `idP_ne_cup`, `idP_ne_capB`).
* **A cap on top** (`Ev.cap_top`): if `x` evaluates `p`, then `cap m i ∘ x = δ ^ nloops (capP m i) p • y` with `y`
  evaluating `capP m i ∘ p`. Induction on the derivation: the cap meets a cup at the same position (a loop, `loop`),
  at a neighbouring one (`zig`, `zag`), a far one (`cap_cup`, `cup_cap`, then induction), or slides past a cap
  underneath (associativity). The loop count is kept with `nloops_assoc`.
* **Stacking** (`Ev.stack`): if `x` evaluates `a` and `y` evaluates `b`, then `x ∘ y = δ ^ nloops a b • z` with `z`
  evaluating `a ∘ b`; by induction on the derivation of `a`, with `Ev.cap_top` for its caps.
* **Adding a strand** (`Ev.wr`): `wr` of a derivation is a derivation of `wrP p` (`wr_cup`, `wr_cap` at `i ≤ n`).

The partition side uses only `Match/Relations.lean`, `nloops_assoc`, `nloops_cup`, `nloops_capB`,
`nloops_idP_left`/`right` and the admissibility of non-crossing matchings; the category side uses the relations
`loop`, `zig`, `zag`, `cup_cup`, `cap_cap`, `cup_cap`, `cap_cup`, `wr_comp`, `wr_id`, `wr_cup`, `wr_cap` and
bilinearity of `comp`.

**Sources.** From this project: `TLCat` (`TL/Cat.lean`); `Part`, `comp`, `idP`, `cupP`, `capP`, `wrP`, `nloops`
(`Match/Part.lean`, `Match/Gens.lean`), the partition relations (`Match/Relations.lean`), `IsNC`, `LF`,
`admissible_nc` (`Match/NC.lean`).
-/

namespace JonesRec.TLC.Match

universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- `Ev T n m p x`: `x` is the value in `T` of a loop-free derivation (`LF`) of `p`. -/
inductive Ev : ∀ n m : ℕ, Part (Fin n) (Fin m) → T.Hom n m → Prop
  | id (n : ℕ) : Ev n n (idP n) (T.id n)
  | cup {n m : ℕ} (i : ℕ) (hi : i ≤ m) {p : Part (Fin n) (Fin m)} {x : T.Hom n m} :
      Ev n m p x → Ev n (m + 2) (comp (cupP m i) p) (T.comp (T.cup m i) x)
  | capB {n m : ℕ} (i : ℕ) (hi : i ≤ n) {p : Part (Fin n) (Fin m)} {x : T.Hom n m} :
      Ev n m p x → Ev (n + 2) m (comp p (capP n i)) (T.comp x (T.cap n i))

variable {T}

theorem Ev.lf {n m : ℕ} {p : Part (Fin n) (Fin m)} {x : T.Hom n m} (h : Ev T n m p x) : LF n m p := by
  induction h with
  | id n => exact LF.id n
  | cup i hi _ ih => exact LF.cup i hi ih
  | capB i hi _ ih => exact LF.capB i hi ih

theorem Ev.isNC {n m : ℕ} {p : Part (Fin n) (Fin m)} {x : T.Hom n m} (h : Ev T n m p x) : IsNC p :=
  h.lf.reach.isNC

variable (T) in
theorem ev_exists_of_lf {n m : ℕ} {p : Part (Fin n) (Fin m)} (h : LF n m p) : ∃ x, Ev T n m p x := by
  induction h with
  | id n => exact ⟨_, Ev.id n⟩
  | cup i hi _ ih => obtain ⟨x, hx⟩ := ih; exact ⟨_, Ev.cup i hi hx⟩
  | capB i hi _ ih => obtain ⟨x, hx⟩ := ih; exact ⟨_, Ev.capB i hi hx⟩

variable (T) in
theorem ev_exists {n m : ℕ} {p : Part (Fin n) (Fin m)} (h : IsNC p) : ∃ x, Ev T n m p x :=
  ev_exists_of_lf T (IsNC.lf _ n m rfl p h)

/-! ### Partition-level algebra (only the relations of `Relations.lean` and `nloops_assoc`) -/

theorem cup_cancel {n m : ℕ} (i : ℕ) (hi : i ≤ m) {p q : Part (Fin n) (Fin m)}
    (h : comp (cupP m i) p = comp (cupP m i) q) : p = q := by
  have := congrArg (comp (capP m i)) h
  rwa [← comp_assoc', ← comp_assoc', loop_comp m i hi, idP_comp, idP_comp] at this

theorem capB_cancel {n m : ℕ} (i : ℕ) (hi : i ≤ n) {p q : Part (Fin n) (Fin m)}
    (h : comp p (capP n i) = comp q (capP n i)) : p = q := by
  have := congrArg (fun r => comp r (cupP n i)) h
  rwa [comp_assoc', comp_assoc', loop_comp n i hi, comp_idP, comp_idP] at this

theorem nloops_loop_top {n m : ℕ} (i : ℕ) (hi : i ≤ m) (p : Part (Fin n) (Fin m)) :
    nloops (capP m i) (comp (cupP m i) p) = 1 := by
  have := nloops_assoc (capP m i) (cupP m i) p
  rw [loop_comp m i hi, nloops_idP_left, loop_nloops m i hi, nloops_cup m i hi] at this
  omega

theorem nloops_zig_top {n m : ℕ} (i : ℕ) (hi : i ≤ m) (p : Part (Fin n) (Fin (m + 1))) :
    nloops (capP (m + 1) i) (comp (cupP (m + 1) (i + 1)) p) = 0 := by
  have := nloops_assoc (capP (m + 1) i) (cupP (m + 1) (i + 1)) p
  rw [zig_comp m i hi, nloops_idP_left, zig_nloops' m i hi, nloops_cup (m + 1) (i + 1) (by omega)] at this
  omega

theorem nloops_zag_top {n m : ℕ} (i : ℕ) (hi : i ≤ m) (p : Part (Fin n) (Fin (m + 1))) :
    nloops (capP (m + 1) (i + 1)) (comp (cupP (m + 1) i) p) = 0 := by
  have := nloops_assoc (capP (m + 1) (i + 1)) (cupP (m + 1) i) p
  rw [zag_comp m i hi, nloops_idP_left, zag_nloops m i hi, nloops_cup (m + 1) i (by omega)] at this
  omega

theorem nloops_loop_bot {n m : ℕ} (i : ℕ) (hi : i ≤ n) (p : Part (Fin n) (Fin m)) :
    nloops (comp p (capP n i)) (cupP n i) = 1 := by
  have := nloops_assoc p (capP n i) (cupP n i)
  rw [loop_comp n i hi, nloops_idP_right, loop_nloops n i hi, nloops_capB n i hi] at this
  omega

theorem nloops_zig_bot {n m : ℕ} (i : ℕ) (hi : i ≤ n) (p : Part (Fin (n + 1)) (Fin m)) :
    nloops (comp p (capP (n + 1) i)) (cupP (n + 1) (i + 1)) = 0 := by
  have := nloops_assoc p (capP (n + 1) i) (cupP (n + 1) (i + 1))
  rw [zig_comp n i hi, nloops_idP_right, zig_nloops' n i hi, nloops_capB (n + 1) i (by omega)] at this
  omega

theorem nloops_zag_bot {n m : ℕ} (i : ℕ) (hi : i ≤ n) (p : Part (Fin (n + 1)) (Fin m)) :
    nloops (comp p (capP (n + 1) (i + 1))) (cupP (n + 1) i) = 0 := by
  have := nloops_assoc p (capP (n + 1) (i + 1)) (cupP (n + 1) i)
  rw [zag_comp n i hi, nloops_idP_right, zag_nloops n i hi, nloops_capB (n + 1) (i + 1) (by omega)] at this
  omega

/-- Two distinct innermost cups on top are at least two apart. -/
theorem cup_cup_sep {n m : ℕ} (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) {p q : Part (Fin n) (Fin m)}
    (h : comp (cupP m i) p = comp (cupP m j) q) (hij : j = i + 1) : False := by
  subst hij
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 := nloops_loop_top i hi p
  have h2 := nloops_zig_top i (by omega) q
  rw [h] at h1; omega

theorem capB_capB_sep {n m : ℕ} (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) {p q : Part (Fin n) (Fin m)}
    (h : comp p (capP n i) = comp q (capP n j)) (hij : j = i + 1) : False := by
  subst hij
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 := nloops_loop_bot i hi p
  have h2 := nloops_zag_bot i (by omega) q
  rw [h] at h1; omega

theorem idP_ne_cup {m : ℕ} (i : ℕ) (hi : i ≤ m) (q : Part (Fin (m + 2)) (Fin m)) :
    idP (m + 2) ≠ comp (cupP m i) q := by
  intro h
  have h1 := nloops_loop_top i hi q
  rw [← h, nloops_idP_right] at h1; omega

theorem idP_ne_capB {n : ℕ} (i : ℕ) (hi : i ≤ n) (q : Part (Fin n) (Fin (n + 2))) :
    idP (n + 2) ≠ comp q (capP n i) := by
  intro h
  have h1 := nloops_loop_bot i hi q
  rw [← h, nloops_idP_left] at h1; omega

/-! ### Uniqueness: the diamond -/

section unique

/-- The far case of two cups on top (`j = i + 2 + k`), given uniqueness on smaller diagrams. -/
theorem ev_cupcup_far {n m' : ℕ} (i k : ℕ) (hik : i + k ≤ m')
    (IH : ∀ (p q : Part (Fin n) (Fin (m' + 2))) (x y : T.Hom n (m' + 2)),
      Ev T n (m' + 2) p x → Ev T n (m' + 2) q y → p = q → x = y)
    {p q : Part (Fin n) (Fin (m' + 2))} {x y : T.Hom n (m' + 2)} (hx : Ev T n (m' + 2) p x)
    (hy : Ev T n (m' + 2) q y)
    (h : comp (cupP (m' + 2) i) p = comp (cupP (m' + 2) (i + 2 + k)) q) :
    T.comp (T.cup (m' + 2) i) x = T.comp (T.cup (m' + 2) (i + 2 + k)) y := by
  set r := comp (capP m' (i + k)) p with hr
  -- q = cup_i ∘ r
  have hq : q = comp (cupP m' i) r := by
    have := congrArg (comp (capP (m' + 2) (i + 2 + k))) h
    rw [← comp_assoc', ← comp_assoc', cap_cup_comp m' i k hik, loop_comp _ _ (by omega), idP_comp,
      comp_assoc'] at this
    exact this.symm
  -- p = cup_{i+k} ∘ r
  have hp : p = comp (cupP m' (i + k)) r := by
    have := congrArg (comp (capP (m' + 2) i)) h
    rw [← comp_assoc', ← comp_assoc', cup_cap_comp m' i k hik, loop_comp _ _ (by omega), idP_comp, hq,
      comp_assoc', ← comp_assoc' (capP m' i), loop_comp _ _ (by omega), idP_comp] at this
    exact this
  have hrNC : IsNC r := admissible_nc.comp (admissible_nc.cap m' (i + k) hik) hx.isNC
  obtain ⟨z, hz⟩ := ev_exists T hrNC
  have ex : x = T.comp (T.cup m' (i + k)) z := IH _ _ _ _ hx (Ev.cup (i + k) hik hz) hp
  have ey : y = T.comp (T.cup m' i) z := IH _ _ _ _ hy (Ev.cup i (by omega) hz) hq
  rw [ex, ey, ← T.comp_assoc, ← T.comp_assoc, T.cup_cup m' i k hik]

/-- The far case of two caps underneath (`j = i + 2 + k`). -/
theorem ev_capcap_far {n' m : ℕ} (i k : ℕ) (hik : i + k ≤ n')
    (IH : ∀ (p q : Part (Fin (n' + 2)) (Fin m)) (x y : T.Hom (n' + 2) m),
      Ev T (n' + 2) m p x → Ev T (n' + 2) m q y → p = q → x = y)
    {p q : Part (Fin (n' + 2)) (Fin m)} {x y : T.Hom (n' + 2) m} (hx : Ev T (n' + 2) m p x)
    (hy : Ev T (n' + 2) m q y)
    (h : comp p (capP (n' + 2) i) = comp q (capP (n' + 2) (i + 2 + k))) :
    T.comp x (T.cap (n' + 2) i) = T.comp y (T.cap (n' + 2) (i + 2 + k)) := by
  set r := comp p (cupP n' (i + k)) with hr
  have hq : q = comp r (capP n' i) := by
    have := congrArg (fun s => comp s (cupP (n' + 2) (i + 2 + k))) h
    rw [comp_assoc', comp_assoc', cup_cap_comp n' i k hik, loop_comp _ _ (by omega), comp_idP,
      ← comp_assoc'] at this
    exact this.symm
  have hp : p = comp r (capP n' (i + k)) := by
    have := congrArg (fun s => comp s (cupP (n' + 2) i)) h
    rw [comp_assoc', comp_assoc', cap_cup_comp n' i k hik, loop_comp _ _ (by omega), comp_idP, hq,
      ← comp_assoc', comp_assoc' r, loop_comp _ _ (by omega), comp_idP] at this
    exact this
  have hrNC : IsNC r := admissible_nc.comp hx.isNC (admissible_nc.cup n' (i + k) hik)
  obtain ⟨z, hz⟩ := ev_exists T hrNC
  have ex : x = T.comp z (T.cap n' (i + k)) := IH _ _ _ _ hx (Ev.capB (i + k) hik hz) hp
  have ey : y = T.comp z (T.cap n' i) := IH _ _ _ _ hy (Ev.capB i (by omega) hz) hq
  rw [ex, ey, T.comp_assoc, T.comp_assoc, T.cap_cap n' i k hik]

/-- The mixed case: a cup on top and a cap underneath. -/
theorem ev_cup_capB {n' m' : ℕ} (i j : ℕ) (hi : i ≤ m') (hj : j ≤ n')
    (IHp : ∀ (p q : Part (Fin (n' + 2)) (Fin m')) (x y : T.Hom (n' + 2) m'),
      Ev T (n' + 2) m' p x → Ev T (n' + 2) m' q y → p = q → x = y)
    (IHq : ∀ (p q : Part (Fin n') (Fin (m' + 2))) (x y : T.Hom n' (m' + 2)),
      Ev T n' (m' + 2) p x → Ev T n' (m' + 2) q y → p = q → x = y)
    {p : Part (Fin (n' + 2)) (Fin m')} {q : Part (Fin n') (Fin (m' + 2))} {x : T.Hom (n' + 2) m'}
    {y : T.Hom n' (m' + 2)} (hx : Ev T (n' + 2) m' p x) (hy : Ev T n' (m' + 2) q y)
    (h : comp (cupP m' i) p = comp q (capP n' j)) :
    T.comp (T.cup m' i) x = T.comp y (T.cap n' j) := by
  set r := comp p (cupP n' j) with hr
  have hq : q = comp (cupP m' i) r := by
    have := congrArg (fun s => comp s (cupP n' j)) h
    rw [comp_assoc' q (capP n' j) (cupP n' j), loop_comp n' j hj, comp_idP, comp_assoc'] at this
    exact this.symm
  have hp : p = comp r (capP n' j) := by
    have := congrArg (comp (capP m' i)) h
    rw [← comp_assoc', loop_comp m' i hi, idP_comp, hq, comp_assoc' (cupP m' i) r,
      ← comp_assoc' (capP m' i) (cupP m' i), loop_comp m' i hi, idP_comp] at this
    exact this
  have hrNC : IsNC r := admissible_nc.comp hx.isNC (admissible_nc.cup n' j hj)
  obtain ⟨z, hz⟩ := ev_exists T hrNC
  have ex : x = T.comp z (T.cap n' j) := IHp _ _ _ _ hx (Ev.capB j hj hz) hp
  have ey : y = T.comp (T.cup m' i) z := IHq _ _ _ _ hy (Ev.cup i hi hz) hq
  rw [ex, ey, T.comp_assoc]

theorem ev_unique_aux (N : ℕ) : ∀ (n m : ℕ), n + m = N → ∀ (p q : Part (Fin n) (Fin m)) (x y : T.Hom n m),
    Ev T n m p x → Ev T n m q y → p = q → x = y := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro n m hN p q x y hx hy hpq
  cases hx with
  | id =>
    cases hy with
    | id => rfl
    | cup j hj _ => exact absurd hpq (idP_ne_cup j hj _)
    | capB j hj _ => exact absurd hpq (idP_ne_capB j hj _)
  | @cup _ m₁ i hi p₁ x₁ hx₁ =>
    cases hy with
    | id => exact absurd hpq.symm (idP_ne_cup i hi _)
    | @cup _ _ j hj q₁ y₁ hy₁ =>
      have IH' := IH (n + m₁) (by omega) n m₁ rfl
      rcases lt_trichotomy i j with hij | rfl | hij
      · by_cases h1 : j = i + 1
        · exact (cup_cup_sep i j hi hj hpq h1).elim
        obtain ⟨k, rfl⟩ : ∃ k, j = i + 2 + k := ⟨j - (i + 2), by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m₁ = m' + 2 := ⟨m₁ - 2, by omega⟩
        exact ev_cupcup_far i k (by omega) IH' hx₁ hy₁ hpq
      · rw [IH' p₁ q₁ x₁ y₁ hx₁ hy₁ (cup_cancel i hi hpq)]
      · by_cases h1 : i = j + 1
        · exact (cup_cup_sep j i hj hi hpq.symm h1).elim
        obtain ⟨k, rfl⟩ : ∃ k, i = j + 2 + k := ⟨i - (j + 2), by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m₁ = m' + 2 := ⟨m₁ - 2, by omega⟩
        exact (ev_cupcup_far j k (by omega) IH' hy₁ hx₁ hpq.symm).symm
    | @capB n₁ _ j hj q₁ y₁ hy₁ =>
      exact ev_cup_capB i j hi hj (IH _ (by omega) _ _ rfl) (IH _ (by omega) _ _ rfl) hx₁ hy₁ hpq
  | @capB n₁ _ i hi p₁ x₁ hx₁ =>
    cases hy with
    | id => exact absurd hpq.symm (idP_ne_capB i hi _)
    | @cup _ m₁ j hj q₁ y₁ hy₁ =>
      exact (ev_cup_capB j i hj hi (IH _ (by omega) _ _ rfl) (IH _ (by omega) _ _ rfl) hy₁ hx₁
        hpq.symm).symm
    | @capB _ _ j hj q₁ y₁ hy₁ =>
      have IH' := IH (n₁ + m) (by omega) n₁ m rfl
      rcases lt_trichotomy i j with hij | rfl | hij
      · by_cases h1 : j = i + 1
        · exact (capB_capB_sep i j hi hj hpq h1).elim
        obtain ⟨k, rfl⟩ : ∃ k, j = i + 2 + k := ⟨j - (i + 2), by omega⟩
        obtain ⟨n', rfl⟩ : ∃ n', n₁ = n' + 2 := ⟨n₁ - 2, by omega⟩
        exact ev_capcap_far i k (by omega) IH' hx₁ hy₁ hpq
      · rw [IH' p₁ q₁ x₁ y₁ hx₁ hy₁ (capB_cancel i hi hpq)]
      · by_cases h1 : i = j + 1
        · exact (capB_capB_sep j i hj hi hpq.symm h1).elim
        obtain ⟨k, rfl⟩ : ∃ k, i = j + 2 + k := ⟨i - (j + 2), by omega⟩
        obtain ⟨n', rfl⟩ : ∃ n', n₁ = n' + 2 := ⟨n₁ - 2, by omega⟩
        exact (ev_capcap_far j k (by omega) IH' hy₁ hx₁ hpq.symm).symm

/-- **Coherence**: all loop-free derivations of a diagram have the same value in any `TLCat`. -/
theorem Ev.unique {n m : ℕ} {p : Part (Fin n) (Fin m)} {x y : T.Hom n m} (hx : Ev T n m p x)
    (hy : Ev T n m p y) : x = y :=
  ev_unique_aux _ n m rfl p p x y hx hy rfl

end unique


/-! ### The key lemma: a cap on top of an evaluated diagram -/

theorem Ev.cap_top_aux {n M : ℕ} {p : Part (Fin n) (Fin M)} {x : T.Hom n M} (h : Ev T n M p x) :
    ∀ (m i : ℕ) (hM : M = m + 2) (_ : i ≤ m), ∃ y,
      Ev T n m (comp (capP m i) (hM ▸ p)) y ∧
        T.comp (T.cap m i) (hM ▸ x) = T.δ ^ nloops (capP m i) (hM ▸ p) • y := by
  induction h with
  | id n =>
    intro m i hM hi
    subst hM
    refine ⟨T.comp (T.id m) (T.cap m i), ?_, ?_⟩
    · rw [comp_idP, ← idP_comp m (capP m i)]; exact Ev.capB i hi (Ev.id m)
    · rw [nloops_idP_right, pow_zero, one_smul, T.comp_id, T.id_comp]
  | @cup n m₁ j hj p₁ x₁ hx₁ ih =>
    intro m i hM hi
    obtain rfl : m = m₁ := by omega
    simp only
    rcases lt_trichotomy i j with hij | rfl | hij
    · by_cases h1 : j = i + 1
      · subst h1
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine ⟨x₁, ?_, ?_⟩
        · rw [← comp_assoc', zig_comp m' i (by omega), idP_comp]; exact hx₁
        · rw [nloops_zig_top i (by omega), pow_zero, one_smul, ← T.comp_assoc, T.zig m' i (by omega), T.id_comp]
      · obtain ⟨k, rfl⟩ : ∃ k, j = i + 2 + k := ⟨j - (i + 2), by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        obtain ⟨y₁, hy₁, e₁⟩ := ih m' i rfl (by omega)
        simp only at hy₁ e₁
        refine ⟨T.comp (T.cup m' (i + k)) y₁, ?_, ?_⟩
        · rw [← comp_assoc', cup_cap_comp m' i k (by omega), comp_assoc']
          exact Ev.cup (i + k) (by omega) hy₁
        · have hl : nloops (capP (m' + 2) i) (comp (cupP (m' + 2) (i + 2 + k)) p₁) =
              nloops (capP m' i) p₁ := by
            have A := nloops_assoc (capP (m' + 2) i) (cupP (m' + 2) (i + 2 + k)) p₁
            have B := nloops_assoc (cupP m' (i + k)) (capP m' i) p₁
            rw [cup_cap_comp m' i k (by omega), cup_cap_nloops m' i k (by omega), nloops_cup _ _ (by omega)] at A
            rw [nloops_cup _ _ (by omega), nloops_cup _ _ (by omega)] at B
            omega
          rw [hl, ← T.comp_assoc, T.cup_cap m' i k (by omega), T.comp_assoc, e₁, T.comp_smul_right]
    · refine ⟨x₁, ?_, ?_⟩
      · rw [← comp_assoc', loop_comp m i hi, idP_comp]; exact hx₁
      · rw [nloops_loop_top i hi, pow_one, ← T.comp_assoc, T.loop m i hi, T.comp_smul_left, T.id_comp]
    · by_cases h1 : i = j + 1
      · subst h1
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine ⟨x₁, ?_, ?_⟩
        · rw [← comp_assoc', zag_comp m' j (by omega), idP_comp]; exact hx₁
        · rw [nloops_zag_top j (by omega), pow_zero, one_smul, ← T.comp_assoc, T.zag m' j (by omega), T.id_comp]
      · obtain ⟨k, rfl⟩ : ∃ k, i = j + 2 + k := ⟨i - (j + 2), by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
        obtain ⟨y₁, hy₁, e₁⟩ := ih m' (j + k) rfl (by omega)
        simp only at hy₁ e₁
        refine ⟨T.comp (T.cup m' j) y₁, ?_, ?_⟩
        · rw [← comp_assoc', cap_cup_comp m' j k (by omega), comp_assoc']
          exact Ev.cup j (by omega) hy₁
        · have hl : nloops (capP (m' + 2) (j + 2 + k)) (comp (cupP (m' + 2) j) p₁) =
              nloops (capP m' (j + k)) p₁ := by
            have A := nloops_assoc (capP (m' + 2) (j + 2 + k)) (cupP (m' + 2) j) p₁
            have B := nloops_assoc (cupP m' j) (capP m' (j + k)) p₁
            rw [cap_cup_comp m' j k (by omega), cap_cup_nloops m' j k (by omega), nloops_cup _ _ (by omega)] at A
            rw [nloops_cup _ _ (by omega), nloops_cup _ _ (by omega)] at B
            omega
          rw [hl, ← T.comp_assoc, T.cap_cup m' j k (by omega), T.comp_assoc, e₁, T.comp_smul_right]
  | @capB n₁ M j hj p₁ x₁ hx₁ ih =>
    intro m i hM hi
    subst hM
    obtain ⟨y₁, hy₁, e₁⟩ := ih m i rfl hi
    simp only at hy₁ e₁ ⊢
    refine ⟨T.comp y₁ (T.cap n₁ j), ?_, ?_⟩
    · rw [← comp_assoc']; exact Ev.capB j hj hy₁
    · have hl : nloops (capP m i) (comp p₁ (capP n₁ j)) = nloops (capP m i) p₁ := by
        have A := nloops_assoc (capP m i) p₁ (capP n₁ j)
        rw [nloops_capB _ _ hj, nloops_capB _ _ hj] at A
        omega
      rw [hl, ← T.comp_assoc, e₁, T.comp_smul_left]

/-- **The key lemma.** A cap on top of an evaluated diagram is `δ^(loops closed)` times an evaluated diagram. -/
theorem Ev.cap_top {n m : ℕ} {p : Part (Fin n) (Fin (m + 2))} {x : T.Hom n (m + 2)} (h : Ev T n (m + 2) p x)
    (i : ℕ) (hi : i ≤ m) : ∃ y, Ev T n m (comp (capP m i) p) y ∧
      T.comp (T.cap m i) x = T.δ ^ nloops (capP m i) p • y :=
  h.cap_top_aux m i rfl hi

/-- Stacking two evaluated diagrams. -/
theorem Ev.stack {m k : ℕ} {a : Part (Fin m) (Fin k)} {x : T.Hom m k} (ha : Ev T m k a x) :
    ∀ {n : ℕ} {b : Part (Fin n) (Fin m)} {y : T.Hom n m}, Ev T n m b y →
      ∃ z, Ev T n k (comp a b) z ∧ T.comp x y = T.δ ^ nloops a b • z := by
  induction ha with
  | id m =>
    intro n b y hb
    exact ⟨y, by rw [idP_comp]; exact hb, by rw [nloops_idP_left, pow_zero, one_smul, T.id_comp]⟩
  | @cup m k₁ i hi a₁ x₁ ha₁ ih =>
    intro n b y hb
    obtain ⟨z, hz, e⟩ := ih hb
    refine ⟨T.comp (T.cup k₁ i) z, by rw [comp_assoc']; exact Ev.cup i hi hz, ?_⟩
    have hl : nloops (comp (cupP k₁ i) a₁) b = nloops a₁ b := by
      have A := nloops_assoc (cupP k₁ i) a₁ b
      rw [nloops_cup _ _ hi, nloops_cup _ _ hi] at A; omega
    rw [hl, T.comp_assoc, e, T.comp_smul_right]
  | @capB m₁ k j hj a₁ x₁ ha₁ ih =>
    intro n b y hb
    obtain ⟨y', hy', e'⟩ := hb.cap_top j hj
    obtain ⟨z, hz, e⟩ := ih hy'
    refine ⟨z, by rw [comp_assoc']; exact hz, ?_⟩
    have hl : nloops (comp a₁ (capP m₁ j)) b = nloops a₁ (comp (capP m₁ j) b) + nloops (capP m₁ j) b := by
      have A := nloops_assoc a₁ (capP m₁ j) b
      rw [nloops_capB _ _ hj] at A; omega
    rw [hl, T.comp_assoc, e', T.comp_smul_right, e, smul_smul, pow_add, mul_comm]

/-- Adding a strand on the right. -/
theorem Ev.wr {n m : ℕ} {p : Part (Fin n) (Fin m)} {x : T.Hom n m} (h : Ev T n m p x) :
    Ev T (n + 1) (m + 1) (wrP p) (T.wr x) := by
  induction h with
  | id n => rw [wrP_idP, T.wr_id]; exact Ev.id _
  | cup i hi _ ih =>
    rw [← wrP_comp, wrP_cupP _ i hi, T.wr_comp, T.wr_cup _ i hi]; exact Ev.cup i (by omega) ih
  | capB i hi _ ih =>
    rw [← wrP_comp, wrP_capP _ i hi, T.wr_comp, T.wr_cap _ i hi]; exact Ev.capB i (by omega) ih


end JonesRec.TLC.Match
