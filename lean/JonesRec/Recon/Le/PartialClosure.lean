import JonesRec.Recon.Le.CableFunctor

/-!
# Closing strands of a cable

`LeBand.lean` closes the last strand of a reference diagram by `pcP A = cap ∘ wrP A ∘ cup` and the last `k` strands by
`pcIterP k`; the Lê band of a closed braid on `m` strands closes `(m − 1) n` of the `m n` strands of the level-`n`
reference.  This file computes these closures intrinsically and shows that they commute with the `n`-cable of
`CableFunctor.lean`, for every partition (no planarity, no pairing, knot or not).

* **`pcP_eq`**: `pcP A = (A ⊔ pairS (inl last) (inr last)).comap castSucc`: closing the last strand joins its bottom
  and top ends and forgets them.  From `comp_cap` and its mirror `comp_cupB` (a cup under a diagram), then pointwise
  through `wrπ`.
* **`pcIterP_eq`**: `pcIterP k A = (A ⊔ clS (M ≤ ·)).comap castAdd`, where the closure setoid `clS C` joins the two
  ends `inl x`, `inr x` of every point `x` with `C x` (`clS_succ` splits off the last strand; `comap_sup_map` does
  the rest).
* **`pcIterP_cab`**: `pcIterP n (cab n A) = cab n (pcP A)` on `Fin (n * a + n)`, with no cast; and
  **`pcIterP_cab_mul`**: `pcIterP (n j) (cab n R) = cab n (pcIterP j R)` after the cast `n (a + j) = n a + n j`
  (`pcIterP_cab_core` has the sizes as free parameters).  The closure setoid of the last `n j` positions is the
  `n`-cable of the closure setoid of the last `j` blocks (`prodP_clS`, `clS_comap`), because the twist of a position
  is the same at its two ends; copies commute with joins (`prodP_sup`) and with relabelling (`prodP_comap_map`).

With `ncl_cab` the cut of a cabled diagram closes to `n` times the circles of the level-`1` cut
(`ncl_pcIterP_cab_mul`).
`pairS`, `sup_pairS_iff`, `comap_sup_map`, `map_le_iff`, `comap_sup_of_bij`, `comp_cap`, `skip`, `wrP`, `wrπ`,
`addPt`, `dual` are from `TL/Match`; `pcP`, `pcIterP` from `LeBand.lean`.
-/

namespace JonesRec.Recon.Le
open JonesRec.TLC JonesRec.TLC.Match
open Function hiding comp

/-- The closure setoid on the two ends `X ⊕ X`: it joins `inl x` and `inr x` for every point `x` with `C x`, and
nothing else. -/
def clS {X : Type*} (C : X → Prop) : Setoid (X ⊕ X) where
  r u w := u = w ∨ (C (Sum.elim id id u) ∧ Sum.elim id id u = Sum.elim id id w)
  iseqv := by
    refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
    · rintro u w (rfl | ⟨h1, h2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h2 ▸ h1, h2.symm⟩
    · rintro u w z (rfl | ⟨h1, h2⟩) (rfl | ⟨h1', h2'⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨h1', h2'⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2.trans h2'⟩

theorem clS_iff {X : Type*} (C : X → Prop) (u w : X ⊕ X) :
    clS C u w ↔ u = w ∨ (C (Sum.elim id id u) ∧ Sum.elim id id u = Sum.elim id id w) := Iff.rfl

/-- The setoid joining two points, explicitly. -/
theorem pairS_iff {V : Type*} (a b u w : V) : pairS a b u w ↔ u = w ∨ (u = a ∧ b = w) ∨ (u = b ∧ a = w) := by
  have := sup_pairS_iff (⊥ : Setoid V) a b u w
  rw [bot_sup_eq, Setoid.bot_def] at this
  exact this

/-- Joining the two ends of one point is its closure setoid. -/
theorem pairS_ends {X : Type*} (x : X) : pairS (Sum.inl x) (Sum.inr x) = clS (· = x) := by
  ext u w
  rw [pairS_iff, clS_iff]
  rcases u with u | u <;> rcases w with w | w <;> simp <;> grind

/-- The closure setoid pulled back along an injection. -/
theorem clS_comap {X Y : Type*} (C : X → Prop) (e : Y → X) (he : Injective e) :
    (clS C).comap (Sum.map e e) = clS (C ∘ e) := by
  ext u w
  rw [Setoid.comap_rel, clS_iff, clS_iff]
  rcases u with u | u <;> rcases w with w | w <;> simp [he.eq_iff]

/-- **A cup under a diagram** (the mirror of `comp_cap`): the composite joins the two cupped points and forgets
them. -/
theorem comp_cupB {γ : Type*} (n i : ℕ) (hi : i ≤ n) (x : Part (Fin (n + 2)) γ) :
    comp x (cupP n i) = (x ⊔ pairS (Sum.inl ⟨i, by omega⟩) (Sum.inl ⟨i + 1, by omega⟩)).comap
      (Sum.map (skip n i) id) := by
  rw [← dual_dual (comp x (cupP n i)), dual_comp, dual_cupP, comp_cap n i hi]
  ext u w
  have e : ∀ v : Fin n ⊕ γ, Sum.swap (Sum.map id (skip n i) (Sum.swap v)) = Sum.map (skip n i) id v := by
    rintro (_ | _) <;> rfl
  unfold dual
  simp only [Setoid.comap_rel, sup_pairS_iff, e, Sum.swap_inr]

/-- `wrP` pointwise, and `wrπ` at the added strand and at the old ones. -/
theorem wrP_apply {a b : ℕ} (A : Part (Fin a) (Fin b)) (u w : Fin (a + 1) ⊕ Fin (b + 1)) :
    wrP A u w ↔ addPt A (wrπ a b u) (wrπ a b w) := Iff.rfl
theorem wrπ_inl_castSucc (a b : ℕ) (j : Fin a) : wrπ a b (Sum.inl j.castSucc) = Sum.inl (Sum.inl j) := by
  simp [wrπ]
theorem wrπ_inr_castSucc (a b : ℕ) (j : Fin b) : wrπ a b (Sum.inr j.castSucc) = Sum.inl (Sum.inr j) := by
  simp [wrπ]
theorem wrπ_inl_last (a b : ℕ) : wrπ a b (Sum.inl (Fin.last a)) = Sum.inr () := by simp [wrπ]
theorem wrπ_inr_last (a b : ℕ) : wrπ a b (Sum.inr (Fin.last b)) = Sum.inr () := by simp [wrπ]

/-- **The intrinsic partial closure**: closing the last strand joins its two ends and forgets them, for every
partition. -/
theorem pcP_eq {m : ℕ} (A : Part (Fin (m + 1)) (Fin (m + 1))) :
    pcP A = (A ⊔ pairS (Sum.inl (Fin.last m)) (Sum.inr (Fin.last m))).comap
      (Sum.map Fin.castSucc Fin.castSucc) := by
  ext u w
  rw [pcP, comp_cap m m le_rfl, comp_cupB m m le_rfl]
  have h2 : ∀ h, (⟨m, h⟩ : Fin (m + 2)) = Fin.castSucc (Fin.last m) := fun _ => rfl
  have h3 : ∀ h, (⟨m + 1, h⟩ : Fin (m + 2)) = Fin.last (m + 1) := fun _ => rfl
  have hs : ∀ j : Fin m, skip m m j = Fin.castSucc (Fin.castSucc j) := fun j => by
    simp [skip, Fin.ext_iff]
  rcases u with j | j <;> rcases w with k | k <;>
  simp only [Setoid.comap_rel, sup_pairS_iff, Sum.map_inl, Sum.map_inr, id_eq, hs, h2, h3, wrP_apply,
    wrπ_inl_castSucc, wrπ_inr_castSucc, wrπ_inl_last, wrπ_inr_last, addPt_inl_inl, addPt_inl_inr,
    addPt_inr_inl, addPt_inr_inr] <;> tauto


/-- Copies of a closure setoid close every copy. -/
theorem prodP_clS {X F : Type*} (C : X → Prop) : prodP F (clS C) = clS (fun p : X × F => C p.1) := by
  ext u w
  rw [prodP_iff, clS_iff, clS_iff]
  rcases u with ⟨x, s⟩ | ⟨x, s⟩ <;> rcases w with ⟨y, t⟩ | ⟨y, t⟩ <;> simp [pf2, pi2] <;> tauto

/-- Copies commute with relabelling the two ends. -/
theorem prodP_comap_map {F α β α' β' : Type*} (f : α' → α) (g : β' → β) (x : Part α β) :
    prodP F (x.comap (Sum.map f g)) = (prodP F x).comap (Sum.map (Prod.map f id) (Prod.map g id)) := by
  ext u w; rcases u with ⟨u, s⟩ | ⟨u, s⟩ <;> rcases w with ⟨w, t⟩ | ⟨w, t⟩ <;> rfl

/-- Closing the last `k + 1` strands: the last one, then the `k` before it. -/
theorem clS_succ (M k : ℕ) :
    clS (fun p : Fin (M + (k + 1)) => M ≤ (p : ℕ)) =
      pairS (Sum.inl (Fin.last (M + k))) (Sum.inr (Fin.last (M + k))) ⊔
        (clS (fun p : Fin (M + k) => M ≤ (p : ℕ))).map (Sum.map Fin.castSucc Fin.castSucc) := by
  rw [pairS_ends]
  apply le_antisymm
  · have key : ∀ x : Fin (M + k + 1), M ≤ (x : ℕ) →
        (clS (· = Fin.last (M + k)) ⊔ (clS (fun p : Fin (M + k) => M ≤ (p : ℕ))).map
          (Sum.map Fin.castSucc Fin.castSucc)) (Sum.inl x) (Sum.inr x) := by
      intro x hx
      induction x using Fin.lastCases with
      | last => exact (le_sup_left : clS (· = Fin.last (M + k)) ≤ _) (Or.inr ⟨rfl, rfl⟩)
      | cast j =>
        refine (le_sup_right : _ ≤ clS (· = Fin.last (M + k)) ⊔ _) (Setoid.le_comap_map
          (show clS (fun p : Fin (M + k) => M ≤ (p : ℕ)) (Sum.inl j) (Sum.inr j) from Or.inr ⟨?_, rfl⟩))
        simpa using hx
    rintro u w (rfl | ⟨h1, h2⟩)
    · exact Setoid.refl' _ u
    · rcases u with u | u <;> rcases w with w | w <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at h1 h2 <;>
        subst h2
      · exact Setoid.refl' _ _
      · exact key u h1
      · exact Setoid.symm' _ (key u h1)
      · exact Setoid.refl' _ _
  · refine sup_le ?_ ?_
    · rintro u w (rfl | ⟨h1, h2⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, h2⟩
        rw [h1]; simp
    · rw [map_le_iff, clS_comap _ _ (Fin.castSucc_injective _)]
      exact le_rfl

/-- **The iterated partial closure, intrinsically**: closing the last `k` strands joins the two ends of each of them
and forgets them, for every partition. -/
theorem pcIterP_eq {M : ℕ} : ∀ (k : ℕ) (A : Part (Fin (M + k)) (Fin (M + k))),
    pcIterP k A = (A ⊔ clS (fun p : Fin (M + k) => M ≤ (p : ℕ))).comap (Sum.map (Fin.castAdd k) (Fin.castAdd k))
  | 0, A => by
    have h : clS (fun p : Fin (M + 0) => M ≤ (p : ℕ)) ≤ A := by
      rintro u w (rfl | ⟨h1, -⟩)
      · exact A.refl' u
      · exact absurd h1 (by have := (Sum.elim id id u).isLt; omega)
    rw [sup_eq_left.2 h]
    ext u w; rcases u with u | u <;> rcases w with w | w <;> rfl
  | k + 1, A => by
    rw [pcIterP, pcIterP_eq k (pcP A), pcP_eq, ← comap_sup_map, sup_assoc, ← clS_succ, ← Setoid.comap_comp]
    congr 1
    funext v; rcases v with v | v <;> rfl

/-- The cable of a partial closure, with the sizes as free parameters (`M = n a`, `M + k = n (a + j)`). -/
theorem pcIterP_cab_core (n a j M k : ℕ) (hM : n * a = M) (hk : n * (a + j) = M + k)
    (R : Part (Fin (a + j)) (Fin (a + j))) :
    pcIterP k (relab (finCongr hk.symm) (finCongr hk.symm) (cab n R)) =
      relab (finCongr hM.symm) (finCongr hM.symm) (cab n (pcIterP j R)) := by
  rw [pcIterP_eq, pcIterP_eq]
  set e : Fin (M + k) ≃ Fin (a + j) × Fin n := (finCongr hk.symm).trans (cabE (a + j) n) with he
  have hC : clS (fun p : Fin (M + k) => M ≤ (p : ℕ)) =
      (prodP (Fin n) (clS (fun q : Fin (a + j) => a ≤ (q : ℕ)))).comap (Equiv.sumCongr e e) := by
    rw [show (Equiv.sumCongr e e : _ → _) = Sum.map e e from rfl, prodP_clS, clS_comap _ _ e.injective]
    congr 1
    funext p
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · have := p.isLt; simp at hk; omega
      · exact h
    apply propext
    simp only [Function.comp_apply, he, Equiv.trans_apply, cabE_fst, finCongr_apply, Fin.val_cast]
    rw [Nat.le_div_iff_mul_le hn, show a * n = M by rw [Nat.mul_comm]; exact hM]
  have hL : relab (finCongr hk.symm) (finCongr hk.symm) (cab n R) =
      (prodP (Fin n) R).comap (Equiv.sumCongr e e) := by
    ext u w; rcases u with u | u <;> rcases w with w | w <;> rfl
  rw [hL, hC, ← comap_sup_of_bij, ← prodP_sup, ← Setoid.comap_comp]
  have key : ∀ p : Fin M, e (Fin.castAdd k p) = Prod.map (Fin.castAdd j) id (cabE a n (finCongr hM.symm p)) := by
    intro p
    obtain ⟨h1, h2⟩ := cabE_congr ((finCongr hk.symm) (Fin.castAdd k p)) ((finCongr hM.symm) p) rfl
    exact Prod.ext (Fin.ext h1) h2
  have hfun : (⇑(Equiv.sumCongr e e) ∘ Sum.map (Fin.castAdd k) (Fin.castAdd k)) =
      Sum.map (Prod.map (Fin.castAdd j) id ∘ cabE a n ∘ finCongr hM.symm)
        (Prod.map (Fin.castAdd j) id ∘ cabE a n ∘ finCongr hM.symm) := by
    funext v; rcases v with p | p <;> simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr,
      Equiv.sumCongr_apply, key]
  rw [hfun]
  ext u w; rcases u with u | u <;> rcases w with w | w <;> exact Iff.rfl

/-- **The partial closure of a cable**: closing the last `n` strands of the `n`-cable is the `n`-cable of closing the
last strand, for every partition. -/
theorem pcIterP_cab (n a : ℕ) (A : Part (Fin (a + 1)) (Fin (a + 1))) :
    pcIterP (m := n * a) n (cab n A) = cab n (pcP A) := by
  have := pcIterP_cab_core n a 1 (n * a) n rfl rfl A
  have e1 : ∀ {N : ℕ} (X : Part (Fin N) (Fin N)), relab (finCongr (rfl : N = N)) (finCongr rfl) X = X := by
    intro N X; ext u w; rcases u with u | u <;> rcases w with w | w <;> rfl
  rwa [e1, e1] at this

/-- **Closing `n j` strands of the `n`-cable is the `n`-cable of closing `j` strands**, for every partition (after the
cast `n (a + j) = n a + n j`). -/
theorem pcIterP_cab_mul (n a j : ℕ) (R : Part (Fin (a + j)) (Fin (a + j))) :
    pcIterP (m := n * a) (n * j) (relab (finCongr (Nat.mul_add n a j).symm) (finCongr (Nat.mul_add n a j).symm)
      (cab n R)) = cab n (pcIterP j R) := by
  have := pcIterP_cab_core n a j (n * a) (n * j) rfl (Nat.mul_add n a j) R
  have e1 : ∀ {N : ℕ} (X : Part (Fin N) (Fin N)), relab (finCongr (rfl : N = N)) (finCongr rfl) X = X := by
    intro N X; ext u w; rcases u with u | u <;> rcases w with w | w <;> rfl
  rwa [e1] at this

/-- **The circles of the cut of a cable**: `n` times the circles of the cut of the level-`1` diagram. -/
theorem ncl_pcIterP_cab_mul (n a j : ℕ) (R : Part (Fin (a + j)) (Fin (a + j))) :
    ncl (pcIterP (m := n * a) (n * j) (relab (finCongr (Nat.mul_add n a j).symm)
      (finCongr (Nat.mul_add n a j).symm) (cab n R))) = n * ncl (pcIterP j R) := by
  rw [pcIterP_cab_mul, ncl_cab]

end JonesRec.Recon.Le

#print axioms JonesRec.Recon.Le.comp_cupB
#print axioms JonesRec.Recon.Le.pcP_eq
#print axioms JonesRec.Recon.Le.pcIterP_eq
#print axioms JonesRec.Recon.Le.pcIterP_cab_core
#print axioms JonesRec.Recon.Le.pcIterP_cab
#print axioms JonesRec.Recon.Le.pcIterP_cab_mul
#print axioms JonesRec.Recon.Le.ncl_pcIterP_cab_mul
