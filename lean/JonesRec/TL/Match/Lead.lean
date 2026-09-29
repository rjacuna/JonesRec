import JonesRec.TL.Match.Skip

/-!
# The matchings model: the leading label of a non-crossing matching

The combinatorial half of faithfulness of the tensor model. Read a non-crossing perfect matching `p` of the
`n + m` boundary points along the counterclockwise position `pos` (`TL/Match/NC.lean`). Its **leading label**
`leadL p` puts the bit `0` at the first end of every arc and `1` at the second. A labelling `ℓ` of the boundary by
bits is **opposite on `p`** (`Opp p ℓ`) when the two ends of every arc carry different bits; after bending the top
points down, these are exactly the basis entries on which the tensor image of `p` can be nonzero. The **key** of a
labelling is `key ℓ = ∑_{ℓ u = 0} pos u`.

* `key_le`, `eq_of_key_eq`: among the labellings opposite on `p`, the leading label has the smallest key, and it
  is the only one with that key (arc by arc, putting the `0` on the earlier end is cheaper).
* `leadL_opp`: the leading label is opposite on `p`.
* `leadL_inj`: the leading label determines the non-crossing matching (the Dyck word of openers and closers
  determines the bracketing). A counting argument, `no_shorter`: two non-crossing matchings with the same
  openers cannot close the arc of an opener at different points.

Nothing here involves a field or a loop value; these are statements about `Part (Fin n) (Fin m)` and `IsNC`.
-/

namespace JonesRec.TLC.Match
open Function Classical

variable {n m : ℕ}

/-- The leading label of `p`: `0` at the first end of every arc (the end with the smaller position), `1` at the
second. -/
noncomputable def leadL (p : Part (Fin n) (Fin m)) (u : Fin n ⊕ Fin m) : Fin 2 :=
  if ∃ w, p u w ∧ pos u < pos w then 0 else 1

/-- `ℓ` is opposite on `p`: the two ends of every arc of `p` carry different bits. -/
def Opp (p : Part (Fin n) (Fin m)) (ℓ : Fin n ⊕ Fin m → Fin 2) : Prop :=
  ∀ u w, p u w → w ≠ u → ℓ u ≠ ℓ w

/-- The key of a labelling: the sum of the positions labelled `0`. -/
noncomputable def key (ℓ : Fin n ⊕ Fin m → Fin 2) : ℕ := ∑ u, if ℓ u = 0 then pos u else 0

/-- The points strictly inside an arc are matched inside it. -/
theorem inside {p : Part (Fin n) (Fin m)} (hp : IsNC p) {σ : Fin n ⊕ Fin m → Fin n ⊕ Fin m}
    (hσ : ∀ u w, p u w ↔ w = u ∨ w = σ u) (hσσ : ∀ u, σ (σ u) = u) {u v : Fin n ⊕ Fin m}
    (h1 : pos u < pos v) (h2 : pos v < pos (σ u)) : pos u < pos (σ v) ∧ pos (σ v) < pos (σ u) := by
  have pu : p u (σ u) := (hσ _ _).2 (Or.inr rfl)
  have pv : p v (σ v) := (hσ _ _).2 (Or.inr rfl)
  have n1 : pos (σ v) ≠ pos u := fun e => by
    have := pos_inj e; rw [← this, hσσ] at h2; omega
  have n2 : pos (σ v) ≠ pos (σ u) := fun e => by
    have := pos_inj e
    have : v = u := by rw [← hσσ v, this, hσσ]
    subst this; omega
  constructor
  · by_contra hc
    exact hp.nc (σ v) u v (σ u) (p.symm' pv) pu (by omega) h1 h2
  · by_contra hc
    exact hp.nc u v (σ u) (σ v) pu pv h1 h2 (by omega)

/-- The leading label through a partner function: `0` exactly when the partner comes later. -/
theorem leadL_eq {p : Part (Fin n) (Fin m)} {σ : Fin n ⊕ Fin m → Fin n ⊕ Fin m}
    (hσ : ∀ u w, p u w ↔ w = u ∨ w = σ u) (u : Fin n ⊕ Fin m) :
    leadL p u = if pos u < pos (σ u) then 0 else 1 := by
  unfold leadL; simp only [first_iff hσ u]

/-! ### The leading label is the unique key-minimum among opposite labels -/

/-- One arc `{u, σ u}` of an opposite labelling costs at least what the leading label costs, with equality only
if the two agree at `u`. -/
theorem pair_le {p : Part (Fin n) (Fin m)} {σ : Fin n ⊕ Fin m → Fin n ⊕ Fin m}
    (hσ : ∀ u w, p u w ↔ w = u ∨ w = σ u) (hσne : ∀ u, σ u ≠ u) (hσσ : ∀ u, σ (σ u) = u)
    {ℓ : Fin n ⊕ Fin m → Fin 2} (hℓ : Opp p ℓ) (u : Fin n ⊕ Fin m) :
    let F := fun (lab : Fin n ⊕ Fin m → Fin 2) (v : Fin n ⊕ Fin m) => if lab v = 0 then pos v else 0
    F (leadL p) u + F (leadL p) (σ u) ≤ F ℓ u + F ℓ (σ u) ∧
      (F ℓ u + F ℓ (σ u) = F (leadL p) u + F (leadL p) (σ u) → ℓ u = leadL p u) := by
  intro F
  have hne : ℓ u ≠ ℓ (σ u) := hℓ u (σ u) ((hσ _ _).2 (Or.inr rfl)) (hσne u)
  have hpne : pos u ≠ pos (σ u) := fun e => hσne u (pos_inj e).symm
  simp only [F, leadL_eq hσ, hσσ]
  have h01 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases h01 _ _ hne with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;>
    rcases lt_or_gt_of_ne hpne with h | h <;>
    simp [h, not_lt.2 h.le] <;> omega

/-- Twice the key, as a sum over the arcs `{u, σ u}` (each arc counted from both ends). -/
theorem two_key {σ : Fin n ⊕ Fin m → Fin n ⊕ Fin m} (hσσ : ∀ u, σ (σ u) = u) (ℓ : Fin n ⊕ Fin m → Fin 2) :
    2 * key ℓ = ∑ u, ((if ℓ u = 0 then pos u else 0) + (if ℓ (σ u) = 0 then pos (σ u) else 0)) := by
  have hinv : Involutive σ := hσσ
  rw [Finset.sum_add_distrib, two_mul, key]
  congr 1
  exact (Equiv.sum_comp hinv.toPerm (fun u => if ℓ u = 0 then pos u else 0)).symm

/-- **The leading label has the smallest key** among the labellings opposite on `p`. -/
theorem key_le {p : Part (Fin n) (Fin m)} (hp : IsNC p) {ℓ : Fin n ⊕ Fin m → Fin 2} (hℓ : Opp p ℓ) :
    key (leadL p) ≤ key ℓ := by
  obtain ⟨σ, hσ, hσne, hσσ⟩ := hp.partnerFun
  have := Finset.sum_le_sum (s := Finset.univ) fun u _ => (pair_le hσ hσne hσσ hℓ u).1
  rw [← two_key hσσ, ← two_key hσσ] at this
  omega

/-- **The key minimum is unique**: an opposite labelling with the key of the leading label is the leading label. -/
theorem eq_of_key_eq {p : Part (Fin n) (Fin m)} (hp : IsNC p) {ℓ : Fin n ⊕ Fin m → Fin 2} (hℓ : Opp p ℓ)
    (h : key ℓ = key (leadL p)) : ℓ = leadL p := by
  obtain ⟨σ, hσ, hσne, hσσ⟩ := hp.partnerFun
  have hle : ∀ u ∈ Finset.univ, _ := fun u (_ : u ∈ Finset.univ) => (pair_le hσ hσne hσσ hℓ u).1
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by rw [← two_key hσσ, ← two_key hσσ, h])
  funext u
  exact (pair_le hσ hσne hσσ hℓ u).2 (heq u (Finset.mem_univ u)).symm

/-- The leading label is opposite on `p`. -/
theorem leadL_opp {p : Part (Fin n) (Fin m)} (hp : IsNC p) : Opp p (leadL p) := by
  obtain ⟨σ, hσ, hσne, hσσ⟩ := hp.partnerFun
  intro u w huw hne
  have hw : w = σ u := ((hσ u w).1 huw).resolve_left hne
  subst hw
  have hpne : pos u ≠ pos (σ u) := fun e => hσne u (pos_inj e).symm
  rw [leadL_eq hσ, leadL_eq hσ, hσσ]
  rcases lt_or_gt_of_ne hpne with h | h <;>
    simp [h, not_lt.2 h.le]

/-! ### The leading label determines the matching -/

/-- The counting step: if `u` opens an arc of `σ` and of `τ` (same openers), the arc of `σ` cannot end strictly
before the arc of `τ`.  Inside `(u, σ u]` the matching `σ` has one more closer than opener; `τ` sends the closers
of that interval injectively to openers in it. -/
theorem no_shorter {σ τ : Fin n ⊕ Fin m → Fin n ⊕ Fin m} {p q : Part (Fin n) (Fin m)} (hp : IsNC p) (hq : IsNC q)
    (hσ : ∀ u w, p u w ↔ w = u ∨ w = σ u) (hσσ : ∀ u, σ (σ u) = u) (hσne : ∀ u, σ u ≠ u)
    (hτ : ∀ u w, q u w ↔ w = u ∨ w = τ u) (hττ : ∀ u, τ (τ u) = u) (hτne : ∀ u, τ u ≠ u)
    (hl : ∀ v, pos v < pos (σ v) ↔ pos v < pos (τ v)) {u : Fin n ⊕ Fin m}
    (hu : pos u < pos (σ u)) (hlt : pos (σ u) < pos (τ u)) : False := by
  have hu' : pos u < pos (τ u) := by omega
  let J := Finset.univ.filter (fun v : Fin n ⊕ Fin m => pos u < pos v ∧ pos v ≤ pos (σ u))
  let Jo := J.filter (fun v => pos v < pos (σ v))
  let Jc := J.filter (fun v => ¬ pos v < pos (σ v))
  have pne : ∀ v, pos v ≠ pos (σ v) := fun v e => hσne v (pos_inj e).symm
  have pne' : ∀ v, pos v ≠ pos (τ v) := fun v e => hτne v (pos_inj e).symm
  -- (a) τ : closers of J → openers of J, injective
  have ha : Jc.card ≤ Jo.card := by
    refine Finset.card_le_card_of_injOn τ (fun v hv => ?_) (fun a _ b _ e => by rw [← hττ a, e, hττ])
    simp only [Jc, Jo, J, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hv ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    have h3' : ¬ pos v < pos (τ v) := fun h => h3 ((hl v).2 h)
    have h4 : pos (τ v) < pos v := by have := pne' v; omega
    have hin := inside hq hτ hττ h1 (by omega)
    refine ⟨⟨hin.1, by omega⟩, (hl _).2 ?_⟩
    rw [hττ]; exact h4
  -- (b) σ : openers of J → closers of J other than σ u, injective
  have hb : Jo.card ≤ (Jc.erase (σ u)).card := by
    refine Finset.card_le_card_of_injOn σ (fun v hv => ?_) (fun a _ b _ e => by rw [← hσσ a, e, hσσ])
    simp only [Jc, Jo, J, Finset.coe_filter, Finset.coe_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hv ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    have hvne : v ≠ σ u := by
      rintro rfl; rw [hσσ] at h3; omega
    have h2' : pos v < pos (σ u) := by
      rcases Nat.lt_or_ge (pos v) (pos (σ u)) with h | h
      · exact h
      · exact absurd (pos_inj (by omega)) hvne
    have hin := inside hp hσ hσσ h1 h2'
    refine ⟨⟨⟨hin.1, hin.2.le⟩, ?_⟩, fun e => ?_⟩
    · rw [hσσ]; omega
    · have : v = u := by rw [← hσσ v, e, hσσ]
      subst this; omega
  have hmem : σ u ∈ Jc := by
    simp only [Jc, J, Finset.mem_filter, Finset.mem_univ, true_and, hσσ]
    omega
  have := Finset.card_erase_of_mem hmem
  have := Finset.card_pos.2 ⟨_, hmem⟩
  omega

/-- **The leading label determines a non-crossing matching.** -/
theorem leadL_inj {p q : Part (Fin n) (Fin m)} (hp : IsNC p) (hq : IsNC q) (h : leadL p = leadL q) : p = q := by
  obtain ⟨σ, hσ, hσne, hσσ⟩ := hp.partnerFun
  obtain ⟨τ, hτ, hτne, hττ⟩ := hq.partnerFun
  have hl : ∀ v, pos v < pos (σ v) ↔ pos v < pos (τ v) := by
    intro v
    have := congrFun h v
    rw [leadL_eq hσ, leadL_eq hτ] at this
    constructor <;> intro hh <;> by_contra hc <;> simp [hh, hc] at this
  have hopen : ∀ u, pos u < pos (σ u) → σ u = τ u := by
    intro u hu
    by_contra hne
    have hpne : pos (σ u) ≠ pos (τ u) := fun e => hne (pos_inj e)
    rcases lt_or_gt_of_ne hpne with hlt | hlt
    · exact no_shorter hp hq hσ hσσ hσne hτ hττ hτne hl hu hlt
    · exact no_shorter hq hp hτ hττ hτne hσ hσσ hσne (fun v => (hl v).symm) ((hl u).1 hu) hlt
  have hall : ∀ u, σ u = τ u := by
    intro u
    by_cases hu : pos u < pos (σ u)
    · exact hopen u hu
    · have hpne : pos u ≠ pos (σ u) := fun e => hσne u (pos_inj e).symm
      have h' : pos (σ u) < pos (σ (σ u)) := by rw [hσσ]; omega
      have e := hopen (σ u) h'
      rw [hσσ] at e
      have e2 := congrArg τ e
      rw [hττ] at e2
      exact e2.symm
  ext u w
  rw [hσ, hτ, hall]

end JonesRec.TLC.Match

#print axioms JonesRec.TLC.Match.key_le
#print axioms JonesRec.TLC.Match.eq_of_key_eq
#print axioms JonesRec.TLC.Match.leadL_opp
#print axioms JonesRec.TLC.Match.leadL_inj
