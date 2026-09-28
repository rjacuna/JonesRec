import Mathlib

/-!
# The matchings model of the Temperley–Lieb category, I: setoid algebra

Model 2 of layer 1 (`Match.lean`) draws a diagram as a partition of its boundary points, i.e. a `Setoid` on
`bottom ⊕ top`, and stacks two diagrams by joining partitions on three layers and restricting to the outer two.
This file collects the generic facts about setoids that stacking needs; nothing here mentions `Fin` or diagrams.

* Restriction through a glued part (`comap_sup_map`, "Lemma L"), push-forward along an injection (`map_le_iff`,
  `map_sup`, `map_map`), and a pull-back square of injections (`comap_map_square`, "Lemma P").
* `innerSet r C`: the classes of `r` that miss `C` — the closed loops of a stacking are the classes of the join
  that miss the outer layers. Their number is unchanged by an injective push-forward (`ncard_innerSet_map`,
  "Lemma M"), splits over a glued part (`ncard_innerSet_sup`, "Lemma Q"), and is computed after a surjective
  collapse (`ncard_innerSet_comap`, "Lemma S").
* `pairS a b` joins two points (`sup_pairS_iff` is the explicit relation); `ker_sup_pairS` does it on a kernel.
* `addPt r`: one fresh isolated point on `V ⊕ Unit`, the gadget for "a cup on top" and "a strand on the right"
  (`card_quotient_addPt`, `ncard_innerSet_addPt`, `addPt_sup`).
-/

namespace JonesRec
namespace TLC
namespace Match

open Function

/-! ### Restriction and push-forward -/

/-- **Lemma L** (restriction through a glued part). -/
theorem comap_sup_map {S V : Type*} (e : S → V) (r : Setoid V) (t : Setoid S) :
    (r ⊔ t.map e).comap e = r.comap e ⊔ t := by
  apply le_antisymm
  · -- the target equivalence on `V`
    let R : Setoid V :=
      { r := fun u w => r u w ∨ ∃ s₁ s₂, r u (e s₁) ∧ (r.comap e ⊔ t) s₁ s₂ ∧ r (e s₂) w
        iseqv := by
          refine ⟨fun u => Or.inl (r.refl' u), ?_, ?_⟩
          · rintro u w (h | ⟨s₁, s₂, h1, h2, h3⟩)
            · exact Or.inl (r.symm' h)
            · exact Or.inr ⟨s₂, s₁, r.symm' h3, (r.comap e ⊔ t).symm' h2, r.symm' h1⟩
          · rintro u w z (h | ⟨s₁, s₂, h1, h2, h3⟩) (h' | ⟨s₁', s₂', h1', h2', h3'⟩)
            · exact Or.inl (r.trans' h h')
            · exact Or.inr ⟨s₁', s₂', r.trans' h h1', h2', h3'⟩
            · exact Or.inr ⟨s₁, s₂, h1, h2, r.trans' h3 h'⟩
            · refine Or.inr ⟨s₁, s₂', h1, ?_, h3'⟩
              have hm : (r.comap e ⊔ t) s₂ s₁' :=
                (le_sup_left : r.comap e ≤ r.comap e ⊔ t) (r.trans' h3 h1')
              exact (r.comap e ⊔ t).trans' ((r.comap e ⊔ t).trans' h2 hm) h2' }
    have hle : r ⊔ t.map e ≤ R := by
      refine sup_le (fun _ _ h => Or.inl h) ?_
      refine Setoid.eqvGen_le ?_
      rintro _ _ ⟨s₁, s₂, h, rfl, rfl⟩
      exact Or.inr ⟨s₁, s₂, r.refl' _, (le_sup_right : t ≤ r.comap e ⊔ t) h, r.refl' _⟩
    intro a b hab
    rcases hle hab with h | ⟨s₁, s₂, h1, h2, h3⟩
    · exact (le_sup_left : r.comap e ≤ r.comap e ⊔ t) h
    · have l1 : (r.comap e ⊔ t) a s₁ := (le_sup_left : r.comap e ≤ _) h1
      have l3 : (r.comap e ⊔ t) s₂ b := (le_sup_left : r.comap e ≤ _) h3
      exact (r.comap e ⊔ t).trans' ((r.comap e ⊔ t).trans' l1 h2) l3
  · refine sup_le (fun a b h => ?_) (fun a b h => ?_)
    · exact (le_sup_left : r ≤ r ⊔ t.map e) h
    · have : t ≤ (t.map e).comap e := Setoid.le_comap_map
      exact (le_sup_right : t.map e ≤ r ⊔ t.map e) (this h)

theorem map_le_iff {S V : Type*} (e : S → V) (t : Setoid S) (s : Setoid V) :
    t.map e ≤ s ↔ t ≤ s.comap e := by
  constructor
  · intro h a b hab
    exact h (Setoid.le_comap_map hab)
  · intro h
    refine Setoid.eqvGen_le ?_
    rintro _ _ ⟨a, b, hab, rfl, rfl⟩
    exact h hab

theorem map_sup {S V : Type*} (e : S → V) (a b : Setoid S) : (a ⊔ b).map e = a.map e ⊔ b.map e := by
  apply le_antisymm
  · rw [map_le_iff]
    exact sup_le ((map_le_iff e a _).1 le_sup_left) ((map_le_iff e b _).1 le_sup_right)
  · exact sup_le ((map_le_iff e a _).2 (le_trans le_sup_left Setoid.le_comap_map))
      ((map_le_iff e b _).2 (le_trans le_sup_right Setoid.le_comap_map))

theorem map_map {S U V : Type*} (f : S → U) (g : U → V) (t : Setoid S) :
    (t.map f).map g = t.map (g ∘ f) := by
  apply le_antisymm
  · rw [map_le_iff, map_le_iff, ← Setoid.comap_comp]; exact Setoid.le_comap_map
  · rw [map_le_iff, Setoid.comap_comp, ← map_le_iff, ← map_le_iff]

/-- **Lemma P**: a map followed by a comap across a pullback square of injections. -/
theorem comap_map_square {A U W V : Type*} (i : A → U) (j : A → W) (eU : U → V) (fW : W → V)
    (hU : Injective eU) (hW : Injective fW) (hj : Injective j) (hsq : ∀ a, eU (i a) = fW (j a))
    (hpb : ∀ u w, eU u = fW w → ∃ a, i a = u ∧ j a = w) (J : Setoid U) :
    (J.map eU).comap fW = (J.comap i).map j := by
  ext p q
  rw [Setoid.comap_rel]
  have hU' : Setoid.ker eU ≤ J := fun a b h => by rw [hU h]
  have hj' : Setoid.ker j ≤ J.comap i := fun a b h => by rw [hj h]
  have e1 := congrFun (congrFun (Setoid.coe_map_of_ker_le J eU hU') (fW p)) (fW q)
  have e2 := congrFun (congrFun (Setoid.coe_map_of_ker_le (J.comap i) j hj') p) q
  simp only [Pi.sup_apply, sup_Prop_eq] at e1 e2
  rw [e1, e2]
  constructor
  · rintro (⟨u, w, h, hu, hw⟩ | h)
    · obtain ⟨a, rfl, rfl⟩ := hpb u p hu
      obtain ⟨b, rfl, rfl⟩ := hpb w q hw
      exact Or.inl ⟨a, b, h, rfl, rfl⟩
    · exact Or.inr (hW h)
  · rintro (⟨a, b, h, rfl, rfl⟩ | rfl)
    · exact Or.inl ⟨i a, i b, h, hsq a, hsq b⟩
    · exact Or.inr rfl

/-! ### Inner classes (the loop counts) -/

/-- The classes of `r` that miss `C`. -/
def innerSet {V : Type*} (r : Setoid V) (C : Set V) : Set (Quotient r) :=
  {c | ∀ v, Quotient.mk r v = c → v ∉ C}

/-- If the `r`-class of `u` misses `range e`, gluing `t` along `e` does not enlarge it. -/
theorem rel_of_sup_map_of_miss {S V : Type*} (e : S → V) (r : Setoid V) (t : Setoid S) {u w : V}
    (hu : ∀ s, ¬ r u (e s)) (h : (r ⊔ t.map e) u w) : r u w := by
  let R : Setoid V :=
    { r := fun u w => r u w ∨ ((∃ s, r u (e s)) ∧ ∃ s, r w (e s))
      iseqv := by
        refine ⟨fun u => Or.inl (r.refl' u), ?_, ?_⟩
        · rintro u w (h | ⟨h1, h2⟩)
          · exact Or.inl (r.symm' h)
          · exact Or.inr ⟨h2, h1⟩
        · rintro u w z (h | ⟨⟨s, hs⟩, h2⟩) (h' | ⟨h1', ⟨s', hs'⟩⟩)
          · exact Or.inl (r.trans' h h')
          · obtain ⟨s'', hs''⟩ := h1'
            exact Or.inr ⟨⟨s'', r.trans' h hs''⟩, ⟨s', hs'⟩⟩
          · obtain ⟨s'', hs''⟩ := h2
            exact Or.inr ⟨⟨s, hs⟩, ⟨s'', r.trans' (r.symm' h') hs''⟩⟩
          · exact Or.inr ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ }
  have hle : r ⊔ t.map e ≤ R := by
    refine sup_le (fun _ _ h => Or.inl h) ?_
    refine Setoid.eqvGen_le ?_
    rintro _ _ ⟨s₁, s₂, _, rfl, rfl⟩
    exact Or.inr ⟨⟨s₁, r.refl' _⟩, ⟨s₂, r.refl' _⟩⟩
  rcases hle h with h | ⟨⟨s, hs⟩, _⟩
  · exact h
  · exact absurd hs (hu s)

/-- **Lemma M**: pushing a setoid forward along an injection does not change its inner classes. -/
theorem ncard_innerSet_map {U V : Type*} (eU : U → V) (hU : Injective eU) (J : Setoid U) (B : Set U)
    (C : Set V) (hC : ∀ v, v ∉ Set.range eU → v ∈ C) (hB : ∀ u, eU u ∈ C ↔ u ∈ B) :
    (innerSet (J.map eU) C).ncard = (innerSet J B).ncard := by
  have hker : Setoid.ker eU ≤ J := fun a b h => by rw [hU h]
  have hm := Setoid.coe_map_of_ker_le J eU hker
  let φ : Quotient J → Quotient (J.map eU) :=
    Quotient.map eU (fun a b h => Setoid.le_comap_map (f := eU) h)
  have hφ : Injective φ := by
    intro a b hab
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    apply Quotient.sound
    have h1 : (J.map eU) (eU a) (eU b) := Quotient.exact hab
    rwa [← Setoid.comap_rel, Setoid.comap_map_eq eU J hU] at h1
  have hset : innerSet (J.map eU) C = φ '' innerSet J B := by
    ext c
    induction c using Quotient.inductionOn with | h v => ?_
    constructor
    · intro hv
      have hvC : v ∉ C := hv v rfl
      obtain ⟨u, rfl⟩ : v ∈ Set.range eU := by by_contra h; exact hvC (hC v h)
      refine ⟨Quotient.mk J u, fun u' hu' => ?_, rfl⟩
      rw [← hB]
      exact hv (eU u') (Quotient.sound (Setoid.le_comap_map (f := eU) (Quotient.exact hu')))
    · rintro ⟨c', hc', hφc⟩
      induction c' using Quotient.inductionOn with | h u => ?_
      intro w hw
      have hw' : (J.map eU) w v := Quotient.exact hw
      have hvu : (J.map eU) v (eU u) := Quotient.exact hφc.symm
      have hwu := (J.map eU).trans' hw' hvu
      have := congrFun (congrFun hm w) (eU u)
      simp only [Pi.sup_apply, sup_Prop_eq] at this
      rw [this] at hwu
      rcases hwu with ⟨a, b, hab, rfl, hb⟩ | rfl
      · rw [hU hb] at hab
        rw [hB]
        exact hc' a (Quotient.sound hab)
      · rw [hB]; exact hc' u rfl
  rw [hset, Set.ncard_image_of_injective _ hφ]

/-- **Lemma Q**: the inner classes of `r ⊔ t.map e` (missing `e '' B`) are those of the restricted setoid
`r.comap e ⊔ t` (missing `B`) plus the classes of `r` that never reach `range e`. -/
theorem ncard_innerSet_sup {S V : Type*} [Finite V] (e : S → V) (he : Injective e) (r : Setoid V)
    (t : Setoid S) (B : Set S) :
    (innerSet (r ⊔ t.map e) (e '' B)).ncard =
      (innerSet (r.comap e ⊔ t) B).ncard + (innerSet r (Set.range e)).ncard := by
  rw [show r.comap e ⊔ t = (r ⊔ t.map e).comap e from (comap_sup_map e r t).symm]
  set R := r ⊔ t.map e with hR
  have hrR : r ≤ R := le_sup_left
  let φ : Quotient (R.comap e) → Quotient R := Quotient.map e (fun _ _ h => h)
  let ψ : Quotient r → Quotient R := Quotient.map id (fun _ _ h => hrR h)
  have hφ : Injective φ := by
    intro a b hab
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    exact Quotient.sound (Quotient.exact hab : R (e a) (e b))
  -- membership in the `r`-inner set, unpacked
  have miss : ∀ v, Quotient.mk r v ∈ innerSet r (Set.range e) → ∀ s, ¬ r v (e s) := by
    intro v hv s h
    exact hv (e s) (Quotient.sound (r.symm' h)) ⟨s, rfl⟩
  have hψ : Set.InjOn ψ (innerSet r (Set.range e)) := by
    intro a ha b _ hab
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    exact Quotient.sound (rel_of_sup_map_of_miss e r t (miss a ha) (Quotient.exact hab : R a b))
  have hset : innerSet R (e '' B) = φ '' innerSet (R.comap e) B ∪ ψ '' innerSet r (Set.range e) := by
    ext c
    induction c using Quotient.inductionOn with | h v => ?_
    constructor
    · intro hv
      by_cases hs : ∃ s, R v (e s)
      · obtain ⟨s, hs⟩ := hs
        refine Or.inl ⟨Quotient.mk _ s, fun s' hs' => ?_, (Quotient.sound (R.symm' hs))⟩
        have h1 : R (e s') v := R.trans' (Quotient.exact hs' : (R.comap e) s' s) (R.symm' hs)
        exact fun hB => hv (e s') (Quotient.sound h1) ⟨s', hB, rfl⟩
      · push Not at hs
        refine Or.inr ⟨Quotient.mk r v, fun w hw => ?_, rfl⟩
        rintro ⟨s, rfl⟩
        exact hs s (hrR (r.symm' (Quotient.exact hw)))
    · rintro (⟨c', hc', hφc⟩ | ⟨c', hc', hψc⟩)
      · induction c' using Quotient.inductionOn with | h s => ?_
        rintro w hw ⟨s', hs'B, rfl⟩
        have h1 : R (e s') (e s) := R.trans' (Quotient.exact hw) (Quotient.exact hφc.symm)
        exact hc' s' (Quotient.sound h1) hs'B
      · induction c' using Quotient.inductionOn with | h u => ?_
        rintro w hw ⟨s', _, rfl⟩
        have h1 : R u (e s') := R.trans' (Quotient.exact hψc) (R.symm' (Quotient.exact hw))
        exact miss u hc' s' (rel_of_sup_map_of_miss e r t (miss u hc') h1)
  have hdisj : Disjoint (φ '' innerSet (R.comap e) B) (ψ '' innerSet r (Set.range e)) := by
    rw [Set.disjoint_left]
    rintro c ⟨c₁, _, rfl⟩ ⟨c₂, hc₂, hc⟩
    induction c₁ using Quotient.inductionOn with | h s => ?_
    induction c₂ using Quotient.inductionOn with | h u => ?_
    have h1 : R u (e s) := Quotient.exact hc
    exact miss u hc₂ s (rel_of_sup_map_of_miss e r t (miss u hc₂) h1)
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hφ, hψ.ncard_image]

theorem innerSet_empty {V : Type*} (r : Setoid V) : innerSet r ∅ = Set.univ := by
  ext c; simp [innerSet]

theorem innerSet_univ {W : Type*} (r : Setoid W) : innerSet r Set.univ = ∅ := by
  ext c; induction c using Quotient.inductionOn with
  | h v => simp only [innerSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
           exact ⟨v, rfl, by simp⟩

/-- **Lemma S**: inner classes under a surjective collapse. -/
theorem ncard_innerSet_comap {S V W : Type*} (π : S → V) (hπ : Surjective π) (R : Setoid V) (f : W → S) :
    (innerSet (R.comap π) (Set.range f)).ncard = (innerSet R (Set.range (π ∘ f))).ncard := by
  let φ : Quotient (R.comap π) → Quotient R := Quotient.map π (fun _ _ h => h)
  have hφ : Injective φ := by
    intro a b hab
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    exact Quotient.sound (Quotient.exact hab : R (π a) (π b))
  have : φ '' innerSet (R.comap π) (Set.range f) = innerSet R (Set.range (π ∘ f)) := by
    ext c
    induction c using Quotient.inductionOn with | h v => ?_
    constructor
    · rintro ⟨c', hc', hφc⟩
      induction c' using Quotient.inductionOn with | h s => ?_
      rintro w hw ⟨u, rfl⟩
      have h1 : R (π (f u)) (π s) := R.trans' (Quotient.exact hw) (Quotient.exact hφc.symm)
      exact hc' (f u) (Quotient.sound h1) ⟨u, rfl⟩
    · intro hv
      obtain ⟨s, rfl⟩ := hπ v
      refine ⟨Quotient.mk _ s, fun s' hs' => ?_, rfl⟩
      rintro ⟨u, rfl⟩
      exact hv (π (f u)) (Quotient.sound (Quotient.exact hs' : (R.comap π) (f u) s)) ⟨u, rfl⟩
  rw [← this, Set.ncard_image_of_injective _ hφ]

/-! ### Surjective pull-backs, joining two points, kernels -/

theorem comap_sup_of_bij {S V : Type*} (e : S ≃ V) (r s : Setoid V) :
    (r ⊔ s).comap e = r.comap e ⊔ s.comap e := by
  apply le_antisymm
  · have h : r ⊔ s ≤ (r.comap e ⊔ s.comap e).comap e.symm := by
      refine sup_le (fun u w h => ?_) (fun u w h => ?_)
      · exact (le_sup_left : r.comap e ≤ _) (show r (e (e.symm u)) (e (e.symm w)) by simpa using h)
      · exact (le_sup_right : s.comap e ≤ _) (show s (e (e.symm u)) (e (e.symm w)) by simpa using h)
    intro u w huw
    have := h huw
    simpa [Setoid.comap_rel] using this
  · exact sup_le (fun u w h => (le_sup_left : r ≤ r ⊔ s) h) (fun u w h => (le_sup_right : s ≤ r ⊔ s) h)

theorem card_comap_surj {S V : Type*} (π : S → V) (hπ : Surjective π) (r : Setoid V) :
    Nat.card (Quotient (r.comap π)) = Nat.card (Quotient r) := by
  rw [Nat.card_congr (Setoid.comapQuotientEquiv π r)]
  have : Set.range (@Quotient.mk'' _ r ∘ π) = Set.univ := by
    rw [Set.range_comp, hπ.range_eq, Set.image_univ, Set.range_eq_univ]
    exact Quotient.mk''_surjective
  rw [this, Nat.card_univ]

/-- The setoid joining two points. -/
def pairS {V : Type*} (a b : V) : Setoid V := Relation.EqvGen.setoid (fun u w => u = a ∧ w = b)

theorem sup_pairS_iff {V : Type*} (r : Setoid V) (a b : V) (u w : V) :
    (r ⊔ pairS a b) u w ↔ r u w ∨ (r u a ∧ r b w) ∨ (r u b ∧ r a w) := by
  let R : Setoid V :=
    { r := fun u w => r u w ∨ (r u a ∧ r b w) ∨ (r u b ∧ r a w)
      iseqv := by
        refine ⟨fun u => Or.inl (r.refl' u), ?_, ?_⟩
        · rintro u w (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl (r.symm' h)
          · exact Or.inr (Or.inr ⟨r.symm' h2, r.symm' h1⟩)
          · exact Or.inr (Or.inl ⟨r.symm' h2, r.symm' h1⟩)
        · rintro u w z (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · exact Or.inl (r.trans' h h')
          · exact Or.inr (Or.inl ⟨r.trans' h h1', h2'⟩)
          · exact Or.inr (Or.inr ⟨r.trans' h h1', h2'⟩)
          · exact Or.inr (Or.inl ⟨h1, r.trans' h2 h'⟩)
          · exact Or.inr (Or.inl ⟨h1, h2'⟩)
          · exact Or.inl (r.trans' h1 h2')
          · exact Or.inr (Or.inr ⟨h1, r.trans' h2 h'⟩)
          · exact Or.inl (r.trans' h1 h2')
          · exact Or.inr (Or.inr ⟨h1, h2'⟩) }
  constructor
  · intro h
    have hle : r ⊔ pairS a b ≤ R :=
      sup_le (fun _ _ h => Or.inl h) (Setoid.eqvGen_le fun u w ⟨hu, hw⟩ => by
        subst hu hw; exact Or.inr (Or.inl ⟨r.refl' _, r.refl' _⟩))
    exact hle h
  · have hab : (r ⊔ pairS a b) a b := (le_sup_right : pairS a b ≤ r ⊔ pairS a b)
      (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
    have hr : ∀ {u w}, r u w → (r ⊔ pairS a b) u w := fun h => (le_sup_left : r ≤ r ⊔ pairS a b) h
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hr h
    · exact (r ⊔ pairS a b).trans' ((r ⊔ pairS a b).trans' (hr h1) hab) (hr h2)
    · exact (r ⊔ pairS a b).trans' ((r ⊔ pairS a b).trans' (hr h1) ((r ⊔ pairS a b).symm' hab)) (hr h2)

theorem ker_congr {V L : Type*} {f g : V → L} (h : ∀ v, f v = g v) : Setoid.ker f = Setoid.ker g := by
  rw [funext h]

/-- Joining two points of a kernel: send the second label to the first. -/
theorem ker_sup_pairS {V L : Type*} [DecidableEq L] (f : V → L) (a b : V) :
    Setoid.ker f ⊔ pairS a b = Setoid.ker (fun v => if f v = f b then f a else f v) := by
  ext u w
  rw [sup_pairS_iff]
  simp only [Setoid.ker_def]
  split_ifs with h1 h2 h2 <;> grind

theorem comap_ker {S V L : Type*} (f : V → L) (g : S → V) :
    (Setoid.ker f).comap g = Setoid.ker (f ∘ g) := rfl

/-! ### One fresh isolated point -/

section addPt
variable {S V : Type*}

def addPt (r : Setoid V) : Setoid (V ⊕ Unit) := Setoid.ker (Sum.map (Quotient.mk r) id)

@[simp] theorem addPt_inl_inl (r : Setoid V) (u w : V) : addPt r (Sum.inl u) (Sum.inl w) ↔ r u w := by
  show Sum.map (Quotient.mk r) id (Sum.inl u) = Sum.map (Quotient.mk r) id (Sum.inl w) ↔ _
  simp [Quotient.eq]
@[simp] theorem addPt_inr_inr (r : Setoid V) (a b : Unit) : addPt r (Sum.inr a) (Sum.inr b) := by
  show Sum.map (Quotient.mk r) id (Sum.inr a) = Sum.map (Quotient.mk r) id (Sum.inr b); simp
@[simp] theorem addPt_inl_inr (r : Setoid V) (u : V) (b : Unit) : ¬ addPt r (Sum.inl u) (Sum.inr b) := by
  show ¬ Sum.map (Quotient.mk r) id (Sum.inl u) = Sum.map (Quotient.mk r) id (Sum.inr b); simp
@[simp] theorem addPt_inr_inl (r : Setoid V) (u : V) (b : Unit) : ¬ addPt r (Sum.inr b) (Sum.inl u) := by
  show ¬ Sum.map (Quotient.mk r) id (Sum.inr b) = Sum.map (Quotient.mk r) id (Sum.inl u); simp

theorem addPt_comap (f : S → V) (r : Setoid V) : addPt (r.comap f) = (addPt r).comap (Sum.map f id) := by
  ext u w; rcases u with u | u <;> rcases w with w | w <;> simp [Setoid.comap_rel]

theorem comap_sup_of_surj (π : S → V) (hπ : Surjective π) (a b : Setoid V) :
    a.comap π ⊔ b.comap π = (a ⊔ b).comap π := by
  apply le_antisymm
  · exact sup_le (fun u w h => (le_sup_left : a ≤ a ⊔ b) h) (fun u w h => (le_sup_right : b ≤ a ⊔ b) h)
  · choose σ hσ using hπ
    set R := a.comap π ⊔ b.comap π
    have back : ∀ u, R u (σ (π u)) := fun u =>
      (le_sup_left : a.comap π ≤ R) (show a (π u) (π (σ (π u))) by rw [hσ])
    have emb : a ⊔ b ≤ R.comap σ := sup_le
      (fun x y h => (le_sup_left : a.comap π ≤ R) (show a (π (σ x)) (π (σ y)) by rw [hσ, hσ]; exact h))
      (fun x y h => (le_sup_right : b.comap π ≤ R) (show b (π (σ x)) (π (σ y)) by rw [hσ, hσ]; exact h))
    intro u w h
    exact R.trans' (R.trans' (back u) (emb h)) (R.symm' (back w))

theorem addPt_ker {V L : Type*} (f : V → L) : addPt (Setoid.ker f) = Setoid.ker (Sum.map f id) := by
  ext u w; rcases u with u | u <;> rcases w with w | w <;>
    simp [Setoid.ker_def]

theorem addPt_mono {a b : Setoid V} (h : a ≤ b) : addPt a ≤ addPt b := by
  intro u w huw
  rcases u with u | u <;> rcases w with w | w
  · exact (addPt_inl_inl b u w).2 (h ((addPt_inl_inl a u w).1 huw))
  · exact absurd huw (addPt_inl_inr a u w)
  · exact absurd huw (addPt_inr_inl a w u)
  · exact addPt_inr_inr b u w

theorem addPt_sup (a b : Setoid V) : addPt a ⊔ addPt b = addPt (a ⊔ b) := by
  apply le_antisymm
  · exact sup_le (addPt_mono le_sup_left) (addPt_mono le_sup_right)
  · set R := addPt a ⊔ addPt b
    have emb : a ⊔ b ≤ R.comap Sum.inl := sup_le
      (fun _ _ h => (le_sup_left : addPt a ≤ R) ((addPt_inl_inl a _ _).2 h))
      (fun _ _ h => (le_sup_right : addPt b ≤ R) ((addPt_inl_inl b _ _).2 h))
    intro u w huw
    rcases u with u | u <;> rcases w with w | w
    · exact emb ((addPt_inl_inl _ u w).1 huw)
    · exact absurd huw (addPt_inl_inr _ u w)
    · exact absurd huw (addPt_inr_inl _ w u)
    · exact (le_sup_left : addPt a ≤ R) (addPt_inr_inr a u w)

private theorem mem_innerSet_mk {W : Type*} (r : Setoid W) (C : Set W) (v0 : W) :
    Quotient.mk r v0 ∈ innerSet r C ↔ ∀ v, r v v0 → v ∉ C := by
  simp only [innerSet, Set.mem_setOf_eq, Quotient.eq]

theorem card_quotient_addPt [Finite V] (r : Setoid V) :
    Nat.card (Quotient (addPt r)) = Nat.card (Quotient r) + 1 := by
  have hs : Surjective (Sum.map (Quotient.mk r) (id : Unit → Unit)) :=
    Sum.map_surjective.2 ⟨Quotient.mk_surjective, surjective_id⟩
  change Nat.card (Quotient (Setoid.ker (Sum.map (Quotient.mk r) (id : Unit → Unit)))) = _
  rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ hs), Nat.card_sum, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit]
theorem ncard_innerSet_addPt [Finite V] (f : S → V) (r : Setoid V) :
    (innerSet (addPt r) (Set.range (Sum.map f id))).ncard = (innerSet r (Set.range f)).ncard := by
  let g : Quotient r → Quotient (addPt r) :=
    Quotient.map Sum.inl (fun u w h => (addPt_inl_inl r u w).2 h)
  have hg : Injective g := by
    intro c d hcd
    induction c using Quotient.inductionOn with
    | h u => induction d using Quotient.inductionOn with
      | h w => exact Quotient.sound ((addPt_inl_inl r u w).1 (Quotient.exact hcd))
  have key : innerSet (addPt r) (Set.range (Sum.map f id)) = g '' innerSet r (Set.range f) := by
    ext c
    induction c using Quotient.inductionOn with
    | h v =>
      rcases v with v | v
      · rw [show (Quotient.mk (addPt r) (Sum.inl v)) = g (Quotient.mk r v) from rfl, hg.mem_set_image,
          mem_innerSet_mk, show g (Quotient.mk r v) = Quotient.mk (addPt r) (Sum.inl v) from rfl,
          mem_innerSet_mk]
        constructor
        · intro H w hw hwf
          obtain ⟨s, rfl⟩ := hwf
          exact H (Sum.inl (f s)) ((addPt_inl_inl r _ _).2 hw) ⟨Sum.inl s, rfl⟩
        · intro H w hw hwf
          rcases w with w | w
          · obtain ⟨s | s, hs⟩ := hwf
            · exact H w ((addPt_inl_inl r _ _).1 hw) ⟨s, Sum.inl_injective hs⟩
            · exact Sum.inr_ne_inl hs
          · exact addPt_inr_inl r v w hw
      · constructor
        · intro H
          exact absurd ⟨Sum.inr v, rfl⟩ (H (Sum.inr v) rfl)
        · rintro ⟨d, -, hd⟩
          induction d using Quotient.inductionOn with
          | h u => exact absurd (Quotient.exact hd) (addPt_inl_inr r u v)
  rw [key, Set.ncard_image_of_injective _ hg]

end addPt

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.Match.comap_sup_map
#print axioms JonesRec.TLC.Match.ncard_innerSet_sup
#print axioms JonesRec.TLC.Match.ncard_innerSet_comap
#print axioms JonesRec.TLC.Match.sup_pairS_iff
#print axioms JonesRec.TLC.Match.card_quotient_addPt
#print axioms JonesRec.TLC.Match.ncard_innerSet_addPt
#print axioms JonesRec.TLC.Match.addPt_sup
