import JonesRec.TL.Match.Setoid

/-!
# The matchings model, II: partition diagrams, stacking, loops, closure, mirror

A diagram from `α` (bottom) to `β` (top) is `p : Part α β := Setoid (α ⊕ β)`: two boundary points are related
when they lie on the same component. No planarity, no pairing condition: those are properties of a family of
diagrams (`DiagCat.lean`, `NC.lean`), not of the operations.

* **Stacking** `comp x y` (`x` on top of `y`): join the partitions on the three layers `α ⊕ β ⊕ γ`
  (`glue x y := y.map e01 ⊔ x.map e12`) and restrict to the outer layers (`comap e02`). The **loops** are the
  classes of the join that miss the outer layers, `nloops x y := (innerSet (glue x y) (range e02)).ncard`:
  no path following and no termination argument.
* **Associativity**: both bracketings are restrictions of one four-layer join `total x y z` (`comp_assoc'`), and
  both loop totals count its inner classes (`nloops_assoc`).
* **Closure** of `p : Part α α`: join top `j` to bottom `j` (`closer α`) and count all classes, `ncl p`.
  The loops plus the closure components of `x ∘ y` are the classes of the annulus (`nloops_add_ncl`), which is
  symmetric in `x, y`: `cyclic`.
* **Mirror** `dual p := p.comap Sum.swap` reverses stacking (`dual_comp`) and keeps loops (`nloops_dual`).
-/

namespace JonesRec
namespace TLC
namespace Match

open Function

/-- A partition diagram from `α` (bottom) to `β` (top). -/
abbrev Part (α β : Type*) := Setoid (α ⊕ β)

/-! ### Stacking and its associativity -/

section stacking
variable {α β γ δ : Type*}

/-- The three-layer embeddings. -/
def e01 : α ⊕ β → α ⊕ β ⊕ γ := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
def e12 : β ⊕ γ → α ⊕ β ⊕ γ := Sum.inr
def e02 : α ⊕ γ → α ⊕ β ⊕ γ := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

theorem e01_inj : Injective (e01 : α ⊕ β → α ⊕ β ⊕ γ) := by
  rintro (a | a) (b | b) h <;> simp_all [e01]
theorem e12_inj : Injective (e12 : β ⊕ γ → α ⊕ β ⊕ γ) := Sum.inr_injective
theorem e02_inj : Injective (e02 : α ⊕ γ → α ⊕ β ⊕ γ) := by
  rintro (a | a) (b | b) h <;> simp_all [e02]

/-- The joined partition of the three layers. -/
def glue (x : Part β γ) (y : Part α β) : Setoid (α ⊕ β ⊕ γ) :=
  y.map e01 ⊔ x.map e12

/-- Composition `x ∘ y`. -/
@[implicit_reducible] def comp (x : Part β γ) (y : Part α β) : Part α γ :=
  (glue x y).comap e02

/-- The four-layer embeddings and the total partition. -/
def i01 : α ⊕ β → α ⊕ β ⊕ γ ⊕ δ := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
def i12 : β ⊕ γ → α ⊕ β ⊕ γ ⊕ δ := Sum.inr ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
def i23 : γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ := Sum.inr ∘ Sum.inr
def i03 : α ⊕ δ → α ⊕ β ⊕ γ ⊕ δ := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr)

def total (x : Part γ δ) (y : Part β γ) (z : Part α β) : Setoid (α ⊕ β ⊕ γ ⊕ δ) :=
  z.map i01 ⊔ y.map i12 ⊔ x.map i23

/-- `x ∘ (y ∘ z)`: its glued partition is the total one seen on `α ⊕ γ ⊕ δ`. -/
def fL : α ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
def eL : α ⊕ β ⊕ γ → α ⊕ β ⊕ γ ⊕ δ := Sum.elim Sum.inl (Sum.inr ∘ e01)

theorem glue_left (x : Part γ δ) (y : Part β γ) (z : Part α β) :
    glue x (comp y z) = (total x y z).comap fL := by
  have h1 : (glue y z).map (eL : α ⊕ β ⊕ γ → α ⊕ β ⊕ γ ⊕ δ) = z.map i01 ⊔ y.map i12 := by
    rw [glue, map_sup, map_map, map_map]
    congr 2 <;> funext v <;> rcases v with a | a <;> rfl
  have h2 : x.map (i23 : γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) = (x.map (e12 : γ ⊕ δ → α ⊕ γ ⊕ δ)).map fL := by
    rw [map_map]; rfl
  rw [total, ← h1, h2, comap_sup_map, glue, comp]
  congr 1
  refine (comap_map_square e02 e01 eL fL ?_ ?_ e01_inj ?_ ?_ _).symm
  · rintro (a | b | c) (a' | b' | c') h <;> simp_all [eL, e01]
  · rintro (a | c | d) (a' | c' | d') h <;> simp_all [fL]
  · rintro (a | c) <;> rfl
  · rintro (a | b | c) (a' | c' | d') h <;> simp_all [eL, fL, e01, e02]

/-- `(x ∘ y) ∘ z`: its glued partition is the total one seen on `α ⊕ β ⊕ δ`. -/
def fR : α ⊕ β ⊕ δ → α ⊕ β ⊕ γ ⊕ δ := Sum.elim Sum.inl (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr))

theorem glue_right (x : Part γ δ) (y : Part β γ) (z : Part α β) :
    glue (comp x y) z = (total x y z).comap fR := by
  have h1 : (glue x y).map (Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) = y.map (i12 : β ⊕ γ → α ⊕ β ⊕ γ ⊕ δ) ⊔ x.map i23 := by
    rw [glue, map_sup, map_map, map_map]
    congr 2 <;> funext v <;> rcases v with a | a <;> rfl
  have h2 : z.map (i01 : α ⊕ β → α ⊕ β ⊕ γ ⊕ δ) = (z.map (e01 : α ⊕ β → α ⊕ β ⊕ δ)).map fR := by
    rw [map_map]; congr 1; funext v; rcases v with a | a <;> rfl
  rw [total, sup_assoc, ← h1, h2, sup_comm, comap_sup_map, glue, comp, sup_comm]
  congr 1
  refine (comap_map_square e02 e12 Sum.inr fR Sum.inr_injective ?_ e12_inj ?_ ?_ _).symm
  · rintro (a | b | d) (a' | b' | d') h <;> simp_all [fR]
  · rintro (b | d) <;> rfl
  · rintro (b | c | d) (a' | b' | d') h <;> simp_all [fR]
    all_goals first | exact ⟨_, rfl, rfl⟩ | exact Or.inl ⟨_, rfl, rfl⟩ | exact Or.inr ⟨_, rfl, rfl⟩

theorem comp_assoc' (x : Part γ δ) (y : Part β γ) (z : Part α β) :
    comp (comp x y) z = comp x (comp y z) := by
  rw [comp, glue_right, comp, glue_left]
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> exact Iff.rfl

/-- The loop count, as the number of inner classes. -/
noncomputable def nloops (x : Part β γ) (y : Part α β) : ℕ :=
  (innerSet (glue x y) (Set.range (e02 : α ⊕ γ → α ⊕ β ⊕ γ))).ncard

theorem total_eq_left (x : Part γ δ) (y : Part β γ) (z : Part α β) :
    total x y z = (glue y z).map eL ⊔ (x.map e12).map fL := by
  have h1 : (glue y z).map (eL : α ⊕ β ⊕ γ → α ⊕ β ⊕ γ ⊕ δ) = z.map i01 ⊔ y.map i12 := by
    rw [glue, map_sup, map_map, map_map]
    congr 2 <;> funext v <;> rcases v with a | a <;> rfl
  have h2 : x.map (i23 : γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) = (x.map (e12 : γ ⊕ δ → α ⊕ γ ⊕ δ)).map fL := by
    rw [map_map]; rfl
  rw [total, ← h1, h2]

theorem total_eq_right (x : Part γ δ) (y : Part β γ) (z : Part α β) :
    total x y z = (glue x y).map Sum.inr ⊔ (z.map e01).map fR := by
  have h1 : (glue x y).map (Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) =
      y.map (i12 : β ⊕ γ → α ⊕ β ⊕ γ ⊕ δ) ⊔ x.map i23 := by
    rw [glue, map_sup, map_map, map_map]
    congr 2
  have h2 : z.map (i01 : α ⊕ β → α ⊕ β ⊕ γ ⊕ δ) = (z.map (e01 : α ⊕ β → α ⊕ β ⊕ δ)).map fR := by
    rw [map_map]; congr 1; funext v; rcases v with a | a <;> rfl
  rw [total, sup_assoc, ← h1, h2, sup_comm]

theorem fL_inj : Injective (fL : α ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) := by
  rintro (a | c | d) (a' | c' | d') h <;> simp_all [fL]
theorem fR_inj : Injective (fR : α ⊕ β ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) := by
  rintro (a | b | d) (a' | b' | d') h <;> simp_all [fR]
theorem eL_inj : Injective (eL : α ⊕ β ⊕ γ → α ⊕ β ⊕ γ ⊕ δ) := by
  rintro (a | b | c) (a' | b' | c') h <;> simp_all [eL, e01]

theorem loops_total_left [Finite α] [Finite β] [Finite γ] [Finite δ]
    (x : Part γ δ) (y : Part β γ) (z : Part α β) :
    nloops x (comp y z) + nloops y z = (innerSet (total x y z) (Set.range i03)).ncard := by
  have hB : Set.range (i03 : α ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) = fL '' Set.range e02 := by
    rw [← Set.range_comp]; congr 1; funext v; rcases v with a | a <;> rfl
  rw [hB, total_eq_left, ncard_innerSet_sup _ fL_inj, ← comap_sup_map, ← total_eq_left, ← glue_left]
  congr 1
  refine (ncard_innerSet_map _ eL_inj _ _ _ ?_ ?_).symm
  · rintro (a | b | c | d) h
    · exact ⟨Sum.inl a, rfl⟩
    · exact absurd ⟨Sum.inr (Sum.inl b), rfl⟩ h
    · exact absurd ⟨Sum.inr (Sum.inr c), rfl⟩ h
    · exact ⟨Sum.inr (Sum.inr d), rfl⟩
  · rintro (a | b | c)
    · exact ⟨fun _ => ⟨Sum.inl a, rfl⟩, fun _ => ⟨Sum.inl a, rfl⟩⟩
    · constructor
      · rintro ⟨(a' | c' | d'), h⟩ <;> simp_all [fL, eL, e01]
      · rintro ⟨(a' | c'), h⟩ <;> simp_all [e02]
    · exact ⟨fun _ => ⟨Sum.inr c, rfl⟩, fun _ => ⟨Sum.inr (Sum.inl c), rfl⟩⟩

theorem loops_total_right [Finite α] [Finite β] [Finite γ] [Finite δ]
    (x : Part γ δ) (y : Part β γ) (z : Part α β) :
    nloops (comp x y) z + nloops x y = (innerSet (total x y z) (Set.range i03)).ncard := by
  have hB : Set.range (i03 : α ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) = fR '' Set.range e02 := by
    rw [← Set.range_comp]; congr 1; funext v; rcases v with a | a <;> rfl
  rw [hB, total_eq_right, ncard_innerSet_sup _ fR_inj, ← comap_sup_map, ← total_eq_right, ← glue_right]
  congr 1
  refine (ncard_innerSet_map _ Sum.inr_injective _ _ _ ?_ ?_).symm
  · rintro (a | b | c | d) h
    · exact ⟨Sum.inl a, rfl⟩
    all_goals exact absurd ⟨_, rfl⟩ h
  · rintro (b | c | d)
    · exact ⟨fun _ => ⟨Sum.inl b, rfl⟩, fun _ => ⟨Sum.inr (Sum.inl b), rfl⟩⟩
    · constructor
      · rintro ⟨(a' | b' | d'), h⟩ <;> simp_all [fR]
      · rintro ⟨(b' | d'), h⟩ <;> simp_all [e02]
    · exact ⟨fun _ => ⟨Sum.inr d, rfl⟩, fun _ => ⟨Sum.inr (Sum.inr d), rfl⟩⟩

/-- **Associativity of the loop count.** -/
theorem nloops_assoc [Finite α] [Finite β] [Finite γ] [Finite δ]
    (x : Part γ δ) (y : Part β γ) (z : Part α β) :
    nloops (comp x y) z + nloops x y = nloops x (comp y z) + nloops y z := by
  rw [loops_total_left, loops_total_right]

theorem step_y {x : Part β γ} {y : Part α β} {u w : α ⊕ β} (h : y u w) : glue x y (e01 u) (e01 w) :=
  (le_sup_left : y.map e01 ≤ glue x y) (Setoid.le_comap_map h)

theorem step_x {x : Part β γ} {y : Part α β} {u w : β ⊕ γ} (h : x u w) : glue x y (e12 u) (e12 w) :=
  (le_sup_right : x.map e12 ≤ glue x y) (Setoid.le_comap_map h)

/-- **Certificate lemma**: the glued partition of two labelled partitions is the kernel of a labelling `h`
of the three layers, given that `h` is constant on the blocks and every point reaches the chosen
representative of its label. -/
theorem glue_eq_ker {L L₁ L₂ : Type*} (f : β ⊕ γ → L₂) (g : α ⊕ β → L₁) (h : α ⊕ β ⊕ γ → L)
    (φ₁ : L₁ → L) (φ₂ : L₂ → L) (h₁ : h ∘ e01 = φ₁ ∘ g) (h₂ : h ∘ e12 = φ₂ ∘ f)
    (rep : L → α ⊕ β ⊕ γ) (hr : ∀ w, glue (Setoid.ker f) (Setoid.ker g) w (rep (h w))) :
    glue (Setoid.ker f) (Setoid.ker g) = Setoid.ker h := by
  apply le_antisymm
  · refine sup_le ((map_le_iff _ _ _).2 fun u w huw => ?_) ((map_le_iff _ _ _).2 fun u w huw => ?_)
    · show h (e01 u) = h (e01 w)
      have := congrFun h₁ u; have := congrFun h₁ w
      simp_all only [comp_apply, Setoid.ker_def]
    · show h (e12 u) = h (e12 w)
      have := congrFun h₂ u; have := congrFun h₂ w
      simp_all only [comp_apply, Setoid.ker_def]
  · intro u w huw
    have e : h u = h w := huw
    exact (glue _ _).trans' (hr u) (e ▸ (glue _ _).symm' (hr w))

theorem comp_eq_ker {L : Type*} (x : Part β γ) (y : Part α β) (h : α ⊕ β ⊕ γ → L)
    (hg : glue x y = Setoid.ker h) : comp x y = Setoid.ker (h ∘ e02) := by
  rw [comp, hg]; rfl

/-- The number of loops of a glued partition that is a kernel: labels not seen on the outer layers. -/
theorem nloops_eq_of_ker {L : Type*} (x : Part β γ) (y : Part α β) (h : α ⊕ β ⊕ γ → L)
    (hg : glue x y = Setoid.ker h) :
    nloops x y = (Set.range h \ Set.range (h ∘ e02)).ncard := by
  rw [nloops, hg]
  let ψ : Quotient (Setoid.ker h) → L := Setoid.kerLift h
  have hψ : Injective ψ := Setoid.kerLift_injective h
  have : ψ '' innerSet (Setoid.ker h) (Set.range e02) = Set.range h \ Set.range (h ∘ e02) := by
    ext l
    constructor
    · rintro ⟨c, hc, rfl⟩
      induction c using Quotient.inductionOn with | h v => ?_
      refine ⟨⟨v, rfl⟩, ?_⟩
      rintro ⟨u, hu⟩
      exact hc (e02 u) (Quotient.sound hu) ⟨u, rfl⟩
    · rintro ⟨⟨v, rfl⟩, hv⟩
      refine ⟨Quotient.mk _ v, ?_, rfl⟩
      rintro w hw ⟨u, rfl⟩
      exact hv ⟨u, (Quotient.exact hw : h (e02 u) = h v)⟩
  rw [← this, Set.ncard_image_of_injective _ hψ]

end stacking

/-! ### The closure and its cyclicity -/

section closure
variable {α β : Type*}

/-- Top point `j` joined to bottom point `j`. -/
def closer (α : Type*) : Setoid (α ⊕ α) := Setoid.ker (Sum.elim id id)

/-- The number of components of the closure of an endomorphism diagram. -/
noncomputable def ncl (p : Part α α) : ℕ := Nat.card (Quotient (p ⊔ closer α))

/-- The annulus: `y` and `x` drawn on the two layers `α ⊕ β` of the closure of `x ∘ y`. -/
def annulus (x : Part β α) (y : Part α β) : Setoid (α ⊕ β) := y ⊔ x.comap Sum.swap

/-- The collapse of the three layers of `x ∘ y` onto the annulus. -/
def collapse : α ⊕ β ⊕ α → α ⊕ β := Sum.elim Sum.inl (Sum.elim Sum.inr Sum.inl)

theorem glue_closer (x : Part β α) (y : Part α β) :
    glue x y ⊔ (closer α).map e02 = (annulus x y).comap collapse := by
  apply le_antisymm
  · refine sup_le (sup_le ?_ ?_) ?_
    · rw [map_le_iff, ← Setoid.comap_comp]
      intro u w h
      exact (le_sup_left : y ≤ annulus x y)
        (show y _ _ by rcases u with a | b <;> rcases w with a' | b' <;> exact h)
    · rw [map_le_iff, ← Setoid.comap_comp]
      intro u w h
      exact (le_sup_right : x.comap Sum.swap ≤ annulus x y)
        (show x _ _ by rcases u with a | b <;> rcases w with a' | b' <;> exact h)
    · rw [map_le_iff, ← Setoid.comap_comp]
      intro u w h
      have h' : Sum.elim id id u = Sum.elim id id w := h
      show annulus x y (collapse (e02 u)) (collapse (e02 w))
      rcases u with a | a <;> rcases w with a' | a' <;> simp at h' <;> subst h' <;> exact (annulus x y).refl' _
  · -- every point is joined to its image in the first two layers, and the annulus embeds there
    set G := glue x y ⊔ (closer α).map e02
    have back : ∀ v, G v (e01 (collapse v)) := by
      rintro (a | b | a)
      · exact G.refl' _
      · exact G.refl' _
      · exact (le_sup_right : (closer α).map e02 ≤ G)
          (Setoid.le_comap_map (f := e02) (show closer α (Sum.inr a) (Sum.inl a) from rfl))
    have emb : annulus x y ≤ G.comap e01 := by
      refine sup_le (fun u w h => ?_) (fun u w h => ?_)
      · exact (le_sup_left : glue x y ≤ G) (step_y h)
      · have hx : G (e12 (Sum.swap u)) (e12 (Sum.swap w)) := (le_sup_left : glue x y ≤ G) (step_x h)
        have hu : G (e01 u) (e12 (Sum.swap u)) := by
          rcases u with a | b
          · exact G.symm' (back (Sum.inr (Sum.inr a)))
          · exact G.refl' _
        have hw : G (e01 w) (e12 (Sum.swap w)) := by
          rcases w with a | b
          · exact G.symm' (back (Sum.inr (Sum.inr a)))
          · exact G.refl' _
        exact G.trans' (G.trans' hu hx) (G.symm' hw)
    intro u w h
    exact G.trans' (G.trans' (back u) (emb h)) (G.symm' (back w))

theorem collapse_surj : Surjective (collapse : α ⊕ β ⊕ α → α ⊕ β) := by
  rintro (a | b)
  · exact ⟨Sum.inl a, rfl⟩
  · exact ⟨Sum.inr (Sum.inl b), rfl⟩

/-- **The closure count of a composite**: loops plus closed components = components of the annulus. -/
theorem nloops_add_ncl [Finite α] [Finite β] (x : Part β α) (y : Part α β) :
    nloops x y + ncl (comp x y) = Nat.card (Quotient (annulus x y)) := by
  have hQ := ncard_innerSet_sup (e02 : α ⊕ α → α ⊕ β ⊕ α) e02_inj (glue x y) (closer α) ∅
  rw [Set.image_empty, innerSet_empty, innerSet_empty, Set.ncard_univ, Set.ncard_univ, glue_closer,
    card_comap_surj _ collapse_surj] at hQ
  rw [hQ, nloops, ncl, comp, add_comm]

/-- **Cyclicity** at the level of counts. -/
theorem cyclic [Finite α] [Finite β] (x : Part β α) (y : Part α β) :
    nloops x y + ncl (comp x y) = nloops y x + ncl (comp y x) := by
  rw [nloops_add_ncl, nloops_add_ncl]
  have : annulus x y = (annulus y x).comap (Equiv.sumComm α β) := by
    rw [annulus, annulus, comap_sup_of_bij, sup_comm]
    congr 1 <;> ext u w <;> rcases u with _ | _ <;> rcases w with _ | _ <;> exact Iff.rfl
  rw [this, card_comap_surj _ (Equiv.sumComm α β).surjective]

end closure

/-! ### The mirror image -/

section dual
variable {α β γ : Type*}
/-- The mirror image (swap bottom and top). -/
def dual (p : Part α β) : Part β α := p.comap Sum.swap
theorem dual_dual (p : Part α β) : dual (dual p) = p := by
  ext u w
  rcases u with u | u <;> rcases w with w | w <;> exact Iff.rfl

/-- Reverse the three layers. -/
private def rev3 : α ⊕ β ⊕ γ → γ ⊕ β ⊕ α
  | Sum.inl a => Sum.inr (Sum.inr a)
  | Sum.inr (Sum.inl b) => Sum.inr (Sum.inl b)
  | Sum.inr (Sum.inr c) => Sum.inl c

private theorem rev3_rev3 (v : α ⊕ β ⊕ γ) : rev3 (rev3 v) = v := by
  rcases v with a | b | c <;> rfl

private theorem rev3_surj : Surjective (rev3 : α ⊕ β ⊕ γ → γ ⊕ β ⊕ α) :=
  fun v => ⟨rev3 v, rev3_rev3 v⟩

private theorem rev3_e01 (u : α ⊕ β) : rev3 (e01 u : α ⊕ β ⊕ γ) = e12 (Sum.swap u) := by
  rcases u with a | b <;> rfl
private theorem rev3_e12 (u : β ⊕ γ) : rev3 (e12 u : α ⊕ β ⊕ γ) = e01 (Sum.swap u) := by
  rcases u with b | c <;> rfl
private theorem rev3_e02 (u : α ⊕ γ) : rev3 (e02 u : α ⊕ β ⊕ γ) = e02 (Sum.swap u) := by
  rcases u with a | c <;> rfl

private theorem glue_dual_le (x : Part β γ) (y : Part α β) :
    glue x y ≤ (glue (dual y) (dual x)).comap rev3 := by
  refine sup_le ((map_le_iff _ _ _).2 fun u w h => ?_) ((map_le_iff _ _ _).2 fun u w h => ?_)
  · show glue (dual y) (dual x) (rev3 (e01 u)) (rev3 (e01 w))
    rw [rev3_e01, rev3_e01]
    exact step_x (x := dual y) (y := dual x) (u := Sum.swap u) (w := Sum.swap w)
      (show y (Sum.swap (Sum.swap u)) (Sum.swap (Sum.swap w)) by simpa using h)
  · show glue (dual y) (dual x) (rev3 (e12 u)) (rev3 (e12 w))
    rw [rev3_e12, rev3_e12]
    exact step_y (x := dual y) (y := dual x) (u := Sum.swap u) (w := Sum.swap w)
      (show x (Sum.swap (Sum.swap u)) (Sum.swap (Sum.swap w)) by simpa using h)

private theorem glue_dual (x : Part β γ) (y : Part α β) :
    glue (dual y) (dual x) = (glue x y).comap rev3 := by
  apply le_antisymm
  · have := glue_dual_le (dual y) (dual x)
    rwa [dual_dual, dual_dual] at this
  · intro u w h
    have : glue (dual y) (dual x) (rev3 (rev3 u)) (rev3 (rev3 w)) := glue_dual_le x y h
    rwa [rev3_rev3, rev3_rev3] at this

theorem dual_comp (x : Part β γ) (y : Part α β) : dual (comp x y) = comp (dual y) (dual x) := by
  ext u w
  show glue x y (e02 (Sum.swap u)) (e02 (Sum.swap w)) ↔ glue (dual y) (dual x) (e02 u) (e02 w)
  rw [glue_dual]
  show _ ↔ glue x y (rev3 (e02 u)) (rev3 (e02 w))
  rw [rev3_e02, rev3_e02]

private theorem range_rev3_e02 :
    Set.range ((rev3 : γ ⊕ β ⊕ α → α ⊕ β ⊕ γ) ∘ e02) = Set.range (e02 : α ⊕ γ → α ⊕ β ⊕ γ) := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨Sum.swap u, (rev3_e02 u).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨Sum.swap u, ?_⟩
    show rev3 (e02 (Sum.swap u)) = _
    rw [rev3_e02, Sum.swap_swap]

theorem nloops_dual (x : Part β γ) (y : Part α β) : nloops (dual y) (dual x) = nloops x y := by
  unfold nloops
  rw [glue_dual, ncard_innerSet_comap rev3 rev3_surj, range_rev3_e02]

end dual

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.Match.comp_assoc'
#print axioms JonesRec.TLC.Match.nloops_assoc
#print axioms JonesRec.TLC.Match.cyclic
#print axioms JonesRec.TLC.Match.dual_comp
#print axioms JonesRec.TLC.Match.nloops_dual
