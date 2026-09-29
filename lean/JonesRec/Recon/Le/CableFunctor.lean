import JonesRec.Recon.LeCable

/-!
# The cable functor on partition diagrams

`LeCable.lean` proves the cabling lemma `LA w n = n · (sA w − 1)` for 3-braids by following a five-state automaton
on the Temperley–Lieb monoid on three strands.  For braids on any number of strands, and for plats, the level-`n`
reference diagrams are instead recognised as `n`-cables of level-`1` diagrams.  This file builds the `n`-cable as a
functor on all partition diagrams and identifies the cables of the generators with the nests and the grid that
`LeCable.lean` and `LeBand.lean` stack.

* **Copies.**  `prodP F x` is `|F|` parallel copies of `x`: a point `(v, t)` is joined to `(w, s)` iff `x` joins
  `v, w` and `t = s`.  Copying commutes with stacking (`comp_prodP`, through `glue_prodP`), multiplies the closed
  loops and the closure circles by `|F|` (`nloops_prodP`, `ncl_prodP`) and commutes with joins (`prodP_sup`).  None
  of this needs planarity or a pairing: it holds for every partition.
* **Relabelling.**  `relab ea eb x` reads a diagram through bijections of its two ends; stacking and loop counts are
  unchanged (`comp_relab`, `nloops_relab`).
* **The cable.**  On `Fin (n * a)` the position `n * q + r` is strand `twv n q r` of block `q`, where `twv n q r` is
  `r` for even `q` and `n − 1 − r` for odd `q` (`cabE`, `cabE_val`).  The `n`-cable `cab n x` is the relabelled
  product `relab (cabE a n) (cabE b n) (prodP (Fin n) x)`, and the functor laws hold for every partition:
  **`cab_comp`**, **`nloops_cab`**, **`ncl_cab`**, and the mirror `dual_cab`.  The twist is what makes the product
  planar: a non-crossing arc joins boundary points of opposite parity in cyclic order, and the planar `n`-cable of a
  chord joins its strand `r` to strand `n − 1 − r`; in the twisted index every arc of the cable joins equal indices.
  The twist depends only on the position, not on the side, so it is the same on a middle level seen from above and
  from below.  The layout `Fin (n * a)` makes `n * (a + 1)` definitionally `n * a + n`, so the cable of a diagram
  with one more strand and the diagram with `n` more strands live on the same type.
* **Generators.**  The cable of the identity is the identity (`cab_idP`); the cable of a cup (cap) at `i` is the
  nest of `n` cups (caps) at `n i` (`cab_cupP`, `cab_capP`, via the kernel `cupNest_ker` of `LeCable.lean`); the
  cable of `e` is the cup nest over the cap nest (`cab_eP`).  Hence **`XabRef_cab`**: the reference of the cabled
  crossing `XabR` on the cables `i, i + 1` of `N` strands (position `n (i − 1)`) is the `n`-cable of the reference
  `xRef` of the crossing, and it closes no loop.
* **Adding strands.**  `wrN k` adds `k` straight strands on the right (`wrN_ker` gives its kernel), and **`cab_wrP`**:
  `cab n (wrP A) = wrN n (cab n A)` when the two ends of `A` have the same parity, as every non-crossing diagram
  does.  The hypothesis cannot be dropped: the added block is the `a`-th at the bottom and the `b`-th on top, and
  for `a`, `b` of different parity its strands are twisted on one side only.

The proofs relate partitions through kernels of explicit labellings (`cab_ker`, `ker_eq_of_factor`); block and strand
arithmetic goes through `pos_split`, `nlt`, `ndiv`, `nmod`.  `glue`, `comp`, `nloops`, `ncl`, `closer`, `dual`,
`wrP`, `addPt`, `pairS` are the partition calculus of `TL/Match`; `cupNest`, `capNest`, `gridL`, `Xab_grid`,
`gridL_eq`, `cupNest_ker`, `capNest_dual` are from `LeCable.lean`; `eP`, `xRef`, `XabRef`, `XabL` from `LeBand.lean`.
-/

namespace JonesRec.Recon.Le
open JonesRec.TLC JonesRec.TLC.Match Cable
open Function hiding comp

/-! ### Copies of a diagram -/
section Fibre
variable {F α β γ : Type*}

/-- Forget the index / the index / the fibre embedding (two layers). -/
def pf2 : (α × F) ⊕ (β × F) → α ⊕ β := Sum.map Prod.fst Prod.fst
def pi2 : (α × F) ⊕ (β × F) → F := Sum.elim Prod.snd Prod.snd
def ι2 (t : F) : α ⊕ β → (α × F) ⊕ (β × F) := Sum.map (·, t) (·, t)

/-- The same on three layers. -/
def pf3 : (α × F) ⊕ (β × F) ⊕ (γ × F) → α ⊕ β ⊕ γ := Sum.map Prod.fst (Sum.map Prod.fst Prod.fst)
def pi3 : (α × F) ⊕ (β × F) ⊕ (γ × F) → F := Sum.elim Prod.snd (Sum.elim Prod.snd Prod.snd)
def ι3 (t : F) : α ⊕ β ⊕ γ → (α × F) ⊕ (β × F) ⊕ (γ × F) := Sum.map (·, t) (Sum.map (·, t) (·, t))

variable (F) in
/-- `|F|` parallel copies of a diagram. -/
@[implicit_reducible] def prodP (x : Part α β) : Part (α × F) (β × F) := x.comap pf2 ⊓ Setoid.ker pi2

theorem prodP_iff (x : Part α β) (u w : (α × F) ⊕ (β × F)) :
    prodP F x u w ↔ x (pf2 u) (pf2 w) ∧ pi2 u = pi2 w := Iff.rfl

theorem pf3_e01 (u : (α × F) ⊕ (β × F)) : pf3 (e01 u : _ ⊕ _ ⊕ (γ × F)) = e01 (pf2 u) := by
  rcases u with _ | _ <;> rfl
theorem pf3_e12 (u : (β × F) ⊕ (γ × F)) : pf3 (e12 u : (α × F) ⊕ _ ⊕ _) = e12 (pf2 u) := by
  rcases u with _ | _ <;> rfl
theorem pf3_e02 (u : (α × F) ⊕ (γ × F)) : pf3 (e02 u : _ ⊕ (β × F) ⊕ _) = e02 (pf2 u) := by
  rcases u with _ | _ <;> rfl
theorem pi3_e01 (u : (α × F) ⊕ (β × F)) : pi3 (e01 u : _ ⊕ _ ⊕ (γ × F)) = pi2 u := by
  rcases u with _ | _ <;> rfl
theorem pi3_e12 (u : (β × F) ⊕ (γ × F)) : pi3 (e12 u : (α × F) ⊕ _ ⊕ _) = pi2 u := by
  rcases u with _ | _ <;> rfl
theorem pi3_e02 (u : (α × F) ⊕ (γ × F)) : pi3 (e02 u : _ ⊕ (β × F) ⊕ _) = pi2 u := by
  rcases u with _ | _ <;> rfl
theorem ι3_e01 (t : F) (a : α ⊕ β) : ι3 t (e01 a : _ ⊕ _ ⊕ γ) = e01 (ι2 t a) := by
  rcases a with _ | _ <;> rfl
theorem ι3_e12 (t : F) (a : β ⊕ γ) : ι3 t (e12 a : α ⊕ _ ⊕ _) = e12 (ι2 t a) := by
  rcases a with _ | _ <;> rfl
theorem pf2_ι2 (t : F) (a : α ⊕ β) : pf2 (ι2 t a) = a := by rcases a with _ | _ <;> rfl
theorem pi2_ι2 (t : F) (a : α ⊕ β) : pi2 (ι2 t a) = t := by rcases a with _ | _ <;> rfl
theorem ι2_pf2 (u : (α × F) ⊕ (β × F)) : ι2 (pi2 u) (pf2 u) = u := by rcases u with _ | _ <;> rfl
theorem ι3_pf3 (v : (α × F) ⊕ (β × F) ⊕ (γ × F)) : ι3 (pi3 v) (pf3 v) = v := by
  rcases v with _ | _ | _ <;> rfl

/-- **Gluing copies is copying the glue.** -/
theorem glue_prodP (x : Part β γ) (y : Part α β) :
    glue (prodP F x) (prodP F y) = (glue x y).comap pf3 ⊓ Setoid.ker pi3 := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [map_le_iff]
      rintro u w ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · show glue x y (pf3 (e01 u)) (pf3 (e01 w))
        rw [pf3_e01, pf3_e01]; exact step_y h1
      · show pi3 (e01 u) = pi3 (e01 w)
        rw [pi3_e01, pi3_e01]; exact h2
    · rw [map_le_iff]
      rintro u w ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · show glue x y (pf3 (e12 u)) (pf3 (e12 w))
        rw [pf3_e12, pf3_e12]; exact step_x h1
      · show pi3 (e12 u) = pi3 (e12 w)
        rw [pi3_e12, pi3_e12]; exact h2
  · rintro u w ⟨h1, h2⟩
    have key : ∀ t : F, glue x y ≤ (glue (prodP F x) (prodP F y)).comap (ι3 t) := by
      intro t
      refine sup_le ?_ ?_
      · rw [map_le_iff]
        intro a b hab
        show glue _ _ (ι3 t (e01 a)) (ι3 t (e01 b))
        rw [ι3_e01, ι3_e01]
        exact step_y ⟨show y (pf2 (ι2 t a)) (pf2 (ι2 t b)) by rw [pf2_ι2, pf2_ι2]; exact hab,
          show pi2 (ι2 t a) = pi2 (ι2 t b) by rw [pi2_ι2, pi2_ι2]⟩
      · rw [map_le_iff]
        intro a b hab
        show glue _ _ (ι3 t (e12 a)) (ι3 t (e12 b))
        rw [ι3_e12, ι3_e12]
        exact step_x ⟨show x (pf2 (ι2 t a)) (pf2 (ι2 t b)) by rw [pf2_ι2, pf2_ι2]; exact hab,
          show pi2 (ι2 t a) = pi2 (ι2 t b) by rw [pi2_ι2, pi2_ι2]⟩
    have h2' : pi3 u = pi3 w := h2
    have := key (pi3 u) h1
    rwa [Setoid.comap_rel, ι3_pf3, h2', ι3_pf3] at this

/-- **Copying commutes with stacking.** -/
theorem comp_prodP (x : Part β γ) (y : Part α β) :
    comp (prodP F x) (prodP F y) = prodP F (comp x y) := by
  rw [comp, glue_prodP]
  ext u w
  show (glue x y (pf3 (e02 u)) (pf3 (e02 w)) ∧ pi3 (e02 u) = pi3 (e02 w)) ↔
    (glue x y (e02 (pf2 u)) (e02 (pf2 w)) ∧ pi2 u = pi2 w)
  rw [pf3_e02, pf3_e02, pi3_e02, pi3_e02]

/-- The glued partition as a kernel of (class, index). -/
theorem glue_prodP_ker (x : Part β γ) (y : Part α β) :
    glue (prodP F x) (prodP F y) = Setoid.ker (fun v => (Quotient.mk (glue x y) (pf3 v), pi3 v)) := by
  rw [glue_prodP]
  ext u w
  show (glue x y (pf3 u) (pf3 w) ∧ pi3 u = pi3 w) ↔ _
  rw [Setoid.ker_def, Prod.mk.injEq, Quotient.eq]

/-- **Copying multiplies loops.** -/
theorem nloops_prodP [Finite α] [Finite β] [Finite γ] [Finite F] (x : Part β γ) (y : Part α β) :
    nloops (prodP F x) (prodP F y) = Nat.card F * nloops x y := by
  set h : α ⊕ β ⊕ γ → Quotient (glue x y) := Quotient.mk (glue x y)
  have hg : glue x y = Setoid.ker h := (Setoid.ker_mk_eq _).symm
  rw [nloops_eq_of_ker _ _ _ (glue_prodP_ker x y), nloops_eq_of_ker _ _ _ hg]
  have hR : Set.range (fun v : (α × F) ⊕ (β × F) ⊕ (γ × F) => (h (pf3 v), pi3 v)) = Set.range h ×ˢ Set.univ := by
    ext ⟨c, t⟩
    constructor
    · rintro ⟨v, hv⟩
      simp only [Prod.mk.injEq] at hv
      exact ⟨⟨_, hv.1⟩, trivial⟩
    · rintro ⟨⟨a, rfl⟩, -⟩
      refine ⟨ι3 t a, ?_⟩
      rcases a with _ | _ | _ <;> rfl
  have hS : Set.range ((fun v : (α × F) ⊕ (β × F) ⊕ (γ × F) => (h (pf3 v), pi3 v)) ∘ e02) =
      Set.range (h ∘ e02) ×ˢ Set.univ := by
    ext ⟨c, t⟩
    constructor
    · rintro ⟨v, hv⟩
      simp only [comp_apply, Prod.mk.injEq, pf3_e02] at hv
      exact ⟨⟨pf2 v, hv.1⟩, trivial⟩
    · rintro ⟨⟨a, rfl⟩, -⟩
      refine ⟨ι2 t a, ?_⟩
      rcases a with _ | _ <;> rfl
  rw [hR, hS, show Set.range h ×ˢ (Set.univ : Set F) \ Set.range (h ∘ e02) ×ˢ Set.univ =
      (Set.range h \ Set.range (h ∘ e02)) ×ˢ (Set.univ : Set F) by
    ext ⟨c, t⟩; simp [Set.mem_prod],
    Set.ncard_prod, Set.ncard_univ, mul_comm]

/-- The closure relation of copies is the copies of the closure relation. -/
theorem prodP_sup_closer (x : Part α α) :
    prodP F x ⊔ closer (α × F) = (x ⊔ closer α).comap pf2 ⊓ Setoid.ker pi2 := by
  apply le_antisymm
  · refine sup_le (fun u w h => ⟨(le_sup_left : x ≤ x ⊔ closer α) h.1, h.2⟩) ?_
    intro u w h
    have h' : Sum.elim id id u = Sum.elim id id w := h
    refine ⟨(le_sup_right : closer α ≤ x ⊔ closer α) ?_, ?_⟩
    · show Sum.elim id id (pf2 u) = Sum.elim id id (pf2 w)
      rcases u with _ | _ <;> rcases w with _ | _ <;> simp_all [pf2]
    · rcases u with _ | _ <;> rcases w with _ | _ <;> simp_all [pi2]
  · rintro u w ⟨h1, h2⟩
    have key : ∀ t : F, x ⊔ closer α ≤ (prodP F x ⊔ closer (α × F)).comap (ι2 t) := by
      intro t
      refine sup_le (fun a b hab => ?_) (fun a b hab => ?_)
      · exact (le_sup_left : prodP F x ≤ _) ⟨show x (pf2 (ι2 t a)) (pf2 (ι2 t b)) by rw [pf2_ι2, pf2_ι2]; exact hab,
          show pi2 (ι2 t a) = pi2 (ι2 t b) by rw [pi2_ι2, pi2_ι2]⟩
      · refine (le_sup_right : closer (α × F) ≤ _) ?_
        have hab' : Sum.elim id id a = Sum.elim id id b := hab
        show Sum.elim id id (ι2 t a) = Sum.elim id id (ι2 t b)
        rcases a with _ | _ <;> rcases b with _ | _ <;> simp_all [ι2]
    have h2' : pi2 u = pi2 w := h2
    have := key (pi2 u) h1
    rwa [Setoid.comap_rel, ι2_pf2, h2', ι2_pf2] at this

/-- **Copying multiplies closure circles.** -/
theorem ncl_prodP [Finite α] [Finite F] (x : Part α α) : ncl (prodP F x) = Nat.card F * ncl x := by
  set r := x ⊔ closer α
  have hk : prodP F x ⊔ closer (α × F) = Setoid.ker (fun v => (Quotient.mk r (pf2 v), pi2 v)) := by
    rw [prodP_sup_closer]
    ext u w
    show (r (pf2 u) (pf2 w) ∧ pi2 u = pi2 w) ↔ _
    rw [Setoid.ker_def, Prod.mk.injEq, Quotient.eq]
  have hs : Surjective (fun v : (α × F) ⊕ (α × F) => (Quotient.mk r (pf2 v), pi2 v)) := by
    rintro ⟨c, t⟩
    induction c using Quotient.inductionOn with
    | h a => exact ⟨ι2 t a, show (Quotient.mk r (pf2 (ι2 t a)), pi2 (ι2 t a)) = _ by rw [pf2_ι2, pi2_ι2]⟩
  rw [ncl, hk, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ hs), Nat.card_prod, ncl, mul_comm]


/-- **Copies of a join are the join of copies** (the fibrewise-sup lemma for the cut). -/
theorem prodP_sup {F α β : Type*} (r s : Part α β) : prodP F (r ⊔ s) = prodP F r ⊔ prodP F s := by
  apply le_antisymm
  · rintro u w ⟨h1, h2⟩
    have key : ∀ t : F, r ⊔ s ≤ (prodP F r ⊔ prodP F s).comap (ι2 t) := by
      intro t
      refine sup_le (fun a b hab => ?_) (fun a b hab => ?_)
      · exact (le_sup_left : prodP F r ≤ _) ⟨show r (pf2 (ι2 t a)) (pf2 (ι2 t b)) by rw [pf2_ι2, pf2_ι2]; exact hab,
          show pi2 (ι2 t a) = pi2 (ι2 t b) by rw [pi2_ι2, pi2_ι2]⟩
      · exact (le_sup_right : prodP F s ≤ _) ⟨show s (pf2 (ι2 t a)) (pf2 (ι2 t b)) by rw [pf2_ι2, pf2_ι2]; exact hab,
          show pi2 (ι2 t a) = pi2 (ι2 t b) by rw [pi2_ι2, pi2_ι2]⟩
    have h2' : pi2 u = pi2 w := h2
    have := key (pi2 u) h1
    rwa [Setoid.comap_rel, ι2_pf2, h2', ι2_pf2] at this
  · exact sup_le (fun u w h => ⟨(le_sup_left : r ≤ r ⊔ s) h.1, h.2⟩)
      (fun u w h => ⟨(le_sup_right : s ≤ r ⊔ s) h.1, h.2⟩)

end Fibre

/-! ### Relabelling along equivalences -/

section Relab
variable {α β γ α' β' γ' : Type*}

/-- A diagram read through relabellings of its two ends. -/
@[implicit_reducible] def relab (ea : α' ≃ α) (eb : β' ≃ β) (x : Part α β) : Part α' β' := x.comap (Sum.map ea eb)

/-- The three-layer relabelling. -/
def rel3 (ea : α' ≃ α) (eb : β' ≃ β) (ec : γ' ≃ γ) : α' ⊕ β' ⊕ γ' ≃ α ⊕ β ⊕ γ :=
  Equiv.sumCongr ea (Equiv.sumCongr eb ec)

theorem glue_relab (ea : α' ≃ α) (eb : β' ≃ β) (ec : γ' ≃ γ) (x : Part β γ) (y : Part α β) :
    glue (relab eb ec x) (relab ea eb y) = (glue x y).comap (rel3 ea eb ec) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [map_le_iff]
      intro u w h
      have e : ∀ u : α' ⊕ β', rel3 ea eb ec (e01 u) = e01 (Sum.map ea eb u) := by
        rintro (_ | _) <;> rfl
      show glue x y (rel3 ea eb ec (e01 u)) (rel3 ea eb ec (e01 w))
      rw [e, e]; exact step_y h
    · rw [map_le_iff]
      intro u w h
      have e : ∀ u : β' ⊕ γ', rel3 ea eb ec (e12 u) = e12 (Sum.map eb ec u) := by
        rintro (_ | _) <;> rfl
      show glue x y (rel3 ea eb ec (e12 u)) (rel3 ea eb ec (e12 w))
      rw [e, e]; exact step_x h
  · have key : glue x y ≤ (glue (relab eb ec x) (relab ea eb y)).comap (rel3 ea eb ec).symm := by
      refine sup_le ?_ ?_
      · rw [map_le_iff]
        intro a b hab
        have e : ∀ a : α ⊕ β, (rel3 ea eb ec).symm (e01 a) = e01 (Sum.map ea.symm eb.symm a) := by
          rintro (_ | _) <;> rfl
        show glue _ _ ((rel3 ea eb ec).symm (e01 a)) ((rel3 ea eb ec).symm (e01 b))
        rw [e, e]
        refine step_y ?_
        show y (Sum.map ea eb (Sum.map ea.symm eb.symm a)) (Sum.map ea eb (Sum.map ea.symm eb.symm b))
        rcases a with _ | _ <;> rcases b with _ | _ <;> simpa using hab
      · rw [map_le_iff]
        intro a b hab
        have e : ∀ a : β ⊕ γ, (rel3 ea eb ec).symm (e12 a) = e12 (Sum.map eb.symm ec.symm a) := by
          rintro (_ | _) <;> rfl
        show glue _ _ ((rel3 ea eb ec).symm (e12 a)) ((rel3 ea eb ec).symm (e12 b))
        rw [e, e]
        refine step_x ?_
        show x (Sum.map eb ec (Sum.map eb.symm ec.symm a)) (Sum.map eb ec (Sum.map eb.symm ec.symm b))
        rcases a with _ | _ <;> rcases b with _ | _ <;> simpa using hab
    intro u w h
    have := key h
    simpa [Setoid.comap_rel] using this

theorem comp_relab (ea : α' ≃ α) (eb : β' ≃ β) (ec : γ' ≃ γ) (x : Part β γ) (y : Part α β) :
    comp (relab eb ec x) (relab ea eb y) = relab ea ec (comp x y) := by
  rw [comp, glue_relab]
  ext u w
  have e : ∀ u : α' ⊕ γ', rel3 ea eb ec (e02 u) = e02 (Sum.map ea ec u) := by rintro (_ | _) <;> rfl
  show glue x y (rel3 ea eb ec (e02 u)) (rel3 ea eb ec (e02 w)) ↔ glue x y (e02 (Sum.map ea ec u)) (e02 (Sum.map ea ec w))
  rw [e, e]

theorem nloops_relab (ea : α' ≃ α) (eb : β' ≃ β) (ec : γ' ≃ γ) (x : Part β γ) (y : Part α β) :
    nloops (relab eb ec x) (relab ea eb y) = nloops x y := by
  rw [nloops, glue_relab, ncard_innerSet_comap _ (rel3 ea eb ec).surjective, nloops]
  congr 2
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨Sum.map ea ec u, ?_⟩
    rcases u with _ | _ <;> rfl
  · rintro ⟨u, rfl⟩
    refine ⟨Sum.map ea.symm ec.symm u, ?_⟩
    rcases u with _ | _ <;> simp [rel3, e02]

end Relab

/-! ### The `n`-cable -/

section Cable

/-- The parity twist: in block `j`, strand `t` becomes `t` (even `j`) or `n − 1 − t` (odd `j`).  An involution. -/
def cabTwist (a n : ℕ) : Fin a × Fin n ≃ Fin a × Fin n where
  toFun p := (p.1, if (p.1 : ℕ) % 2 = 0 then p.2 else Fin.rev p.2)
  invFun p := (p.1, if (p.1 : ℕ) % 2 = 0 then p.2 else Fin.rev p.2)
  left_inv p := by rcases p with ⟨j, t⟩; by_cases h : (j : ℕ) % 2 = 0 <;> simp [h]
  right_inv p := by rcases p with ⟨j, t⟩; by_cases h : (j : ℕ) % 2 = 0 <;> simp [h]

/-- Position `n * j + t` of `Fin (n * a)` is strand `t` of block `j`, twisted. -/
def cabE (a n : ℕ) : Fin (n * a) ≃ Fin a × Fin n :=
  (finCongr (Nat.mul_comm n a)).trans (finProdFinEquiv.symm.trans (cabTwist a n))

/-- **The `n`-cable** of a diagram on `a` → `b` points. -/
@[implicit_reducible] def cab (n : ℕ) {a b : ℕ} (x : Part (Fin a) (Fin b)) : Part (Fin (n * a)) (Fin (n * b)) :=
  relab (cabE a n) (cabE b n) (prodP (Fin n) x)

/-- **The cable functor**: cabling commutes with stacking ... -/
theorem cab_comp (n : ℕ) {a b c : ℕ} (x : Part (Fin b) (Fin c)) (y : Part (Fin a) (Fin b)) :
    comp (cab n x) (cab n y) = cab n (comp x y) := by
  rw [cab, cab, cab, comp_relab, comp_prodP]

/-- ... and multiplies loops by `n` ... -/
theorem nloops_cab (n : ℕ) {a b c : ℕ} (x : Part (Fin b) (Fin c)) (y : Part (Fin a) (Fin b)) :
    nloops (cab n x) (cab n y) = n * nloops x y := by
  rw [cab, cab, nloops_relab, nloops_prodP, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- ... and closure circles by `n`. -/
theorem ncl_cab (n : ℕ) {a : ℕ} (x : Part (Fin a) (Fin a)) : ncl (cab n x) = n * ncl x := by
  have hc : closer (Fin (n * a)) = (closer (Fin a × Fin n)).comap (Sum.map (cabE a n) (cabE a n)) := by
    ext u w
    show Sum.elim id id u = Sum.elim id id w ↔ Sum.elim id id (Sum.map (cabE a n) (cabE a n) u) =
      Sum.elim id id (Sum.map (cabE a n) (cabE a n) w)
    rcases u with u | u <;> rcases w with w | w <;> simp
  have hs : (Sum.map (cabE a n) (cabE a n) : _ → _) = ⇑(Equiv.sumCongr (cabE a n) (cabE a n)) := rfl
  rw [ncl, cab, relab, hc, hs, ← comap_sup_of_bij (Equiv.sumCongr (cabE a n) (cabE a n)),
    card_comap_surj _ (Equiv.sumCongr (cabE a n) (cabE a n)).surjective]
  show ncl (prodP (Fin n) x) = _
  rw [ncl_prodP, Nat.card_eq_fintype_card, Fintype.card_fin]


/-- Copies of a kernel are the kernel of (label, index). -/
theorem prodP_ker {F α β L : Type*} (f : α ⊕ β → L) :
    prodP F (Setoid.ker f) = Setoid.ker (fun v => (f (pf2 v), pi2 v)) := by
  ext u w
  show (f (pf2 u) = f (pf2 w) ∧ pi2 u = pi2 w) ↔ _
  rw [Setoid.ker_def, Prod.mk.injEq]

/-- **Generator check**: the `n`-cable of the identity is the identity. -/
theorem cab_idP (n a : ℕ) : cab n (idP a) = idP (n * a) := by
  rw [cab, relab, idP, prodP_ker, comap_ker]
  have key : ∀ v : Fin (n * a) ⊕ Fin (n * a),
      ((idL a (pf2 (Sum.map (cabE a n) (cabE a n) v)), pi2 (Sum.map (cabE a n) (cabE a n) v)) : ℕ × Fin n) =
        (((cabE a n) (Sum.elim id id v)).1.val, ((cabE a n) (Sum.elim id id v)).2) := by
    rintro (v | v) <;> rfl
  have hid : ∀ v : Fin (n * a) ⊕ Fin (n * a), idL (n * a) v = (Sum.elim id id v : Fin (n * a)).val := by
    rintro (v | v) <;> rfl
  ext u w
  show ((idL a (pf2 (Sum.map (cabE a n) (cabE a n) u)), pi2 (Sum.map (cabE a n) (cabE a n) u)) : ℕ × Fin n) =
      (idL a (pf2 (Sum.map (cabE a n) (cabE a n) w)), pi2 (Sum.map (cabE a n) (cabE a n) w)) ↔
    idL (n * a) u = idL (n * a) w
  rw [key, key, hid, hid, Prod.mk.injEq, Fin.val_inj, ← Prod.ext_iff, (cabE a n).apply_eq_iff_eq, Fin.val_inj]

end Cable


/-! ### Positions of a cable: block `p / n`, strand `p % n`, twisted -/

section Arith

/-- The twisted strand index: `r` in an even block, `n − 1 − r` in an odd one. -/
def twv (n q r : ℕ) : ℕ := if q % 2 = 0 then r else n - 1 - r

theorem twv_lt {n q r : ℕ} (hr : r < n) : twv n q r < n := by unfold twv; split_ifs <;> omega

theorem twv_twv {n q r : ℕ} (hr : r < n) : twv n q (twv n q r) = r := by unfold twv; split_ifs <;> omega

theorem twv_add_two (n q r : ℕ) : twv n (q + 2) r = twv n q r := by
  unfold twv; rw [show (q + 2) % 2 = q % 2 by omega]

theorem twv_succ {n q r : ℕ} (hr : r < n) : twv n (q + 1) r = twv n q (n - 1 - r) := by
  unfold twv; split_ifs <;> omega

theorem nlt {n q r c : ℕ} (hr : r < n) : n * q + r < n * c ↔ q < c := by
  constructor
  · intro h; by_contra h'; have := Nat.mul_le_mul_left n (Nat.le_of_not_lt h'); omega
  · intro h; have := Nat.mul_le_mul_left n (show q + 1 ≤ c from h); rw [Nat.mul_succ] at this; omega

theorem ndiv {n q r : ℕ} (hr : r < n) : (n * q + r) / n = q := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem nmod {n q r : ℕ} (hr : r < n) : (n * q + r) % n = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Every position of `Fin (n * a)` is `n * q + r` with `q < a`, `r < n`. -/
theorem pos_split {n a : ℕ} (p : Fin (n * a)) : ∃ q r, (p : ℕ) = n * q + r ∧ r < n ∧ q < a := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by have := p.isLt; simp [h] at this
  refine ⟨p / n, p % n, (Nat.div_add_mod p n).symm, Nat.mod_lt _ hn, ?_⟩
  exact (nlt (Nat.mod_lt _ hn)).1 (by rw [Nat.div_add_mod]; exact p.isLt)

theorem cabE_fst (a n : ℕ) (p : Fin (n * a)) : ((cabE a n p).1 : ℕ) = p / n := by
  simp [cabE, cabTwist]

theorem cabE_snd (a n : ℕ) (p : Fin (n * a)) : ((cabE a n p).2 : ℕ) = twv n (p / n) (p % n) := by
  simp only [cabE, cabTwist, Equiv.trans_apply, Equiv.coe_fn_mk, finProdFinEquiv_symm_apply, twv]
  split_ifs with h1 h2 h2 <;> simp_all [Fin.rev]; omega

/-- The block and the twisted strand of the position `n * q + r`. -/
theorem cabE_val {a n : ℕ} (p : Fin (n * a)) {q r : ℕ} (hp : (p : ℕ) = n * q + r) (hr : r < n) :
    ((cabE a n p).1 : ℕ) = q ∧ ((cabE a n p).2 : ℕ) = twv n q r := by
  rw [cabE_fst, cabE_snd, hp, ndiv hr, nmod hr]; exact ⟨rfl, rfl⟩

theorem cabE_congr {a b n : ℕ} (p : Fin (n * a)) (q : Fin (n * b)) (h : (p : ℕ) = q) :
    ((cabE a n p).1 : ℕ) = (cabE b n q).1 ∧ (cabE a n p).2 = (cabE b n q).2 :=
  ⟨by rw [cabE_fst, cabE_fst, h], Fin.ext (by rw [cabE_snd, cabE_snd, h])⟩

end Arith

/-! ### The cable of a kernel; the cable of the mirror -/

/-- Two labellings with the same kernel: each factors through the other. -/
theorem ker_eq_of_factor {V L L' : Type*} {f : V → L} {g : V → L'} (φ : L' → L) (ψ : L → L')
    (hf : ∀ v, f v = φ (g v)) (hg : ∀ v, g v = ψ (f v)) : Setoid.ker f = Setoid.ker g := by
  ext u w
  show f u = f w ↔ g u = g w
  exact ⟨fun h => by rw [hg u, hg w, h], fun h => by rw [hf u, hf w, h]⟩

/-- The label of a point of the cable: the label of its block and its strand. -/
def cabLab {a b : ℕ} (n : ℕ) {L : Type*} (f : Fin a ⊕ Fin b → L) (v : Fin (n * a) ⊕ Fin (n * b)) : L × Fin n :=
  (f (pf2 (Sum.map (cabE a n) (cabE b n) v)), pi2 (Sum.map (cabE a n) (cabE b n) v))

theorem cab_ker (n : ℕ) {a b : ℕ} {L : Type*} (f : Fin a ⊕ Fin b → L) :
    cab n (Setoid.ker f) = Setoid.ker (cabLab n f) := by
  rw [cab, relab, prodP_ker, comap_ker]; rfl

theorem dual_prodP {F α β : Type*} (x : Part α β) : dual (prodP F x) = prodP F (dual x) := by
  ext u w; rcases u with _ | _ <;> rcases w with _ | _ <;> exact Iff.rfl

/-- **The cable commutes with the mirror.** -/
theorem dual_cab (n : ℕ) {a b : ℕ} (x : Part (Fin a) (Fin b)) : dual (cab n x) = cab n (dual x) := by
  ext u w; rcases u with _ | _ <;> rcases w with _ | _ <;> exact Iff.rfl

/-! ### The cables of the generators are the nests and the grid of `LeCable.lean` -/

/-- **The `n`-cable of a cup** is the nest of `n` cups at position `n i`. -/
theorem cab_cupP (n m i : ℕ) (hi : i ≤ m) :
    cab n (cupP m i) = (cupNest (n * i) n (n * m) (n * (m + 2))).1 := by
  have hval : Injective (Prod.map id Fin.val : ℕ × Fin n → ℕ × ℕ) := fun x y h => by
    simp only [Prod.map, Prod.mk.injEq, id] at h; exact Prod.ext h.1 (Fin.val_injective h.2)
  rw [cupNest_ker n (n * i) (n * m) (n * (m + 2)) (by ring) (Nat.mul_le_mul_left n hi), cupP, cab_ker,
    ← ker_comp_inj (Prod.map id Fin.val) hval]
  -- the labels, as naturals
  let φ : ℕ × ℕ → ℕ ⊕ ℕ := fun x =>
    if x.1 < i then Sum.inl (n * x.1 + twv n x.1 x.2) else if x.1 = i then Sum.inr (twv n i x.2)
    else Sum.inl (n * (x.1 - 2) + twv n x.1 x.2)
  let ψ : ℕ ⊕ ℕ → ℕ × ℕ := fun l => match l with
    | Sum.inl P => if P < n * i then (P / n, twv n (P / n) (P % n)) else (P / n + 2, twv n (P / n) (P % n))
    | Sum.inr d => (i, twv n i d)
  symm
  refine ker_eq_of_factor φ ψ ?_ ?_
  · rintro (p | p) <;> obtain ⟨q, r, hp, hr, hq⟩ := pos_split p <;> obtain ⟨h1, h2⟩ := cabE_val p hp hr
    · simp only [Function.comp_apply, cabLab, pf2, pi2, Sum.map_inl, Sum.elim_inl, Prod.map, id, cupL, h1, h2,
        cupLab, φ]
      by_cases hqi : q < i
      · simp only [hqi, if_true, twv_twv hr, hp]
      · simp only [hqi, if_false, show ¬ q + 2 < i by omega, show q + 2 ≠ i by omega, Nat.add_sub_cancel,
          twv_add_two, twv_twv hr, hp]
    · simp only [Function.comp_apply, cabLab, pf2, pi2, Sum.map_inr, Sum.elim_inr, Prod.map, id, cupL, h1, h2,
        cupLab, arcL, φ, hp]
      by_cases hqi : q < i
      · simp only [hqi, if_true, twv_twv hr, (nlt hr).2 hqi]
      have c1 : ¬ n * q + r < n * i := fun h => hqi ((nlt hr).1 h)
      by_cases hq1 : q = i
      · subst hq1
        have c2 : n * q + r < n * q + 2 * n := by omega
        have c3 : n * q + r < n * q + n := by omega
        simp only [lt_irrefl, if_false, c1, c2, c3, show q < q + 2 by omega, if_true, twv_twv hr,
          show n * q + r - n * q = r by omega]
      by_cases hq2 : q = i + 1
      · subst hq2
        have c2 : n * (i + 1) + r < n * i + 2 * n := by rw [Nat.mul_succ]; omega
        have c3 : ¬ n * (i + 1) + r < n * i + n := by rw [Nat.mul_succ]; omega
        simp only [c1, c2, c3, show ¬ i + 1 < i by omega, show i + 1 < i + 2 by omega, if_true, if_false,
          lt_irrefl]
        rw [twv_succ hr, twv_twv (show n - 1 - r < n by omega), Nat.mul_succ]; congr 1; omega
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
        have c2 : ¬ n * (q' + 2) + r < n * i + 2 * n := by
          rw [show n * i + 2 * n = n * (i + 2) by ring, nlt hr]; omega
        simp only [c1, c2, show ¬ q' + 2 < i + 2 by omega, show ¬ q' + 2 < i by omega,
          show q' + 2 ≠ i by omega, if_false, Nat.add_sub_cancel, twv_twv hr]
        congr 1; rw [Nat.mul_add]; omega
  · rintro (p | p) <;> obtain ⟨q, r, hp, hr, hq⟩ := pos_split p <;> obtain ⟨h1, h2⟩ := cabE_val p hp hr
    · simp only [Function.comp_apply, cabLab, pf2, pi2, Sum.map_inl, Sum.elim_inl, Prod.map, id, cupL, h1, h2,
        cupLab, ψ, hp, ndiv hr, nmod hr]
      by_cases hqi : q < i
      · simp only [hqi, if_true, (nlt hr).2 hqi]
      · have c1 : ¬ n * q + r < n * i := fun h => hqi ((nlt hr).1 h)
        simp only [hqi, if_false, c1]
    · simp only [Function.comp_apply, cabLab, pf2, pi2, Sum.map_inr, Sum.elim_inr, Prod.map, id, cupL, h1, h2,
        cupLab, arcL, ψ, hp]
      by_cases hqi : q < i
      · simp only [hqi, if_true, (nlt hr).2 hqi, ndiv hr, nmod hr]
      have c1 : ¬ n * q + r < n * i := fun h => hqi ((nlt hr).1 h)
      by_cases hq1 : q = i
      · subst hq1
        have c2 : n * q + r < n * q + 2 * n := by omega
        have c3 : n * q + r < n * q + n := by omega
        simp only [lt_irrefl, if_false, c1, c2, c3, show q < q + 2 by omega, if_true,
          show n * q + r - n * q = r by omega]
      by_cases hq2 : q = i + 1
      · subst hq2
        have c2 : n * (i + 1) + r < n * i + 2 * n := by rw [Nat.mul_succ]; omega
        have c3 : ¬ n * (i + 1) + r < n * i + n := by rw [Nat.mul_succ]; omega
        simp only [c1, c2, c3, show ¬ i + 1 < i by omega, show i + 1 < i + 2 by omega, if_true, if_false]
        rw [twv_succ hr, Nat.mul_succ]; congr 2; omega
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
        have c2 : ¬ n * (q' + 2) + r < n * i + 2 * n := by
          rw [show n * i + 2 * n = n * (i + 2) by ring, nlt hr]; omega
        have e3 : n * (q' + 2) + r - 2 * n = n * q' + r := by rw [Nat.mul_add]; omega
        have e4 : ¬ n * q' + r < n * i := by rw [nlt hr]; omega
        simp only [c1, c2, show ¬ q' + 2 < i + 2 by omega, show ¬ q' + 2 < i by omega, if_false, e3, e4,
          ndiv hr, nmod hr, twv_add_two]

/-- **The `n`-cable of a cap** is the nest of `n` caps at position `n i`. -/
theorem cab_capP (n m i : ℕ) (hi : i ≤ m) :
    cab n (capP m i) = (capNest (n * i) n (n * (m + 2)) (n * m)).1 := by
  rw [capNest_dual n (n * i) (n * (m + 2)) (n * m) (by ring), ← cab_cupP n m i hi, dual_cab, dual_cupP]

/-- **The `n`-cable of `e`** is the nest of `n` cups over the nest of `n` caps, the cabled all-`e` grid. -/
theorem cab_eP (n m l : ℕ) (hl : l ≤ m) :
    cab n (eP m l) = (TL3.mulL (cupNest (n * l) n (n * m) (n * (m + 2))) (capNest (n * l) n (n * (m + 2)) (n * m))).1 := by
  rw [eP, ← cab_comp, cab_cupP n m l hl, cab_capP n m l hl]; rfl

/-- **The cabled crossing is the cable of the crossing**: the reference of `XabR` on the `n` cables of the strands
`i, i + 1` (of `N`) is the `n`-cable of the reference `xRef` of the crossing, and closes no loop. -/
theorem XabRef_cab (dir pos : Bool) (n N i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ N) :
    XabRef dir pos (n * N) (n * (i - 1)) n n = cab n (xRef dir pos N i) ∧
      XabL dir pos (n * N) (n * (i - 1)) n n = 0 := by
  by_cases hp : pos = dir
  · subst hp; rw [XabRef_self, XabL_self, xRef_self, cab_idP]; exact ⟨rfl, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  have hx : xRef dir pos (m + 2) (l + 1) = eP m l := by simp [xRef, hp, eRef, show l ≤ m by omega]
  rw [hx, cab_eP n m l (by omega), Nat.add_sub_cancel]
  have key : ∀ M' (k : ℕ), M' = n * m + 2 * n → k ≤ n * m →
      ((XabRef dir pos M' k n n, XabL dir pos M' k n n) : TL3.LP (Fin M') (Fin M')) =
        TL3.mulL (cupNest k n (n * m) M') (capNest k n M' (n * m)) := by
    intro M' k hM hk
    rcases Nat.lt_or_ge M' 2 with hlt | hge
    · obtain rfl : n = 0 := by omega
      obtain rfl : M' = 0 := by omega
      refine Prod.ext ?_ ?_
      · ext u w; rcases u with u | u <;> exact u.elim0
      · show 0 = _
        rw [cupNest_mulL_snd 0 k (0 * m) 0 _ (by omega) hk, capNest_snd 0 k 0 (0 * m) (by omega) hk]
    · obtain ⟨M, rfl⟩ : ∃ M, M' = M + 2 := ⟨M' - 2, by omega⟩
      rw [Xab_grid (Ne.symm (Ne.symm hp)) M k n n (by omega), gridL_eq M k n (by omega) n (n * m) le_rfl (by omega),
        Nat.add_sub_cancel]
  have := key (n * (m + 2)) (n * l) (by ring) (Nat.mul_le_mul_left n (by omega))
  refine ⟨congrArg Prod.fst this, ?_⟩
  have hs := congrArg Prod.snd this
  simp only at hs
  rw [hs, cupNest_mulL_snd n (n * l) (n * m) (n * (m + 2)) _ (by ring)
      (Nat.mul_le_mul_left n (by omega)), capNest_snd n (n * l) (n * (m + 2)) (n * m) (by ring)
      (Nat.mul_le_mul_left n (by omega))]

/-! ### Adding strands on the right -/

/-- `k` straight strands added on the right (`k`-fold `wrP`). -/
@[implicit_reducible] noncomputable def wrN {a b : ℕ} : (k : ℕ) → Part (Fin a) (Fin b) → Part (Fin (a + k)) (Fin (b + k))
  | 0, x => x
  | k + 1, x => wrP (wrN k x)

theorem wrP_ker' {a b : ℕ} {L : Type*} (f : Fin a ⊕ Fin b → L) :
    wrP (Setoid.ker f) = Setoid.ker (Sum.map f id ∘ wrπ a b) := by
  rw [wrP, addPt_ker]; rfl

/-- The labels of `wrN k (ker f)`: the old points keep their label, the added strand `t` is labelled `t`. -/
def wrNL {a b : ℕ} {L : Type*} (k : ℕ) (f : Fin a ⊕ Fin b → L) : Fin (a + k) ⊕ Fin (b + k) → L ⊕ Fin k
  | Sum.inl p => if h : (p : ℕ) < a then Sum.inl (f (Sum.inl ⟨p, h⟩)) else Sum.inr ⟨p - a, by omega⟩
  | Sum.inr p => if h : (p : ℕ) < b then Sum.inl (f (Sum.inr ⟨p, h⟩)) else Sum.inr ⟨p - b, by omega⟩

theorem wrN_ker {a b : ℕ} {L : Type*} (f : Fin a ⊕ Fin b → L) :
    ∀ k, wrN k (Setoid.ker f) = Setoid.ker (wrNL k f)
  | 0 => by
    rw [wrN, ← ker_comp_inj (Sum.inl : L → L ⊕ Fin 0) Sum.inl_injective f]
    apply ker_congr
    rintro (⟨p, hp⟩ | ⟨p, hp⟩) <;> simp [wrNL, hp]
  | k + 1 => by
    let ψ : L ⊕ Fin (k + 1) → (L ⊕ Fin k) ⊕ Unit :=
      Sum.elim (fun l => Sum.inl (Sum.inl l)) (fun t => if h : (t : ℕ) < k then Sum.inl (Sum.inr ⟨t, h⟩) else Sum.inr ())
    have hψ : Injective ψ := by
      rintro (l | ⟨t, ht⟩) (l' | ⟨t', ht'⟩) h
      · simpa [ψ] using h
      · by_cases h2 : t' < k <;> simp [ψ, h2] at h
      · by_cases h1 : t < k <;> simp [ψ, h1] at h
      · by_cases h1 : t < k <;> by_cases h2 : t' < k <;> simp [ψ, h1, h2] at h ⊢ <;> omega
    rw [wrN, wrN_ker f k, wrP_ker', ← ker_comp_inj ψ hψ (wrNL (k + 1) f)]
    apply ker_congr
    rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · by_cases h1 : p < a
      · simp [wrπ, wrNL, ψ, h1, show p < a + k by omega]
      by_cases h2 : p < a + k
      · simp [wrπ, wrNL, ψ, h1, h2, show p - a < k by omega]
      · simp [wrπ, wrNL, ψ, h1, h2, show ¬ p - a < k by omega]
    · by_cases h1 : p < b
      · simp [wrπ, wrNL, ψ, h1, show p < b + k by omega]
      by_cases h2 : p < b + k
      · simp [wrπ, wrNL, ψ, h1, h2, show p - b < k by omega]
      · simp [wrπ, wrNL, ψ, h1, h2, show ¬ p - b < k by omega]

/-- **The cable of `wrP`**: the `n`-cable of a diagram with one strand added on the right is the `n`-cable of the
diagram with `n` strands added on the right, when both ends have the same parity (as every planar diagram has). -/
theorem cab_wrP (n : ℕ) {a b : ℕ} (hab : a % 2 = b % 2) (A : Part (Fin a) (Fin b)) :
    cab n (wrP A) = wrN n (cab n A) := by
  rw [← Setoid.ker_mk_eq A, wrP_ker', cab_ker, cab_ker, wrN_ker]
  set f := @Quotient.mk'' _ A
  let χ : (Quotient A × Fin n) ⊕ Fin n → (Quotient A ⊕ Unit) × Fin n :=
    Sum.elim (fun x => (Sum.inl x.1, x.2)) (fun r => (Sum.inr (), ⟨twv n a r, twv_lt r.isLt⟩))
  have hχ : Injective χ := by
    rintro (⟨l, t⟩ | r) (⟨l', t'⟩ | r') h <;> simp only [χ, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · rw [Sum.inl.injEq] at h; rw [h.1, h.2]
    · simp at h
    · simp at h
    · have := congrArg Fin.val h.2
      simp only at this
      congr 1
      rw [Fin.ext_iff, ← twv_twv (q := a) r.isLt, ← twv_twv (q := a) r'.isLt, this]
  rw [← ker_comp_inj χ hχ (wrNL n (cabLab n f))]
  apply ker_congr
  rintro (p | p) <;> obtain ⟨q, r, hp, hr, hq⟩ := pos_split p <;> obtain ⟨h1, h2⟩ := cabE_val p hp hr
  · by_cases hqa : q < a
    · have hpa : (p : ℕ) < n * a := by rw [hp]; exact (nlt hr).2 hqa
      obtain ⟨g1, g2⟩ := cabE_val (⟨p, hpa⟩ : Fin (n * a)) hp hr
      simp only [Function.comp_apply, cabLab, pf2, pi2, Sum.map_inl, Sum.elim_inl, wrNL, dif_pos hpa, χ]
      have hw : wrπ a b (Sum.inl ((cabE (a + 1) n) p).1) = Sum.inl (Sum.inl ((cabE a n) ⟨p, hpa⟩).1) := by
        simp only [wrπ, h1, hqa, dif_pos]; congr 2; exact Fin.ext (by rw [g1])
      rw [hw]; exact Prod.ext rfl (Fin.ext (by rw [h2, g2]))
    · have hqe : q = a := by omega
      rw [hqe] at hp h1 h2
      have hpa : ¬ (p : ℕ) < n * a := by rw [hp]; omega
      simp only [Function.comp_apply, cabLab, pf2, pi2, Sum.map_inl, Sum.elim_inl, wrNL, dif_neg hpa, χ,
        Sum.elim_inr]
      have hw : wrπ a b (Sum.inl ((cabE (a + 1) n) p).1) = Sum.inr () := by simp [wrπ, h1]
      rw [hw]; exact Prod.ext rfl (Fin.ext (by rw [h2]; simp only; congr 1; omega))
  · by_cases hqb : q < b
    · have hpb : (p : ℕ) < n * b := by rw [hp]; exact (nlt hr).2 hqb
      obtain ⟨g1, g2⟩ := cabE_val (⟨p, hpb⟩ : Fin (n * b)) hp hr
      simp only [Function.comp_apply, cabLab, pf2, pi2, Sum.map_inr, Sum.elim_inr, wrNL, dif_pos hpb, χ,
        Sum.elim_inl]
      have hw : wrπ a b (Sum.inr ((cabE (b + 1) n) p).1) = Sum.inl (Sum.inr ((cabE b n) ⟨p, hpb⟩).1) := by
        simp only [wrπ, h1, hqb, dif_pos]; congr 2; exact Fin.ext (by rw [g1])
      rw [hw]; exact Prod.ext rfl (Fin.ext (by rw [h2, g2]))
    · have hqe : q = b := by omega
      rw [hqe] at hp h1 h2
      have hpb : ¬ (p : ℕ) < n * b := by rw [hp]; omega
      simp only [Function.comp_apply, cabLab, pf2, pi2, Sum.map_inr, Sum.elim_inr, wrNL, dif_neg hpb, χ]
      have hw : wrπ a b (Sum.inr ((cabE (b + 1) n) p).1) = Sum.inr () := by simp [wrπ, h1]
      rw [hw]; refine Prod.ext rfl (Fin.ext ?_)
      rw [h2]; simp only; unfold twv; rw [hab, hp, show n * b + r - n * b = r by omega]

end JonesRec.Recon.Le

#print axioms JonesRec.Recon.Le.cab_comp
#print axioms JonesRec.Recon.Le.nloops_cab
#print axioms JonesRec.Recon.Le.ncl_cab
#print axioms JonesRec.Recon.Le.prodP_sup
#print axioms JonesRec.Recon.Le.dual_cab
#print axioms JonesRec.Recon.Le.cab_idP
#print axioms JonesRec.Recon.Le.cab_cupP
#print axioms JonesRec.Recon.Le.cab_capP
#print axioms JonesRec.Recon.Le.cab_eP
#print axioms JonesRec.Recon.Le.XabRef_cab
#print axioms JonesRec.Recon.Le.wrN_ker
#print axioms JonesRec.Recon.Le.cab_wrP
