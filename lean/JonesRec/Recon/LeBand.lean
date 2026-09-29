import JonesRec.Recon.JonesBound

/-!
# Le's band with its position: layer (L-a)

`JonesBound.lean` bounds `jonesPoly w n` in a symmetric band `[-R, R]` by tracking the predicate `Bd` (every
coefficient in `[-k, k]`).  That band ignores *where* the exponents sit.  This file proves the sharp version, Le's
degree bound for the coloured Jones polynomial with its centre, up to the value of two loop totals:

* **`jonesPoly_supportedIn_LA`.**  For every word `w` (knot or not) and colour `n`, with `k = |w|` and
  `wr = Engine.writhe w`, every exponent of `jonesPoly w n` lies in
  `[−k n² − 2·LB w n − wr (n² + 2n),  k n² + 2·LA w n − wr (n² + 2n)]`
  (the two ends are `jonesPoly_upTo_LA` and `jonesPoly_downTo_LB`).

Here `LA w n` (resp. `LB w n`) is the number of loops closed while building the **all-A (resp. all-B) reference
diagram** of `cutR δZ n (cableR δZ unitT n w)`: the smoothings of the `|w|·n²` elementary crossings, stacked by the
same recursions as `sOverR`, `XabR`, `crossR`, `cableR` (the reference `refCable`, loops `cableL`), and then closed
by the cut (the reference `refCut = cutP n refCable`, loops `cutL`); `Good.cutCable` records the whole diagram
before the frame with offset `|w|·n² + 2·LA w n` (resp. `LB`) and reference `refCut`.  They are defined through
`nloops`, so they are not computable as they stand.  Their closed form
`n·(s − 1)`, with `s` the number of circles of the all-A (all-B) state of the closed 3-braid, is **not** proved
here.

**The predicates.**  For `X : NCDiag n m →₀ ℤ[T;T⁻¹]`, an offset `a : ℤ` and a reference partition `A`,
`HiBd X a A` says: in every two-sided context `T ∘ _ ∘ B` (`T`, `B` arbitrary partitions), every exponent of the
coefficient `X u` is at most `a + 2·Ψ T A B − 2·Ψ T u B`, where `Ψ T u B = nloops (T ∘ u) B + nloops T u` counts the
loops that `u` closes in the context (`Ψ`, `Ψ_eq`: the inner classes of `total T u B`).  `LoBd` is the mirror
(every exponent at least `−a − 2·Ψ T A B + 2·Ψ T u B`).  In the trivial context the loop terms vanish, so they bound
every exponent of every coefficient by `a`, resp. `−a` (`HiBd.upTo`, `LoBd.downTo`).

**The mathematics.**
* *Setoid flip* (`ncard_innerSet_sup_pairS_le`, `ncard_innerSet_le_sup_pairS`): joining one pair of points of a
  setoid on a finite type changes the number of classes avoiding a set `C` by `0` or `−1`.
* *Local flip* (`flip_identity`): `1` and `e_{l+1}` (the partition `eP m l`, a cap under a cup) become the same
  partition after joining one pair of points each; both sides are the kernel of "position, with `l + 1 ↦ l`".  With
  the setoid flip this gives `Ψ_flip`: replacing `1` by `e` changes the loops of any context by at most one.
* *Stacking* (`HiBd.compR`, `LoBd.compR`): from `X` with `(a, A)` and `Y` with `(b, A')` one gets `compR δZ X Y`
  with `(a + b + 2·nloops A A', A ∘ A')`.  The proof applies the bound of `X` in the context `(T, y ∘ B)` and that
  of `Y` in `(T ∘ A, B)`, and re-brackets with `Ψ_comp_left` / `Ψ_comp_right` (only `nloops_assoc` and
  `comp_assoc'`); no planarity is used.  The factor `δZ^k` has exponents in `[−2k, 2k]`.
* *Crossings* (`HiBd.XR_pos`, `HiBd.XR_neg`, `LoBd.XR_pos`, `LoBd.XR_neg`): each crossing `A^{±1}·1 + A^{∓1}·e` has
  offset `1`, with its A-smoothing as reference for `HiBd` and its B-smoothing for `LoBd`; this is where `Ψ_flip`
  enters.
* *Adding a strand.*  Neither predicate is stable under `wrR` alone: in a context `T ∘ wrP u ∘ B` the new strand joins
  `T` to `B` outside `u`.  So the file works with the inductive class `Good dir` of sums built from the generators
  (identity, cups, caps, crossings) by stacking.  It is closed under `wrR` (`Good.wrR`: `wrR` commutes with stacking,
  `wrR_compR`, and sends each generator to a generator), and each member satisfies `HiBd` (`Good.hiBd`, `dir = true`)
  or `LoBd` (`Good.loBd`, `dir = false`); so the predicates hold for every `wr`-iterate.  Closing strands
  (`pcR = cap ∘ wrR Z ∘ cup`) therefore keeps `Good` (`Good.pcR`, `Good.pcIterR`, `Good.cutR`), and so does the
  cabled braid (`Good.sOverR`, `Good.XabR`, `Good.crossR`, `Good.cableR`, with offset `|w|·n²`).
* *Letters of sign `dir`* (`crossRef_self`, `crossL_self`, `cableRef_self`, `cableL_self`): a crossing whose
  sign matches the smoothing has reference `1`, so it adds no loops; for a positive word `LA w n = cutL n 1`
  (`LA_of_pos`), and for a word without positive letters `LB w n = cutL n 1` (`LB_of_nonpos`).
* *Frame.*  `frameZ_eq` (`±A^{−wr(n²+2n)}`) shifts the band (`frame_supportedIn`).

Mathlib supplies `Setoid` (lattice structure, `Setoid.ker`, `Setoid.map`), `Set.ncard` and its image/insert
inequalities, `Finsupp.mapDomain` and the Laurent-polynomial support API.  The partition calculus (`comp`, `nloops`,
`total`, `innerSet`, `pairS`, `sup_pairS_iff`, `ker_sup_pairS`, `comp_cup_ker`, `loops_total_right`, `wrP_comp`,
`nloops_wrP`, `wrP_idP`, `wrP_cupP`, `wrP_capP`) is the project's own (`TL/Match`), as are `SupportedIn`
(`LaurentInterp`), `SupportedIn.mul'` (`LaurentL1`), `δZ_supportedIn` and `frameZ_eq` (`JonesBound`).  Headlines:
`jonesPoly_supportedIn_LA`, `jonesPoly_upTo_LA`, `jonesPoly_downTo_LB`; also `Ψ_flip`, `HiBd.compR`, `LoBd.compR`,
`Good.wrR`, `Good.cutR`, `Good.cableR`, `Good.cutCable`, and the definitions `refCable`, `refCut`, `LA`, `LB`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.Match

/-! ### Joining one pair of points changes the number of inner classes by `0` or `-1` -/

section SetoidFlip
variable {V : Type*} [Finite V]

/-- Joining two points never increases the number of classes missing `C`. -/
theorem ncard_innerSet_sup_pairS_le (r : Setoid V) (a b : V) (C : Set V) :
    (innerSet (r ⊔ pairS a b) C).ncard ≤ (innerSet r C).ncard := by
  set s := r ⊔ pairS a b
  let φ : Quotient r → Quotient s := Quotient.map id (fun _ _ h => (le_sup_left : r ≤ s) h)
  have hsub : innerSet s C ⊆ φ '' innerSet r C := by
    intro c hc
    induction c using Quotient.inductionOn with | h v => ?_
    refine ⟨Quotient.mk r v, fun u hu => ?_, rfl⟩
    exact hc u (Quotient.sound ((le_sup_left : r ≤ s) (Quotient.exact hu)))
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- Joining two points removes at most one class missing `C`. -/
theorem ncard_innerSet_le_sup_pairS (r : Setoid V) (a b : V) (C : Set V) :
    (innerSet r C).ncard ≤ (innerSet (r ⊔ pairS a b) C).ncard + 1 := by
  classical
  set s := r ⊔ pairS a b
  let φ : Quotient r → Quotient s := Quotient.map id (fun _ _ h => (le_sup_left : r ≤ s) h)
  set S := innerSet r C
  set S' := innerSet s C
  set ca := Quotient.mk r a
  set cb := Quotient.mk r b
  set S0 := S \ {ca, cb}
  -- away from the classes of `a` and `b`, `s` is `r`
  have away : ∀ u v, ¬ r v a → ¬ r v b → s u v → r u v := by
    intro u v ha hb h
    rcases (sup_pairS_iff r a b u v).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd (r.symm' h) hb
    · exact absurd (r.symm' h) ha
  have mem0 : ∀ c ∈ S0, ∃ v, c = Quotient.mk r v ∧ ¬ r v a ∧ ¬ r v b := by
    intro c hc
    induction c using Quotient.inductionOn with | h v => ?_
    refine ⟨v, rfl, fun h => hc.2 (Or.inl (Quotient.sound h)), fun h => hc.2 (Or.inr (Quotient.sound h))⟩
  have hinj : Set.InjOn φ S0 := by
    intro c1 h1 c2 h2 h
    obtain ⟨v1, rfl, -, -⟩ := mem0 c1 h1
    obtain ⟨v2, rfl, ha2, hb2⟩ := mem0 c2 h2
    exact Quotient.sound (away v1 v2 ha2 hb2 (Quotient.exact h))
  have himg : φ '' S0 ⊆ S' := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨v, rfl, ha, hb⟩ := mem0 c hc
    intro u hu
    exact hc.1 u (Quotient.sound (away u v ha hb (Quotient.exact hu)))
  have h0 : S0.ncard ≤ S'.ncard := by
    rw [← hinj.ncard_image]; exact Set.ncard_le_ncard himg (Set.toFinite _)
  by_cases hboth : ca ∈ S ∧ cb ∈ S
  · -- the merged class of `a` and `b` is new in `S'`
    have hca : φ ca ∈ S' := by
      intro u hu
      rcases (sup_pairS_iff r a b u a).1 (Quotient.exact hu) with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact hboth.1 u (Quotient.sound h)
      · exact hboth.1 u (Quotient.sound h)
      · exact hboth.2 u (Quotient.sound h)
    have hnot : φ ca ∉ φ '' S0 := by
      rintro ⟨c, hc, hφ⟩
      obtain ⟨v, rfl, ha, hb⟩ := mem0 c hc
      rcases (sup_pairS_iff r a b v a).1 (Quotient.exact hφ) with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact ha h
      · exact ha h
      · exact hb h
    have h1 : S0.ncard + 1 ≤ S'.ncard := by
      rw [← hinj.ncard_image, ← Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
      exact Set.ncard_le_ncard (Set.insert_subset hca himg) (Set.toFinite _)
    have h2 : S.ncard ≤ S0.ncard + 2 := by
      have : S ⊆ insert ca (insert cb S0) := by
        intro c hc
        by_cases h1 : c = ca
        · exact Or.inl h1
        by_cases h2 : c = cb
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨hc, by rintro (h | h) <;> contradiction⟩)
      refine (Set.ncard_le_ncard this (Set.toFinite _)).trans ?_
      exact (Set.ncard_insert_le _ _).trans (by have := Set.ncard_insert_le cb S0; omega)
    omega
  · have : ∃ c, S ⊆ insert c S0 := by
      by_cases hca : ca ∈ S
      · refine ⟨ca, fun c hc => ?_⟩
        by_cases h1 : c = ca
        · exact Or.inl h1
        · refine Or.inr ⟨hc, ?_⟩
          rintro (h | h)
          · exact h1 h
          · exact hboth ⟨hca, h ▸ hc⟩
      · refine ⟨cb, fun c hc => ?_⟩
        by_cases h1 : c = cb
        · exact Or.inl h1
        · refine Or.inr ⟨hc, ?_⟩
          rintro (h | h)
          · exact hca (h ▸ hc)
          · exact h1 h
    obtain ⟨c, hc⟩ := this
    exact (Set.ncard_le_ncard hc (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by omega))

end SetoidFlip

/-! ### The local flip `1 ↔ e_i`, and its effect on the loops of any two-sided context -/

section LocalFlip
variable {V W : Type*}

theorem map_pairS (f : V → W) (a b : V) : (pairS a b).map f = pairS (f a) (f b) := by
  apply le_antisymm
  · rw [map_le_iff]
    exact Setoid.eqvGen_le fun u w ⟨hu, hw⟩ => by
      subst hu hw; exact Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩
  · exact Setoid.eqvGen_le fun u w ⟨hu, hw⟩ => by
      subst hu hw
      exact Setoid.le_comap_map (f := f) (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩ : pairS a b a b)

/-- The generator `e_{l+1}` on `m + 2` strands as a partition: a cap under a cup. -/
@[implicit_reducible] def eP (m l : ℕ) : Part (Fin (m + 2)) (Fin (m + 2)) := comp (cupP m l) (capP m l)

/-- The collapsed labelling: positions, with `l + 1` sent to `l`. -/
def flipL (m l : ℕ) : Fin (m + 2) ⊕ Fin (m + 2) → ℕ :=
  fun v => if idL (m + 2) v = l + 1 then l else idL (m + 2) v

theorem idP_sup_pairS (m l : ℕ) (hl : l ≤ m) :
    idP (m + 2) ⊔ pairS (Sum.inl ⟨l, by omega⟩) (Sum.inl ⟨l + 1, by omega⟩) = Setoid.ker (flipL m l) := by
  rw [show idP (m + 2) = Setoid.ker (idL (m + 2)) from rfl, ker_sup_pairS]
  rfl

theorem eP_label (m l : ℕ) (hl : l ≤ m) (v : Fin (m + 2) ⊕ Fin (m + 2)) :
    (if (Sum.map (capL m l) id ∘ cupπ m l hl) v =
        (Sum.map (capL m l) id ∘ cupπ m l hl) (Sum.inr ⟨l, by omega⟩)
      then (Sum.map (capL m l) id ∘ cupπ m l hl) (Sum.inl ⟨l, by omega⟩)
      else (Sum.map (capL m l) id ∘ cupπ m l hl) v) = Sum.inl (flipL m l v) := by
  have hb : (Sum.map (capL m l) id ∘ cupπ m l hl) (Sum.inr ⟨l, by omega⟩) = Sum.inr () := by
    simp [cupπ]
  have ha : (Sum.map (capL m l) id ∘ cupπ m l hl) (Sum.inl ⟨l, by omega⟩) = Sum.inl l := by
    simp [cupπ, capL]
  simp only [hb, ha]
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩
  · have : (Sum.map (capL m l) id ∘ cupπ m l hl) (Sum.inl ⟨j, hj⟩) =
        Sum.inl (if j < l then j else if j < l + 2 then l else j) := by
      simp [cupπ, capL]
    rw [this, if_neg (by simp), flipL, idL]
    simp only [Sum.elim_inl, Sum.inl.injEq]
    split_ifs <;> omega
  · by_cases h : l ≤ j ∧ j < l + 2
    · have : (Sum.map (capL m l) id ∘ cupπ m l hl) (Sum.inr ⟨j, hj⟩) = Sum.inr () := by
        simp [cupπ, h]
      rw [this, if_pos rfl, flipL, idL]
      simp only [Sum.elim_inr, Sum.inl.injEq]
      split_ifs <;> omega
    · have : (Sum.map (capL m l) id ∘ cupπ m l hl) (Sum.inr ⟨j, hj⟩) = Sum.inl j := by
        simp only [Function.comp_apply, cupπ, dif_neg h, Sum.map_inl, capL, Sum.elim_inr, Sum.inl.injEq]
        split_ifs <;> omega
      rw [this, if_neg (by simp), flipL, idL]
      simp only [Sum.elim_inr, Sum.inl.injEq]
      split_ifs <;> omega

theorem eP_sup_pairS (m l : ℕ) (hl : l ≤ m) :
    eP m l ⊔ pairS (Sum.inl ⟨l, by omega⟩) (Sum.inr ⟨l, by omega⟩) = Setoid.ker (flipL m l) := by
  rw [eP, show capP m l = Setoid.ker (capL m l) from rfl, comp_cup_ker m l hl, ker_sup_pairS]
  ext u w
  simp only [Setoid.ker_def]
  rw [eP_label m l hl u, eP_label m l hl w, Sum.inl.injEq]

/-- **The local flip**: `1` and `e` become equal after joining one pair each. -/
theorem flip_identity (m l : ℕ) (hl : l ≤ m) :
    idP (m + 2) ⊔ pairS (Sum.inl ⟨l, by omega⟩) (Sum.inl ⟨l + 1, by omega⟩) =
      eP m l ⊔ pairS (Sum.inl ⟨l, by omega⟩) (Sum.inr ⟨l, by omega⟩) := by
  rw [idP_sup_pairS m l hl, eP_sup_pairS m l hl]

/-- The loops of `u` in the two-sided context `T ∘ _ ∘ B`. -/
noncomputable def Ψ {α β γ δ : Type*} (T : Part γ δ) (u : Part β γ) (B : Part α β) : ℕ :=
  nloops (comp T u) B + nloops T u

theorem Ψ_eq {α β γ δ : Type*} [Finite α] [Finite β] [Finite γ] [Finite δ]
    (T : Part γ δ) (u : Part β γ) (B : Part α β) :
    Ψ T u B = (innerSet (total T u B) (Set.range i03)).ncard := loops_total_right T u B

theorem total_sup_pairS {α β γ δ : Type*} (T : Part γ δ) (u : Part β γ) (B : Part α β) (p q : β ⊕ γ) :
    total T (u ⊔ pairS p q) B = total T u B ⊔ pairS (i12 p) (i12 q) := by
  rw [total, total, map_sup, map_pairS]
  ac_rfl

/-- **Flip in context**: replacing `1` by `e` changes the loops of any context by at most one, both ways. -/
theorem Ψ_flip {α δ : Type*} [Finite α] [Finite δ] (m l : ℕ) (hl : l ≤ m)
    (T : Part (Fin (m + 2)) δ) (B : Part α (Fin (m + 2))) :
    Ψ T (eP m l) B ≤ Ψ T (idP (m + 2)) B + 1 ∧ Ψ T (idP (m + 2)) B ≤ Ψ T (eP m l) B + 1 := by
  have h : (innerSet (total T (idP (m + 2) ⊔ pairS (Sum.inl ⟨l, by omega⟩) (Sum.inl ⟨l + 1, by omega⟩)) B)
      (Set.range i03)).ncard = (innerSet (total T (eP m l ⊔ pairS (Sum.inl ⟨l, by omega⟩)
        (Sum.inr ⟨l, by omega⟩)) B) (Set.range i03)).ncard := by rw [flip_identity m l hl]
  rw [total_sup_pairS, total_sup_pairS] at h
  rw [Ψ_eq, Ψ_eq]
  constructor
  · have h1 := ncard_innerSet_le_sup_pairS (total T (eP m l) B)
      (i12 (Sum.inl ⟨l, by omega⟩)) (i12 (Sum.inr ⟨l, by omega⟩)) (Set.range i03)
    have h2 := ncard_innerSet_sup_pairS_le (total T (idP (m + 2)) B)
      (i12 (Sum.inl ⟨l, by omega⟩)) (i12 (Sum.inl ⟨l + 1, by omega⟩)) (Set.range i03)
    omega
  · have h1 := ncard_innerSet_le_sup_pairS (total T (idP (m + 2)) B)
      (i12 (Sum.inl ⟨l, by omega⟩)) (i12 (Sum.inl ⟨l + 1, by omega⟩)) (Set.range i03)
    have h2 := ncard_innerSet_sup_pairS_le (total T (eP m l) B)
      (i12 (Sum.inl ⟨l, by omega⟩)) (i12 (Sum.inr ⟨l, by omega⟩)) (Set.range i03)
    omega

end LocalFlip

/-! ### The position-aware degree predicate, its closure under stacking, and the crossing -/

section Sharp
open LaurentPolynomial

/-- Loop identities for re-bracketing a context (from `nloops_assoc`, `comp_assoc'`). -/
theorem Ψ_comp_left {α β γ δ ε : Type*} [Finite α] [Finite β] [Finite γ] [Finite δ] [Finite ε]
    (T : Part δ ε) (x : Part γ δ) (y : Part β γ) (B : Part α β) :
    Ψ T (comp x y) B + nloops x y = Ψ T x (comp y B) + nloops y B := by
  unfold Ψ
  have h1 := nloops_assoc (comp T x) y B
  have h2 := nloops_assoc T x y
  rw [comp_assoc'] at h1
  omega

theorem Ψ_comp_right {α β γ δ ε : Type*} [Finite α] [Finite β] [Finite γ] [Finite δ] [Finite ε]
    (T : Part δ ε) (x : Part γ δ) (y : Part β γ) (B : Part α β) :
    Ψ T x (comp y B) + nloops y B = Ψ (comp T x) y B + nloops T x := by
  unfold Ψ
  have h1 := nloops_assoc (comp T x) y B
  omega

/-- Every exponent of `P` is at most `h`. -/
def UpTo (P : ℤ[T;T⁻¹]) (h : ℤ) : Prop := ∀ e ∈ P.coeff.support, e ≤ h

theorem UpTo.mul {P Q : ℤ[T;T⁻¹]} {h1 h2 : ℤ} (hP : UpTo P h1) (hQ : UpTo Q h2) : UpTo (P * Q) (h1 + h2) := by
  obtain ⟨l1, hl1⟩ := P.coeff.support.bddBelow
  obtain ⟨l2, hl2⟩ := Q.coeff.support.bddBelow
  have sP : SupportedIn P l1 h1 := fun e he => Finset.mem_Icc.mpr ⟨hl1 he, hP e he⟩
  have sQ : SupportedIn Q l2 h2 := fun e he => Finset.mem_Icc.mpr ⟨hl2 he, hQ e he⟩
  exact fun e he => (Finset.mem_Icc.mp ((sP.mul' sQ) he)).2

theorem upTo_δZ_pow (k : ℕ) : UpTo (δZ ^ k) (2 * k) := fun e he => by
  have := Finset.mem_Icc.mp ((δZ_supportedIn.pow' k) he); linarith

/-- **The sharp upper predicate.**  In every two-sided context `T ∘ _ ∘ B`, every exponent of the coefficient of a
diagram `u`, plus twice the loops `u` closes in the context, is at most `a` plus twice the loops the reference
diagram `A` closes in the same context. -/
def HiBd {n m : ℕ} (X : NCDiag n m →₀ ℤ[T;T⁻¹]) (a : ℤ) (A : Part (Fin n) (Fin m)) : Prop :=
  ∀ (j k : ℕ) (T : Part (Fin m) (Fin k)) (B : Part (Fin j) (Fin n)) (u : NCDiag n m),
    UpTo (X u) (a + 2 * (Ψ T A B : ℤ) - 2 * (Ψ T u.1 B : ℤ))

theorem HiBd.zero {n m : ℕ} (a : ℤ) (A : Part (Fin n) (Fin m)) : HiBd (0 : NCDiag n m →₀ ℤ[T;T⁻¹]) a A :=
  fun _ _ _ _ _ e he => by simp at he

theorem HiBd.add {n m : ℕ} {X Y : NCDiag n m →₀ ℤ[T;T⁻¹]} {a : ℤ} {A : Part (Fin n) (Fin m)}
    (hX : HiBd X a A) (hY : HiBd Y a A) : HiBd (X + Y) a A := by
  intro j k T B u e he
  rw [Finsupp.add_apply] at he
  by_cases h1 : e ∈ (X u).coeff.support
  · exact hX j k T B u e h1
  · by_cases h2 : e ∈ (Y u).coeff.support
    · exact hY j k T B u e h2
    · exfalso; rw [Finsupp.mem_support_iff] at he; rw [Finsupp.notMem_support_iff] at h1 h2
      exact he (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero])

theorem HiBd.sum {n m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NCDiag n m →₀ ℤ[T;T⁻¹]) {a : ℤ}
    {A : Part (Fin n) (Fin m)} (h : ∀ i ∈ s, HiBd (f i) a A) : HiBd (∑ i ∈ s, f i) a A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HiBd.zero a A
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem HiBd.single {n m : ℕ} (z : NCDiag n m) (r : ℤ[T;T⁻¹]) {a : ℤ} {A : Part (Fin n) (Fin m)}
    (h : ∀ (j k : ℕ) (T : Part (Fin m) (Fin k)) (B : Part (Fin j) (Fin n)),
      UpTo r (a + 2 * (Ψ T A B : ℤ) - 2 * (Ψ T z.1 B : ℤ))) :
    HiBd (Finsupp.single z r) a A := by
  classical
  intro j k T B u e he
  rw [Finsupp.single_apply] at he
  split_ifs at he with hu
  · subst hu; exact h j k T B e he
  · simp at he

/-- **Stacking.**  The reference diagrams compose, and the offsets add up with the loops between them. -/
theorem HiBd.compR {n m k : ℕ} {X : NCDiag m k →₀ ℤ[T;T⁻¹]} {Y : NCDiag n m →₀ ℤ[T;T⁻¹]} {a b : ℤ}
    {A : Part (Fin m) (Fin k)} {A' : Part (Fin n) (Fin m)} (hX : HiBd X a A) (hY : HiBd Y b A') :
    HiBd (JonesRec.Recon.compR δZ X Y) (a + b + 2 * (nloops A A' : ℤ)) (comp A A') := by
  have hXY : JonesRec.Recon.compR δZ X Y = ∑ x ∈ X.support, ∑ y ∈ Y.support,
      Finsupp.single (dcomp admissible_nc x y) (X x * Y y * δZ ^ nloops x.1 y.1) := by
    conv_lhs => rw [← Finsupp.sum_single X, ← Finsupp.sum_single Y]
    simp only [Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply, compR_single]
    exact Finset.sum_comm
  rw [hXY]
  refine HiBd.sum _ _ fun x _ => HiBd.sum _ _ fun y _ => HiBd.single _ _ fun j k' T B => ?_
  have h1 := hX j _ T (comp y.1 B) x
  have h2 := hY j _ (comp T A) B y
  have h3 := upTo_δZ_pow (nloops x.1 y.1)
  have i1 := Ψ_comp_left T x.1 y.1 B
  have i2 := Ψ_comp_right T A y.1 B
  have i3 := Ψ_comp_left T A A' B
  have i4 := Ψ_comp_right T A A' B
  have hh := (h1.mul h2).mul h3
  intro e he
  have := hh e he
  show e ≤ _
  simp only [dcomp] at *
  omega

/-- The support of `eR` is the partition `eP`. -/
theorem eR_eq (m l : ℕ) (hl : l ≤ m) :
    eR δZ (m + 2) (l + 1) = Finsupp.single ⟨eP m l, admissible_nc.comp (admissible_nc.cup m l hl)
      (admissible_nc.cap m l hl)⟩ 1 := by
  simp only [eR, show 1 ≤ l + 1 ∧ l + 1 ≤ m + 1 from ⟨by omega, by omega⟩, Nat.add_sub_cancel,
    cupR, capR, dif_pos hl, compR_single, nloops_cup m l hl, pow_zero, mul_one]
  rfl

/-- **The crossing.**  A positive crossing `A · 1 + A⁻¹ · e` has reference `1` (its A-smoothing) and offset `1`;
a negative one `A⁻¹ · 1 + A · e` has reference `e` and offset `1`.  This is where the flip lemma enters. -/
theorem HiBd.XR_pos (m l : ℕ) (hl : l ≤ m) :
    HiBd (XR δZ (T 1) (T (-1)) (m + 2) (l + 1)) 1 (idP (m + 2)) := by
  rw [XR, eR_eq m l hl, oneR, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  refine (HiBd.single _ _ fun j k T' B => ?_).add (HiBd.single _ _ fun j k T' B => ?_)
  · intro e he
    have := Finset.mem_Icc.mp (supportedIn_T 1 he)
    show e ≤ _; simp only [did]; omega
  · intro e he
    have := Finset.mem_Icc.mp (supportedIn_T (-1) he)
    have hf := (Ψ_flip m l hl T' B).1
    show e ≤ _; simp only [] at *; omega

theorem HiBd.XR_neg (m l : ℕ) (hl : l ≤ m) :
    HiBd (XR δZ (T (-1)) (T 1) (m + 2) (l + 1)) 1 (eP m l) := by
  rw [XR, eR_eq m l hl, oneR, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  refine (HiBd.single _ _ fun j k T' B => ?_).add (HiBd.single _ _ fun j k T' B => ?_)
  · intro e he
    have := Finset.mem_Icc.mp (supportedIn_T (-1) he)
    have hf := (Ψ_flip m l hl T' B).2
    show e ≤ _; simp only [did] at *; omega
  · intro e he
    have := Finset.mem_Icc.mp (supportedIn_T 1 he)
    show e ≤ 1 + 2 * (Ψ T' (eP m l) B : ℤ) - 2 * (Ψ T' (eP m l) B : ℤ); omega

/-- **Read-out.**  In the trivial context the loop terms vanish: every exponent of every coefficient is at most
the offset. -/
theorem HiBd.upTo {n : ℕ} {X : NCDiag n n →₀ ℤ[T;T⁻¹]} {a : ℤ} {A : Part (Fin n) (Fin n)} (h : HiBd X a A)
    (u : NCDiag n n) : UpTo (X u) a := by
  have := h n n (idP n) (idP n) u
  simp only [Ψ, idP_comp, nloops_idP_left, nloops_idP_right, CharP.cast_eq_zero, mul_zero, add_zero,
    sub_zero] at this
  exact this

/-! ### The mirrored predicate for the lower end -/

/-- Every exponent of `P` is at least `l`. -/
def DownTo (P : ℤ[T;T⁻¹]) (l : ℤ) : Prop := ∀ e ∈ P.coeff.support, l ≤ e

theorem DownTo.mul {P Q : ℤ[T;T⁻¹]} {l1 l2 : ℤ} (hP : DownTo P l1) (hQ : DownTo Q l2) :
    DownTo (P * Q) (l1 + l2) := by
  obtain ⟨h1, hh1⟩ := P.coeff.support.bddAbove
  obtain ⟨h2, hh2⟩ := Q.coeff.support.bddAbove
  have sP : SupportedIn P l1 h1 := fun e he => Finset.mem_Icc.mpr ⟨hP e he, hh1 he⟩
  have sQ : SupportedIn Q l2 h2 := fun e he => Finset.mem_Icc.mpr ⟨hQ e he, hh2 he⟩
  exact fun e he => (Finset.mem_Icc.mp ((sP.mul' sQ) he)).1

theorem downTo_δZ_pow (k : ℕ) : DownTo (δZ ^ k) (-(2 * k)) := fun e he => by
  have := Finset.mem_Icc.mp ((δZ_supportedIn.pow' k) he); linarith

/-- **The sharp lower predicate**, the mirror of `HiBd`: in every two-sided context, every exponent of the
coefficient of `u`, minus twice the loops `u` closes, is at least `-a` minus twice the loops of the reference. -/
def LoBd {n m : ℕ} (X : NCDiag n m →₀ ℤ[T;T⁻¹]) (a : ℤ) (A : Part (Fin n) (Fin m)) : Prop :=
  ∀ (j k : ℕ) (T : Part (Fin m) (Fin k)) (B : Part (Fin j) (Fin n)) (u : NCDiag n m),
    DownTo (X u) (-a - 2 * (Ψ T A B : ℤ) + 2 * (Ψ T u.1 B : ℤ))

theorem LoBd.zero {n m : ℕ} (a : ℤ) (A : Part (Fin n) (Fin m)) : LoBd (0 : NCDiag n m →₀ ℤ[T;T⁻¹]) a A :=
  fun _ _ _ _ _ e he => by simp at he

theorem LoBd.add {n m : ℕ} {X Y : NCDiag n m →₀ ℤ[T;T⁻¹]} {a : ℤ} {A : Part (Fin n) (Fin m)}
    (hX : LoBd X a A) (hY : LoBd Y a A) : LoBd (X + Y) a A := by
  intro j k T B u e he
  rw [Finsupp.add_apply] at he
  by_cases h1 : e ∈ (X u).coeff.support
  · exact hX j k T B u e h1
  · by_cases h2 : e ∈ (Y u).coeff.support
    · exact hY j k T B u e h2
    · exfalso; rw [Finsupp.mem_support_iff] at he; rw [Finsupp.notMem_support_iff] at h1 h2
      exact he (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero])

theorem LoBd.sum {n m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NCDiag n m →₀ ℤ[T;T⁻¹]) {a : ℤ}
    {A : Part (Fin n) (Fin m)} (h : ∀ i ∈ s, LoBd (f i) a A) : LoBd (∑ i ∈ s, f i) a A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LoBd.zero a A
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem LoBd.single {n m : ℕ} (z : NCDiag n m) (r : ℤ[T;T⁻¹]) {a : ℤ} {A : Part (Fin n) (Fin m)}
    (h : ∀ (j k : ℕ) (T : Part (Fin m) (Fin k)) (B : Part (Fin j) (Fin n)),
      DownTo r (-a - 2 * (Ψ T A B : ℤ) + 2 * (Ψ T z.1 B : ℤ))) :
    LoBd (Finsupp.single z r) a A := by
  classical
  intro j k T B u e he
  rw [Finsupp.single_apply] at he
  split_ifs at he with hu
  · subst hu; exact h j k T B e he
  · simp at he

/-- **Stacking**, for the lower predicate. -/
theorem LoBd.compR {n m k : ℕ} {X : NCDiag m k →₀ ℤ[T;T⁻¹]} {Y : NCDiag n m →₀ ℤ[T;T⁻¹]} {a b : ℤ}
    {A : Part (Fin m) (Fin k)} {A' : Part (Fin n) (Fin m)} (hX : LoBd X a A) (hY : LoBd Y b A') :
    LoBd (JonesRec.Recon.compR δZ X Y) (a + b + 2 * (nloops A A' : ℤ)) (comp A A') := by
  have hXY : JonesRec.Recon.compR δZ X Y = ∑ x ∈ X.support, ∑ y ∈ Y.support,
      Finsupp.single (dcomp admissible_nc x y) (X x * Y y * δZ ^ nloops x.1 y.1) := by
    conv_lhs => rw [← Finsupp.sum_single X, ← Finsupp.sum_single Y]
    simp only [Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply, compR_single]
    exact Finset.sum_comm
  rw [hXY]
  refine LoBd.sum _ _ fun x _ => LoBd.sum _ _ fun y _ => LoBd.single _ _ fun j k' T B => ?_
  have h1 := hX j _ T (comp y.1 B) x
  have h2 := hY j _ (comp T A) B y
  have h3 := downTo_δZ_pow (nloops x.1 y.1)
  have i1 := Ψ_comp_left T x.1 y.1 B
  have i2 := Ψ_comp_right T A y.1 B
  have i3 := Ψ_comp_left T A A' B
  have i4 := Ψ_comp_right T A A' B
  have hh := (h1.mul h2).mul h3
  intro e he
  have := hh e he
  show _ ≤ e
  simp only [dcomp] at *
  omega

/-- **The crossing**, for the lower predicate: the reference is the B-smoothing, `e` for a positive crossing and
`1` for a negative one. -/
theorem LoBd.XR_pos (m l : ℕ) (hl : l ≤ m) :
    LoBd (XR δZ (T 1) (T (-1)) (m + 2) (l + 1)) 1 (eP m l) := by
  rw [XR, eR_eq m l hl, oneR, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  refine (LoBd.single _ _ fun j k T' B => ?_).add (LoBd.single _ _ fun j k T' B => ?_)
  · intro e he
    have := Finset.mem_Icc.mp (supportedIn_T 1 he)
    have hf := (Ψ_flip m l hl T' B).2
    show _ ≤ e; simp only [did] at *; omega
  · intro e he
    have := Finset.mem_Icc.mp (supportedIn_T (-1) he)
    show -1 - 2 * (Ψ T' (eP m l) B : ℤ) + 2 * (Ψ T' (eP m l) B : ℤ) ≤ e; omega

theorem LoBd.XR_neg (m l : ℕ) (hl : l ≤ m) :
    LoBd (XR δZ (T (-1)) (T 1) (m + 2) (l + 1)) 1 (idP (m + 2)) := by
  rw [XR, eR_eq m l hl, oneR, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  refine (LoBd.single _ _ fun j k T' B => ?_).add (LoBd.single _ _ fun j k T' B => ?_)
  · intro e he
    have := Finset.mem_Icc.mp (supportedIn_T (-1) he)
    show _ ≤ e; simp only [did]; omega
  · intro e he
    have := Finset.mem_Icc.mp (supportedIn_T 1 he)
    have hf := (Ψ_flip m l hl T' B).1
    show _ ≤ e; simp only [] at *; omega

/-- **Read-out**, for the lower predicate: every exponent of every coefficient is at least `-a`. -/
theorem LoBd.downTo {n : ℕ} {X : NCDiag n n →₀ ℤ[T;T⁻¹]} {a : ℤ} {A : Part (Fin n) (Fin n)} (h : LoBd X a A)
    (u : NCDiag n n) : DownTo (X u) (-a) := by
  have := h n n (idP n) (idP n) u
  simp only [Ψ, idP_comp, nloops_idP_left, nloops_idP_right, CharP.cast_eq_zero, mul_zero, add_zero,
    sub_zero] at this
  exact this

end Sharp

open LaurentPolynomial

/-! ### Adding a strand -/

section Wr
variable {R : Type*} [CommRing R] (d : R)

/-- Adding a strand on the right commutes with stacking, over any commutative ring. -/
theorem wrR_compR {n m k : ℕ} (X : NCDiag m k →₀ R) (Y : NCDiag n m →₀ R) :
    wrR (JonesRec.Recon.compR d X Y) = JonesRec.Recon.compR d (wrR X) (wrR Y) := by
  induction X using Finsupp.induction_linear with
  | zero => simp [wrR]
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, wrR, Finsupp.mapDomain_add] at *; rw [hX, hX']
  | single x a =>
    induction Y using Finsupp.induction_linear with
    | zero => simp [wrR]
    | add Y Y' hY hY' => simp only [map_add, wrR, Finsupp.mapDomain_add] at *; rw [hY, hY']
    | single y b =>
      simp only [wrR, compR_single, Finsupp.mapDomain_single]
      have e : dwr admissible_nc (dcomp admissible_nc x y) = dcomp admissible_nc (dwr admissible_nc x)
          (dwr admissible_nc y) := Subtype.ext (wrP_comp x.1 y.1).symm
      rw [e]
      simp only [dwr, nloops_wrP]

theorem wrR_smul {n m : ℕ} (r : R) (X : NCDiag n m →₀ R) : wrR (r • X) = r • wrR X :=
  Finsupp.mapDomain_smul r X

theorem wrR_add {n m : ℕ} (X Y : NCDiag n m →₀ R) : wrR (X + Y) = wrR X + wrR Y :=
  Finsupp.mapDomain_add

theorem wrR_oneR (n : ℕ) : wrR (oneR n : NCDiag n n →₀ R) = oneR (n + 1) := by
  simp only [wrR, oneR, Finsupp.mapDomain_single]
  congr 1
  exact Subtype.ext (wrP_idP n)

theorem wrR_cupR (n i : ℕ) (hi : i ≤ n) : wrR (cupR n i : NCDiag n (n + 2) →₀ R) = cupR (n + 1) i := by
  simp only [wrR, cupR, dif_pos hi, dif_pos (show i ≤ n + 1 by omega), Finsupp.mapDomain_single]
  congr 1
  exact Subtype.ext (wrP_cupP n i hi)

theorem wrR_capR (n i : ℕ) (hi : i ≤ n) : wrR (capR n i : NCDiag (n + 2) n →₀ R) = capR (n + 1) i := by
  simp only [wrR, capR, dif_pos hi, dif_pos (show i ≤ n + 1 by omega), Finsupp.mapDomain_single]
  congr 1
  exact Subtype.ext (wrP_capP n i hi)

end Wr

theorem wrP_eP (m l : ℕ) (hl : l ≤ m) : wrP (eP m l) = eP (m + 1) l := by
  rw [eP, eP, ← wrP_comp, wrP_cupP m l hl, wrP_capP m l hl]

theorem wrR_eR (m l : ℕ) (hl : l ≤ m) : wrR (eR δZ (m + 2) (l + 1)) = eR δZ (m + 1 + 2) (l + 1) := by
  rw [eR_eq m l hl, eR_eq (m + 1) l (by omega), wrR, Finsupp.mapDomain_single]
  congr 1
  exact Subtype.ext (wrP_eP m l hl)

theorem wrR_XR (b b' : ℤ[T;T⁻¹]) (m l : ℕ) (hl : l ≤ m) :
    wrR (XR δZ b b' (m + 2) (l + 1)) = XR δZ b b' (m + 1 + 2) (l + 1) := by
  rw [XR, XR, wrR_add, wrR_smul, wrR_smul, wrR_oneR, wrR_eR m l hl]

/-! ### The class `Good`

`HiBd` alone is not stable under adding a strand: in a context `T ∘ wrP u ∘ B` the new strand joins `T` to `B`
outside `u`.  So we do not track `HiBd` directly through `wrR`.  Instead `Good dir` is the class of diagram sums built
from the generators (identity, cups, caps, the two crossings) by stacking, with their offsets and references.  The
flag `dir` selects the reference of a crossing: its A-smoothing for the upper end (`dir = true`), its B-smoothing for
the lower end (`dir = false`).  `Good dir` is closed under `wrR`, because `wrR` of a generator is a generator and
`wrR` commutes with stacking (`Good.wrR`), and every member satisfies `HiBd` (`Good.hiBd`, for `dir = true`) or
`LoBd` (`Good.loBd`, for `dir = false`).  So every `wr`-iterate of a member satisfies the predicate. -/

/-- The coefficient `A` (for `pos`) or `A⁻¹`. -/
noncomputable def sgnT (pos : Bool) : ℤ[T;T⁻¹] := if pos then T 1 else T (-1)

/-- Diagram sums built from generators by stacking, with an offset and a reference partition.  The crossing
`sgnT pos · 1 + sgnT (!pos) · e` has reference `1` when `pos = dir` and `e` otherwise. -/
inductive Good (dir : Bool) : {n m : ℕ} → (NCDiag n m →₀ ℤ[T;T⁻¹]) → ℤ → Part (Fin n) (Fin m) → Prop
  | one (n : ℕ) : Good dir (oneR n) 0 (idP n)
  | cup (n i : ℕ) (hi : i ≤ n) : Good dir (cupR n i) 0 (cupP n i)
  | cap (n i : ℕ) (hi : i ≤ n) : Good dir (capR n i) 0 (capP n i)
  | cross (pos : Bool) (m l : ℕ) (hl : l ≤ m) :
      Good dir (XR δZ (sgnT pos) (sgnT !pos) (m + 2) (l + 1)) 1 (if pos = dir then idP (m + 2) else eP m l)
  | stack {n m k : ℕ} {X : NCDiag m k →₀ ℤ[T;T⁻¹]} {Y : NCDiag n m →₀ ℤ[T;T⁻¹]} {a b : ℤ}
      {A : Part (Fin m) (Fin k)} {A' : Part (Fin n) (Fin m)} :
      Good dir X a A → Good dir Y b A' →
        Good dir (JonesRec.Recon.compR δZ X Y) (a + b + 2 * (nloops A A' : ℤ)) (JonesRec.TLC.Match.comp A A')

theorem Good.congr {dir : Bool} {n m : ℕ} {X : NCDiag n m →₀ ℤ[T;T⁻¹]} {a a' : ℤ} {A A' : Part (Fin n) (Fin m)}
    (h : Good dir X a A) (ha : a = a') (hA : A = A') : Good dir X a' A' := ha ▸ hA ▸ h

theorem upTo_one : UpTo (1 : ℤ[T;T⁻¹]) 0 := fun e he => by
  have := Finset.mem_Icc.mp (supportedIn_one he); push_cast at this; omega

theorem downTo_one : DownTo (1 : ℤ[T;T⁻¹]) 0 := fun e he => by
  have := Finset.mem_Icc.mp (supportedIn_one he); push_cast at this; omega

/-- Every member of `Good true` satisfies the sharp upper predicate. -/
theorem Good.hiBd {n m : ℕ} {X : NCDiag n m →₀ ℤ[T;T⁻¹]} {a : ℤ} {A : Part (Fin n) (Fin m)}
    (h : Good true X a A) : HiBd X a A := by
  induction h with
  | one n =>
    exact HiBd.single _ _ fun j k T' B => by simpa [did] using upTo_one
  | cup n i hi =>
    rw [cupR, dif_pos hi]
    exact HiBd.single _ _ fun j k T' B => by simpa using upTo_one
  | cap n i hi =>
    rw [capR, dif_pos hi]
    exact HiBd.single _ _ fun j k T' B => by simpa using upTo_one
  | cross pos m l hl =>
    cases pos
    · simpa [sgnT] using HiBd.XR_neg m l hl
    · simpa [sgnT] using HiBd.XR_pos m l hl
  | stack _ _ hX hY => exact hX.compR hY

/-- Every member of `Good false` satisfies the sharp lower predicate. -/
theorem Good.loBd {n m : ℕ} {X : NCDiag n m →₀ ℤ[T;T⁻¹]} {a : ℤ} {A : Part (Fin n) (Fin m)}
    (h : Good false X a A) : LoBd X a A := by
  induction h with
  | one n =>
    exact LoBd.single _ _ fun j k T' B => by simpa [did] using downTo_one
  | cup n i hi =>
    rw [cupR, dif_pos hi]
    exact LoBd.single _ _ fun j k T' B => by simpa using downTo_one
  | cap n i hi =>
    rw [capR, dif_pos hi]
    exact LoBd.single _ _ fun j k T' B => by simpa using downTo_one
  | cross pos m l hl =>
    cases pos
    · simpa [sgnT] using LoBd.XR_neg m l hl
    · simpa [sgnT] using LoBd.XR_pos m l hl
  | stack _ _ hX hY => exact hX.compR hY

/-- **Adding a strand.**  `Good dir` is closed under `wrR`, with the same offset and the reference `wrP A`. -/
theorem Good.wrR {dir : Bool} {n m : ℕ} {X : NCDiag n m →₀ ℤ[T;T⁻¹]} {a : ℤ} {A : Part (Fin n) (Fin m)}
    (h : Good dir X a A) : Good dir (JonesRec.Recon.wrR X) a (wrP A) := by
  induction h with
  | one n => rw [wrR_oneR, wrP_idP]; exact Good.one _
  | cup n i hi => rw [wrR_cupR n i hi, wrP_cupP n i hi]; exact Good.cup _ _ (by omega)
  | cap n i hi => rw [wrR_capR n i hi, wrP_capP n i hi]; exact Good.cap _ _ (by omega)
  | cross pos m l hl =>
    rw [wrR_XR _ _ m l hl]
    refine (Good.cross pos (m + 1) l (by omega)).congr rfl ?_
    split_ifs
    · exact (wrP_idP _).symm
    · exact (wrP_eP m l hl).symm
  | stack _ _ hX hY =>
    rw [wrR_compR, ← wrP_comp, ← nloops_wrP]; exact hX.stack hY

/-! ### Closing strands: `pcR`, `pcIterR`, `cutR` -/

/-- The reference after closing the last strand: `cap ∘ wrP A ∘ cup`. -/
@[implicit_reducible] noncomputable def pcP {m : ℕ} (A : Part (Fin (m + 1)) (Fin (m + 1))) : Part (Fin m) (Fin m) :=
  JonesRec.TLC.Match.comp (capP m m) (JonesRec.TLC.Match.comp (wrP A) (cupP m m))

/-- The loops closed by the reference when closing the last strand. -/
noncomputable def pcL {m : ℕ} (A : Part (Fin (m + 1)) (Fin (m + 1))) : ℕ :=
  nloops (wrP A) (cupP m m) + nloops (capP m m) (JonesRec.TLC.Match.comp (wrP A) (cupP m m))

theorem Good.pcR {dir : Bool} {m : ℕ} {Z : NCDiag (m + 1) (m + 1) →₀ ℤ[T;T⁻¹]} {a : ℤ}
    {A : Part (Fin (m + 1)) (Fin (m + 1))} (h : Good dir Z a A) :
    Good dir (JonesRec.Recon.pcR δZ Z) (a + 2 * (pcL A : ℤ)) (pcP A) :=
  ((Good.cap m m le_rfl).stack (h.wrR.stack (Good.cup m m le_rfl))).congr (by rw [pcL]; push_cast; ring) rfl

/-- The reference after closing the last `k` strands. -/
@[implicit_reducible] noncomputable def pcIterP {m : ℕ} :
    ∀ k, Part (Fin (m + k)) (Fin (m + k)) → Part (Fin m) (Fin m)
  | 0, A => A
  | k + 1, A => pcIterP k (pcP A)

/-- The loops closed by the reference when closing the last `k` strands. -/
noncomputable def pcIterL {m : ℕ} : ∀ k, Part (Fin (m + k)) (Fin (m + k)) → ℕ
  | 0, _ => 0
  | k + 1, A => pcL A + pcIterL k (pcP A)

theorem Good.pcIterR {dir : Bool} {m : ℕ} : ∀ (k : ℕ) {Z : NCDiag (m + k) (m + k) →₀ ℤ[T;T⁻¹]} {a : ℤ}
    {A : Part (Fin (m + k)) (Fin (m + k))}, Good dir Z a A →
      Good dir (JonesRec.Recon.pcIterR δZ k Z) (a + 2 * (pcIterL k A : ℤ)) (pcIterP k A)
  | 0, Z, a, A, h => h.congr (by simp [pcIterL]) rfl
  | k + 1, Z, a, A, h =>
    (Good.pcIterR k h.pcR).congr (by rw [pcIterL]; push_cast; ring) rfl

/-- The reference of the cut: close the last `2n` of `3n` strands. -/
@[implicit_reducible] noncomputable def cutP (n : ℕ) (A : Part (Fin (n + n + n)) (Fin (n + n + n))) :
    Part (Fin n) (Fin n) :=
  pcIterP (m := n) n (pcIterP (m := n + n) n A)

/-- The loops closed by the reference in the cut. -/
noncomputable def cutL (n : ℕ) (A : Part (Fin (n + n + n)) (Fin (n + n + n))) : ℕ :=
  pcIterL (m := n + n) n A + pcIterL (m := n) n (pcIterP (m := n + n) n A)

/-- **The cut.**  Closing the last `2n` strands keeps `Good`, adding twice the loops the reference closes. -/
theorem Good.cutR {dir : Bool} (n : ℕ) {C : NCDiag (n + n + n) (n + n + n) →₀ ℤ[T;T⁻¹]} {a : ℤ}
    {A : Part (Fin (n + n + n)) (Fin (n + n + n))} (h : Good dir C a A) :
    Good dir (JonesRec.Recon.cutR δZ n C) (a + 2 * (cutL n A : ℤ)) (cutP n A) :=
  (Good.pcIterR n (Good.pcIterR n h)).congr (by rw [cutL]; push_cast; ring) rfl

/-- **Read-out, upper end.**  After the cut, every exponent of every coefficient is at most the offset. -/
theorem Good.upTo_cutR (n : ℕ) {C : NCDiag (n + n + n) (n + n + n) →₀ ℤ[T;T⁻¹]} {a : ℤ}
    {A : Part (Fin (n + n + n)) (Fin (n + n + n))} (h : Good true C a A) (u : NCDiag n n) :
    UpTo ((JonesRec.Recon.cutR δZ n C) u) (a + 2 * (cutL n A : ℤ)) :=
  (h.cutR n).hiBd.upTo u

/-- **Read-out, lower end.**  After the cut, every exponent of every coefficient is at least minus the offset. -/
theorem Good.downTo_cutR (n : ℕ) {C : NCDiag (n + n + n) (n + n + n) →₀ ℤ[T;T⁻¹]} {a : ℤ}
    {A : Part (Fin (n + n + n)) (Fin (n + n + n))} (h : Good false C a A) (u : NCDiag n n) :
    DownTo ((JonesRec.Recon.cutR δZ n C) u) (-(a + 2 * (cutL n A : ℤ))) :=
  (h.cutR n).loBd.downTo u

/-! ### The cabled braid and its references -/

/-- The `e`-reference at position `i` of `N` strands: `eP` in range, the identity otherwise. -/
@[implicit_reducible] noncomputable def eRef : (N i : ℕ) → Part (Fin N) (Fin N)
  | 0, _ => idP 0
  | 1, _ => idP 1
  | _ + 2, 0 => idP _
  | m + 2, l + 1 => if l ≤ m then eP m l else idP _

/-- The reference of one elementary crossing: `1` when `pos = dir`, `e_i` otherwise.  For `dir = true` this is the
A-smoothing, for `dir = false` the B-smoothing. -/
@[implicit_reducible] noncomputable def xRef (dir pos : Bool) (N i : ℕ) : Part (Fin N) (Fin N) :=
  if pos = dir then idP N else eRef N i

/-- An elementary crossing in range is `Good` with offset `1`. -/
theorem Good.XR (dir pos : Bool) {N i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ N) :
    Good dir (XR δZ (sgnT pos) (sgnT !pos) N i) 1 (xRef dir pos N i) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  refine (Good.cross pos m l (by omega)).congr rfl ?_
  simp [xRef, eRef, show l ≤ m by omega]

/-- The reference of `sOverR`: the references of its crossings, stacked. -/
@[implicit_reducible] noncomputable def sOverRef (dir pos : Bool) (N k : ℕ) : ℕ → Part (Fin N) (Fin N)
  | 0 => idP N
  | c + 1 => JonesRec.TLC.Match.comp (xRef dir pos N (k + c + 1)) (sOverRef dir pos N k c)

/-- The loops closed while stacking the reference of `sOverR`. -/
noncomputable def sOverL (dir pos : Bool) (N k : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => nloops (xRef dir pos N (k + c + 1)) (sOverRef dir pos N k c) + sOverL dir pos N k c

theorem Good.sOverR (dir pos : Bool) (N k : ℕ) : ∀ c, k + c + 1 ≤ N →
    Good dir (JonesRec.Recon.sOverR δZ (sgnT pos) (sgnT !pos) N k c) (c + 2 * (sOverL dir pos N k c : ℤ))
      (sOverRef dir pos N k c)
  | 0, _ => (Good.one N).congr (by simp [sOverL]) rfl
  | c + 1, h =>
    ((Good.XR dir pos (by omega) (by omega)).stack (Good.sOverR dir pos N k c (by omega))).congr
      (by rw [sOverL]; push_cast; ring) rfl

/-- The reference of `XabR`. -/
@[implicit_reducible] noncomputable def XabRef (dir pos : Bool) (N k c : ℕ) : ℕ → Part (Fin N) (Fin N)
  | 0 => idP N
  | a + 1 => JonesRec.TLC.Match.comp (XabRef dir pos N k c a) (sOverRef dir pos N (k + a) c)

/-- The loops closed while stacking the reference of `XabR`. -/
noncomputable def XabL (dir pos : Bool) (N k c : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => XabL dir pos N k c a + sOverL dir pos N (k + a) c +
      nloops (XabRef dir pos N k c a) (sOverRef dir pos N (k + a) c)

theorem Good.XabR (dir pos : Bool) (N k c : ℕ) : ∀ a, k + a + c ≤ N →
    Good dir (JonesRec.Recon.XabR δZ (sgnT pos) (sgnT !pos) N k a c) (a * c + 2 * (XabL dir pos N k c a : ℤ))
      (XabRef dir pos N k c a)
  | 0, _ => (Good.one N).congr (by simp [XabL]) rfl
  | a + 1, h =>
    ((Good.XabR dir pos N k c a (by omega)).stack (Good.sOverR dir pos N (k + a) c (by omega))).congr
      (by rw [XabL]; push_cast; ring) rfl

/-- The reference of the `n`-cabled crossing of the letter `l`. -/
@[implicit_reducible] noncomputable def crossRef (dir : Bool) (n : ℕ) (l : ℤ) :
    Part (Fin (n + n + n)) (Fin (n + n + n)) :=
  XabRef dir (decide (0 < l)) (n + n + n) (if l.natAbs = 2 then n else 0) n n

/-- The loops closed inside the reference of the `n`-cabled crossing of `l`. -/
noncomputable def crossL (dir : Bool) (n : ℕ) (l : ℤ) : ℕ :=
  XabL dir (decide (0 < l)) (n + n + n) (if l.natAbs = 2 then n else 0) n n

theorem val_sign_unitT (l : ℤ) :
    ((if 0 < l then unitT else unitT⁻¹ : (LaurentPolynomial ℤ)ˣ) : ℤ[T;T⁻¹]) = sgnT (decide (0 < l)) := by
  by_cases h : 0 < l
  · simp [h, sgnT, unitT, IsUnit.unit_spec]
  · simp [h, sgnT, val_unitT_inv]

theorem val_sign_unitT' (l : ℤ) :
    ((if 0 < l then unitT⁻¹ else unitT : (LaurentPolynomial ℤ)ˣ) : ℤ[T;T⁻¹]) = sgnT !(decide (0 < l)) := by
  by_cases h : 0 < l
  · simp [h, sgnT, val_unitT_inv]
  · simp [h, sgnT, unitT, IsUnit.unit_spec]

theorem Good.crossR (dir : Bool) (n : ℕ) (l : ℤ) :
    Good dir (JonesRec.Recon.crossR δZ unitT n l) (n * n + 2 * (crossL dir n l : ℤ)) (crossRef dir n l) := by
  rw [JonesRec.Recon.crossR, val_sign_unitT, val_sign_unitT', crossL, crossRef]
  exact (Good.XabR _ _ _ _ n n (by split_ifs <;> omega)).congr (by ring) rfl

/-- The reference of the cabled braid `cableR δZ unitT n w`. -/
@[implicit_reducible] noncomputable def cableRef (dir : Bool) (n : ℕ) :
    List ℤ → Part (Fin (n + n + n)) (Fin (n + n + n))
  | [] => idP _
  | l :: w => JonesRec.TLC.Match.comp (cableRef dir n w) (crossRef dir n l)

/-- The loops closed while stacking the reference of the cabled braid. -/
noncomputable def cableL (dir : Bool) (n : ℕ) : List ℤ → ℕ
  | [] => 0
  | l :: w => cableL dir n w + crossL dir n l + nloops (cableRef dir n w) (crossRef dir n l)

/-- **The cabled braid** is `Good`, with offset `|w|·n²` plus twice the loops of its reference. -/
theorem Good.cableR (dir : Bool) (n : ℕ) : ∀ w : List ℤ,
    Good dir (JonesRec.Recon.cableR δZ unitT n w) ((w.length : ℤ) * n ^ 2 + 2 * (cableL dir n w : ℤ))
      (cableRef dir n w)
  | [] => (Good.one _).congr (by simp [cableL]) rfl
  | l :: w => ((Good.cableR dir n w).stack (Good.crossR dir n l)).congr
      (by rw [cableL, List.length_cons]; push_cast; ring) rfl

/-! ### Le's band for `jonesPoly`, with the loop totals `LA`, `LB` -/

/-- The loop total of the all-A reference of `cutR δZ n (cableR δZ unitT n w)`: the loops closed while stacking
the crossings' A-smoothings, plus those closed by the cut. -/
noncomputable def LA (w : List ℤ) (n : ℕ) : ℕ := cableL true n w + cutL n (cableRef true n w)

/-- The loop total of the all-B reference of `cutR δZ n (cableR δZ unitT n w)`. -/
noncomputable def LB (w : List ℤ) (n : ℕ) : ℕ := cableL false n w + cutL n (cableRef false n w)

/-- The reference diagram of the cabled braid: the all-A smoothing (`dir = true`) or the all-B smoothing
(`dir = false`) of its `|w|·n²` elementary crossings, stacked. -/
@[implicit_reducible] noncomputable def refCable (dir : Bool) (n : ℕ) (w : List ℤ) :
    Part (Fin (n + n + n)) (Fin (n + n + n)) :=
  cableRef dir n w

/-- The reference diagram of `cutR δZ n (cableR δZ unitT n w)`: the cut of `refCable`. -/
@[implicit_reducible] noncomputable def refCut (dir : Bool) (n : ℕ) (w : List ℤ) : Part (Fin n) (Fin n) :=
  cutP n (refCable dir n w)

theorem LA_eq_loops (w : List ℤ) (n : ℕ) : LA w n = cableL true n w + cutL n (refCable true n w) := rfl

theorem LB_eq_loops (w : List ℤ) (n : ℕ) : LB w n = cableL false n w + cutL n (refCable false n w) := rfl

/-- **The whole diagram before the frame** is `Good`, with offset `|w|·n² + 2·LA w n` and reference `refCut true`
(for `dir = true`), resp. offset `|w|·n² + 2·LB w n` and reference `refCut false` (for `dir = false`). -/
theorem Good.cutCable (dir : Bool) (n : ℕ) (w : List ℤ) :
    Good dir (JonesRec.Recon.cutR δZ n (JonesRec.Recon.cableR δZ unitT n w))
      ((w.length : ℤ) * n ^ 2 + 2 * ((if dir then LA w n else LB w n : ℕ) : ℤ)) (refCut dir n w) :=
  ((Good.cableR dir n w).cutR n).congr (by cases dir <;> simp [LA, LB] <;> ring) rfl

/-! ### The references of crossings whose sign matches `dir`

A crossing whose sign equals `dir` (a positive letter for the all-A reference, a negative one for the all-B
reference) has reference `1`, and stacking identities closes no loop.  So such letters contribute nothing to the
references and loop totals of the cabled braid. -/

theorem xRef_self (dir : Bool) (N i : ℕ) : xRef dir dir N i = idP N := by simp [xRef]

theorem sOverRef_self (dir : Bool) (N k : ℕ) : ∀ c, sOverRef dir dir N k c = idP N
  | 0 => rfl
  | c + 1 => by rw [sOverRef, xRef_self, sOverRef_self dir N k c, idP_comp]

theorem sOverL_self (dir : Bool) (N k : ℕ) : ∀ c, sOverL dir dir N k c = 0
  | 0 => rfl
  | c + 1 => by rw [sOverL, xRef_self, sOverRef_self, nloops_idP_left, sOverL_self dir N k c]

theorem XabRef_self (dir : Bool) (N k c : ℕ) : ∀ a, XabRef dir dir N k c a = idP N
  | 0 => rfl
  | a + 1 => by rw [XabRef, XabRef_self dir N k c a, sOverRef_self, idP_comp]

theorem XabL_self (dir : Bool) (N k c : ℕ) : ∀ a, XabL dir dir N k c a = 0
  | 0 => rfl
  | a + 1 => by rw [XabL, XabL_self dir N k c a, sOverL_self, XabRef_self, sOverRef_self, nloops_idP_left]

/-- The cabled crossing of a letter whose sign is `dir` has reference `1`. -/
theorem crossRef_self {dir : Bool} (n : ℕ) {l : ℤ} (h : decide (0 < l) = dir) : crossRef dir n l = idP _ := by
  rw [crossRef, h, XabRef_self]

/-- The cabled crossing of a letter whose sign is `dir` closes no loop in its reference. -/
theorem crossL_self {dir : Bool} (n : ℕ) {l : ℤ} (h : decide (0 < l) = dir) : crossL dir n l = 0 := by
  rw [crossL, h, XabL_self]

/-- For a word all of whose letters have sign `dir`, the reference of the cabled braid is `1`. -/
theorem cableRef_self {dir : Bool} (n : ℕ) :
    ∀ w : List ℤ, (∀ l ∈ w, decide (0 < l) = dir) → cableRef dir n w = idP _
  | [], _ => rfl
  | l :: w, h => by
    rw [cableRef, cableRef_self n w fun l' hl' => h l' (List.mem_cons_of_mem _ hl'),
      crossRef_self n (h l List.mem_cons_self), idP_comp]

/-- For a word all of whose letters have sign `dir`, stacking the reference of the cabled braid closes no loop. -/
theorem cableL_self {dir : Bool} (n : ℕ) :
    ∀ w : List ℤ, (∀ l ∈ w, decide (0 < l) = dir) → cableL dir n w = 0
  | [], _ => rfl
  | l :: w, h => by
    have hw : ∀ l' ∈ w, decide (0 < l') = dir := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    rw [cableL, cableL_self n w hw, crossL_self n (h l List.mem_cons_self), cableRef_self n w hw,
      nloops_idP_left]

/-- For a positive word, `LA w n` is the number of loops the cut closes on `n + n + n` parallel strands. -/
theorem LA_of_pos (n : ℕ) (w : List ℤ) (hw : ∀ l ∈ w, 0 < l) : LA w n = cutL n (idP _) := by
  have h : ∀ l ∈ w, decide (0 < l) = true := fun l hl => decide_eq_true (hw l hl)
  rw [LA, cableL_self n w h, cableRef_self n w h, zero_add]

/-- For a negative word (no positive letter), `LB w n` is the number of loops the cut closes on `n + n + n`
parallel strands. -/
theorem LB_of_nonpos (n : ℕ) (w : List ℤ) (hw : ∀ l ∈ w, l ≤ 0) : LB w n = cutL n (idP _) := by
  have h : ∀ l ∈ w, decide (0 < l) = false := fun l hl => decide_eq_false (not_lt.mpr (hw l hl))
  rw [LB, cableL_self n w h, cableRef_self n w h, zero_add]

theorem frame_supportedIn (w : List ℤ) (n : ℕ) : ∃ ε : ℤ,
    (↑(frameZ n w) : ℤ[T;T⁻¹]) = C ε * T (-(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) ∧
    UpTo (C ε * T (-(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) : ℤ[T;T⁻¹])
      (-(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) ∧
    DownTo (C ε * T (-(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) : ℤ[T;T⁻¹])
      (-(Engine.writhe w) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
  obtain ⟨ε, -, hε⟩ := frameZ_eq n w
  refine ⟨ε, hε, fun e he => ?_, fun e he => ?_⟩
  · rw [Finset.mem_singleton.mp (support_C_mul_T ε _ he)]
  · rw [Finset.mem_singleton.mp (support_C_mul_T ε _ he)]

/-- **Upper end of Le's band.**  Every exponent of `jonesPoly w n` is at most
`|w|·n² + 2·LA w n − writhe(w)·(n² + 2n)`.  This holds for every word. -/
theorem jonesPoly_upTo_LA (w : List ℤ) (n : ℕ) :
    UpTo (jonesPoly w n) ((w.length : ℤ) * n ^ 2 + 2 * (LA w n : ℤ) - Engine.writhe w * (n ^ 2 + 2 * n)) := by
  obtain ⟨ε, hε, hf, -⟩ := frame_supportedIn w n
  rw [jonesPoly, hε]
  have hc := (Good.cableR true n w).upTo_cutR n (did admissible_nc n)
  intro e he
  have := (hf.mul hc) e he
  rw [LA]; push_cast at this ⊢; linarith

/-- **Lower end of Le's band.**  Every exponent of `jonesPoly w n` is at least
`−|w|·n² − 2·LB w n − writhe(w)·(n² + 2n)`.  This holds for every word. -/
theorem jonesPoly_downTo_LB (w : List ℤ) (n : ℕ) :
    DownTo (jonesPoly w n) (-((w.length : ℤ) * n ^ 2) - 2 * (LB w n : ℤ) - Engine.writhe w * (n ^ 2 + 2 * n)) := by
  obtain ⟨ε, hε, -, hf⟩ := frame_supportedIn w n
  rw [jonesPoly, hε]
  have hc := (Good.cableR false n w).downTo_cutR n (did admissible_nc n)
  intro e he
  have := (hf.mul hc) e he
  rw [LB]; push_cast at this ⊢; linarith

/-- **Le's band with its position, layer (L-a).**  `jonesPoly w n` is supported in
`[−|w|n² − 2·LB w n − wr·(n²+2n), |w|n² + 2·LA w n − wr·(n²+2n)]`, `wr = writhe w`, for every word. -/
theorem jonesPoly_supportedIn_LA (w : List ℤ) (n : ℕ) :
    SupportedIn (jonesPoly w n)
      (-((w.length : ℤ) * n ^ 2) - 2 * (LB w n : ℤ) - Engine.writhe w * (n ^ 2 + 2 * n))
      ((w.length : ℤ) * n ^ 2 + 2 * (LA w n : ℤ) - Engine.writhe w * (n ^ 2 + 2 * n)) := fun e he =>
  Finset.mem_Icc.mpr ⟨jonesPoly_downTo_LB w n e he, jonesPoly_upTo_LA w n e he⟩

end JonesRec.Recon

#print axioms JonesRec.Recon.HiBd.compR
#print axioms JonesRec.Recon.HiBd.XR_pos
#print axioms JonesRec.Recon.HiBd.XR_neg
#print axioms JonesRec.Recon.HiBd.upTo
#print axioms JonesRec.Recon.Ψ_flip
#print axioms JonesRec.Recon.wrR_compR
#print axioms JonesRec.Recon.Good.hiBd
#print axioms JonesRec.Recon.Good.wrR
#print axioms JonesRec.Recon.Good.pcIterR
#print axioms JonesRec.Recon.Good.cutR
#print axioms JonesRec.Recon.Good.upTo_cutR
#print axioms JonesRec.Recon.Good.loBd
#print axioms JonesRec.Recon.Good.downTo_cutR
#print axioms JonesRec.Recon.Good.cableR
#print axioms JonesRec.Recon.LoBd.compR
#print axioms JonesRec.Recon.Good.cutCable
#print axioms JonesRec.Recon.cableL_self
#print axioms JonesRec.Recon.LA_of_pos
#print axioms JonesRec.Recon.LB_of_nonpos
#print axioms JonesRec.Recon.jonesPoly_upTo_LA
#print axioms JonesRec.Recon.jonesPoly_downTo_LB
#print axioms JonesRec.Recon.jonesPoly_supportedIn_LA
