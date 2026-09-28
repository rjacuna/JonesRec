import JonesRec.TL.Match.Part

/-!
# The matchings model, III: the generators and their local formulas

On `Fin` boundaries, `idP n`, `cupP n i : Part (Fin n) (Fin (n + 2))` and `capP n i` are kernels of ℕ-labellings
(labels are positions; a cup or cap is labelled by its left end), with the conventions of `Cat.lean`: the cup at
`i` has its ends at top positions `i, i + 1`, the cap at `i` joins bottom positions `i, i + 1`.

Every formula below says "a known setoid, pulled back along an explicit collapse", so that each relation of
`Cat.lean` is later a comparison of two labellings:

* **cap on top** (`comp_cap`): join the two capped points and forget them; its loop count is `0` or `1` according
  as the joined class reaches the outer boundary (`nloops_cap_of_reach`, `nloops_cap_of_not_reach`);
* **cup on top** (`comp_cup`): add one fresh point (`addPt`) and send both cup ends to it; never a loop
  (`nloops_cup`), and by the mirror never a loop for a cap underneath (`nloops_capB`);
* the **identity** laws (`idP_comp`, `comp_idP`, no loops);
* **a strand on the right**, `wrP p := (addPt p).comap (wrπ n m)` (both last points go to the fresh point):
  it commutes with stacking (`wrP_comp`, `nloops_wrP`), sends generators to generators and adds one closure
  component (`ncl_wrP`).

The zigzag `zig_comp` is also proved by a kernel certificate (`glue_eq_ker`), the pattern of the first probe.
-/

namespace JonesRec
namespace TLC
namespace Match

open Function

/-! ### Diagrams on `Fin` -/

/-- Labels are positions: the identity. -/
def idL (n : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (fun j => j) (fun j => j)
/-- A cup at position `i`: labels are top positions, the cup labelled `i`. -/
def cupL (n i : ℕ) : Fin n ⊕ Fin (n + 2) → ℕ :=
  Sum.elim (fun j => if (j : ℕ) < i then j else j + 2) (fun j => if (j : ℕ) < i then j else if (j : ℕ) < i + 2 then i else j)
/-- A cap joining positions `i, i + 1`: labels are bottom positions, the cap labelled `i`. -/
def capL (n i : ℕ) : Fin (n + 2) ⊕ Fin n → ℕ :=
  Sum.elim (fun j => if (j : ℕ) < i then j else if (j : ℕ) < i + 2 then i else j) (fun j => if (j : ℕ) < i then j else j + 2)

def idP (n : ℕ) : Part (Fin n) (Fin n) := Setoid.ker (idL n)
def cupP (n i : ℕ) : Part (Fin n) (Fin (n + 2)) := Setoid.ker (cupL n i)
def capP (n i : ℕ) : Part (Fin (n + 2)) (Fin n) := Setoid.ker (capL n i)

/-! ### The zigzag by a kernel certificate: the zigzag `cap (n + 1) i ∘ cup (n + 1) (i + 1) = id (n + 1)`, no loop -/

section zig
variable (n i : ℕ)

/-- The labelling of the three layers `Fin (n+1) ⊕ Fin (n+3) ⊕ Fin (n+1)`: final strand positions. -/
def zigMid (p : ℕ) : ℕ := if p < i then p else if p < i + 3 then i else p - 2
def zigH : Fin (n + 1) ⊕ Fin (n + 3) ⊕ Fin (n + 1) → ℕ :=
  Sum.elim (fun j => j) (Sum.elim (fun p => zigMid i p) (fun j => j))

abbrev zigG := glue (capP (n + 1) i) (cupP (n + 1) (i + 1))

theorem zig_glue (hi : i ≤ n) : zigG n i = Setoid.ker (zigH n i) := by
  refine glue_eq_ker _ _ _ (zigMid i) (zigMid i) ?_ ?_
    (fun l => if hl : l < n + 1 then Sum.inl ⟨l, hl⟩ else Sum.inl ⟨0, by omega⟩) ?_
  · funext v; rcases v with ⟨j, hj⟩ | ⟨p, hp⟩ <;>
      simp only [comp_apply, zigH, e01, cupL, zigMid, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> omega
  · funext v; rcases v with ⟨p, hp⟩ | ⟨j, hj⟩ <;>
      simp only [comp_apply, zigH, e12, capL, zigMid, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> omega
  · -- connectivity: every point reaches the bottom point of its label
    have yb : ∀ (p : Fin (n + 3)) (j : Fin (n + 1)), cupL (n + 1) (i + 1) (Sum.inr p) = cupL (n + 1) (i + 1) (Sum.inl j) →
        zigG n i (Sum.inr (Sum.inl p)) (Sum.inl j) := fun p j h => step_y (u := Sum.inr p) (w := Sum.inl j) h
    have ym : ∀ (p q : Fin (n + 3)), cupL (n + 1) (i + 1) (Sum.inr p) = cupL (n + 1) (i + 1) (Sum.inr q) →
        zigG n i (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q)) := fun p q h => step_y (u := Sum.inr p) (w := Sum.inr q) h
    have xm : ∀ (p q : Fin (n + 3)), capL (n + 1) i (Sum.inl p) = capL (n + 1) i (Sum.inl q) →
        zigG n i (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q)) := fun p q h => step_x (u := Sum.inl p) (w := Sum.inl q) h
    have xt : ∀ (j : Fin (n + 1)) (p : Fin (n + 3)), capL (n + 1) i (Sum.inr j) = capL (n + 1) i (Sum.inl p) →
        zigG n i (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl p)) := fun j p h => step_x (u := Sum.inr j) (w := Sum.inl p) h
    -- the middle layer
    have mid : ∀ (p : Fin (n + 3)) (j : Fin (n + 1)), (j : ℕ) = zigMid i p →
        zigG n i (Sum.inr (Sum.inl p)) (Sum.inl j) := by
      rintro ⟨p, hp⟩ ⟨j, hj⟩ hjp
      simp only at hjp
      have Hi : zigG n i (Sum.inr (Sum.inl ⟨i, by omega⟩)) (Sum.inl ⟨i, by omega⟩) :=
        yb _ _ (by simp [cupL])
      have Hi1 : zigG n i (Sum.inr (Sum.inl ⟨i + 1, by omega⟩)) (Sum.inl ⟨i, by omega⟩) :=
        (zigG n i).trans' (xm _ ⟨i, by omega⟩ (by simp [capL])) Hi
      by_cases h1 : p < i
      · rw [zigMid, if_pos h1] at hjp
        exact yb _ _ (by simp only [cupL, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> omega)
      by_cases h2 : p < i + 3
      · rw [zigMid, if_neg h1, if_pos h2] at hjp
        have hji := hjp.symm
        subst hji
        by_cases h3 : p = i
        · subst h3; exact Hi
        by_cases h4 : p = i + 1
        · subst h4; exact Hi1
        · obtain rfl : p = i + 2 := by omega
          exact (zigG n i).trans' (ym _ ⟨i + 1, by omega⟩ (by simp [cupL])) Hi1
      · rw [zigMid, if_neg h1, if_neg h2] at hjp
        exact yb _ _ (by simp only [cupL, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> omega)
    have hmid : ∀ p : Fin (n + 3), zigMid i p < n + 1 := by
      rintro ⟨p, hp⟩; simp only [zigMid]; split_ifs <;> omega
    rintro (⟨j, hj⟩ | p | ⟨j, hj⟩)
    · show zigG n i _ (if hl : j < n + 1 then Sum.inl ⟨j, hl⟩ else _)
      rw [dif_pos hj]
    · show zigG n i _ (if hl : zigMid i p < n + 1 then _ else _)
      rw [dif_pos (hmid p)]
      exact mid p ⟨_, hmid p⟩ rfl
    · show zigG n i _ (if hl : j < n + 1 then Sum.inl ⟨j, hl⟩ else _)
      rw [dif_pos hj]
      by_cases h1 : j < i
      · exact (zigG n i).trans' (xt _ ⟨j, by omega⟩ (by simp [capL, h1]))
          (mid ⟨j, by omega⟩ ⟨j, hj⟩ (by simp [zigMid, h1]))
      · exact (zigG n i).trans' (xt _ ⟨j + 2, by omega⟩ (by simp [capL, h1]))
          (mid ⟨j + 2, by omega⟩ ⟨j, hj⟩ (by simp only [zigMid]; split_ifs <;> omega))

theorem zig_comp (hi : i ≤ n) : comp (capP (n + 1) i) (cupP (n + 1) (i + 1)) = idP (n + 1) := by
  rw [comp_eq_ker _ _ _ (zig_glue n i hi), idP]
  congr 1; funext v; rcases v with j | j <;> rfl

theorem zig_loops (hi : i ≤ n) : nloops (capP (n + 1) i) (cupP (n + 1) (i + 1)) = 0 := by
  rw [nloops_eq_of_ker _ _ _ (zig_glue n i hi)]
  convert Set.ncard_empty ℕ
  rw [Set.sdiff_eq_empty]
  rintro _ ⟨v, rfl⟩
  rcases v with j | ⟨p, hp⟩ | j
  · exact ⟨Sum.inl j, rfl⟩
  · have hl : zigMid i p < n + 1 := by simp only [zigMid]; split_ifs <;> omega
    exact ⟨Sum.inl ⟨_, hl⟩, rfl⟩
  · exact ⟨Sum.inr j, rfl⟩

end zig

/-! ### General formula: a cap on top of an arbitrary diagram -/

section capTop
variable {α : Type*}

/-- Skip positions `i, i + 1`. -/
def skip (n i : ℕ) (j : Fin n) : Fin (n + 2) := if (j : ℕ) < i then ⟨j, by omega⟩ else ⟨j + 2, by omega⟩

/-- Collapse the top layer of `cap ∘ y` onto the middle one. -/
def capCollapse (n i : ℕ) : α ⊕ Fin (n + 2) ⊕ Fin n → α ⊕ Fin (n + 2) :=
  Sum.elim Sum.inl (Sum.elim Sum.inr (Sum.inr ∘ skip n i))

theorem glue_cap (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin (n + 2))) :
    glue (capP n i) y =
      (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩)).comap (capCollapse n i) := by
  set R := y ⊔ pairS (Sum.inr ⟨i, by omega⟩ : α ⊕ Fin (n + 2)) (Sum.inr ⟨i + 1, by omega⟩)
  have hab : R (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩) :=
    (le_sup_right : pairS _ _ ≤ R) (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  apply le_antisymm
  · refine sup_le ((map_le_iff _ _ _).2 fun u w h => ?_) ((map_le_iff _ _ _).2 fun u w h => ?_)
    · exact (le_sup_left : y ≤ R) (show y _ _ by rcases u with _ | _ <;> rcases w with _ | _ <;> exact h)
    · have h' : capL n i u = capL n i w := h
      show R (capCollapse n i (e12 u)) (capCollapse n i (e12 w))
      rcases u with ⟨p, hp⟩ | ⟨j, hj⟩ <;> rcases w with ⟨q, hq⟩ | ⟨k, hk⟩ <;>
        simp only [capL, Sum.elim_inl, Sum.elim_inr] at h' <;>
        simp only [capCollapse, e12, skip, Sum.elim_inl, Sum.elim_inr, comp_apply]
      all_goals first
        | (have e : ∀ (a b : ℕ) (ha : a < n + 2) (hb : b < n + 2), a = b →
              R (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩) := by rintro a b ha hb rfl; exact R.refl' _
           split_ifs at h' ⊢ <;> first | exact e _ _ _ _ (by omega) | skip)
        | skip
      all_goals
        rcases (show (p = q) ∨ (p = i ∧ q = i + 1) ∨ (p = i + 1 ∧ q = i) by omega) with
          h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · subst h1; exact R.refl' _
        · exact hab
        · exact R.symm' hab
  · set G := glue (capP n i) y
    have back : ∀ v, G v (e01 (capCollapse n i v)) := by
      rintro (a | p | ⟨j, hj⟩)
      · exact G.refl' _
      · exact G.refl' _
      · refine step_x (u := (Sum.inr ⟨j, hj⟩ : Fin (n + 2) ⊕ Fin n)) (w := Sum.inl (skip n i ⟨j, hj⟩)) ?_
        show capL n i _ = capL n i _
        by_cases h : j < i
        · simp [capL, skip, h]
        · simp [capL, skip, h]
    have emb : R ≤ G.comap e01 := sup_le (fun u w h => step_y h) (Setoid.eqvGen_le fun u w ⟨hu, hw⟩ => by
      subst hu hw
      exact step_x (u := (Sum.inl ⟨i, by omega⟩ : Fin (n + 2) ⊕ Fin n)) (w := Sum.inl ⟨i + 1, by omega⟩)
        (by show capL n i _ = capL n i _; simp [capL]))
    intro u w h
    exact G.trans' (G.trans' (back u) (emb h)) (G.symm' (back w))

theorem capCollapse_surj (n i : ℕ) : Surjective (capCollapse (α := α) n i) := by
  rintro (a | p)
  · exact ⟨Sum.inl a, rfl⟩
  · exact ⟨Sum.inr (Sum.inl p), rfl⟩

/-- **Cap on top**: the composite joins the two capped points and forgets them. -/
theorem comp_cap (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin (n + 2))) :
    comp (capP n i) y = (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩)).comap
      (Sum.map id (skip n i)) := by
  rw [comp, glue_cap n i hi]
  ext u w; rcases u with _ | _ <;> rcases w with _ | _ <;> exact Iff.rfl

/-- ... and its loops are the classes of the join inside the two capped points. -/
theorem nloops_cap (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin (n + 2))) :
    nloops (capP n i) y = (innerSet (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩))
      (Set.range (Sum.map id (skip n i)))).ncard := by
  rw [nloops, glue_cap n i hi, ncard_innerSet_comap _ (capCollapse_surj n i)]
  have : capCollapse (α := α) n i ∘ e02 = Sum.map id (skip n i) := by
    funext v; rcases v with _ | _ <;> rfl
  rw [this]

theorem cupP_apply (n i : ℕ) (u w) : cupP n i u w ↔ cupL n i u = cupL n i w := Iff.rfl
theorem capP_apply (n i : ℕ) (u w) : capP n i u w ↔ capL n i u = capL n i w := Iff.rfl
theorem idP_apply (n : ℕ) (u w) : idP n u w ↔ idL n u = idL n w := Iff.rfl

end capTop

/-! ### General formula: a cup on top of an arbitrary diagram (one fresh point) -/

section cupTop
variable {α : Type*}

def cupπ (n i : ℕ) (hi : i ≤ n) : α ⊕ Fin (n + 2) → (α ⊕ Fin n) ⊕ Unit
  | Sum.inl a => Sum.inl (Sum.inl a)
  | Sum.inr j => if h : i ≤ (j : ℕ) ∧ (j : ℕ) < i + 2 then Sum.inr ()
      else Sum.inl (Sum.inr ⟨if (j : ℕ) < i then j else j - 2, by split_ifs <;> omega⟩)

def cupCol (n i : ℕ) (hi : i ≤ n) : α ⊕ Fin n ⊕ Fin (n + 2) → (α ⊕ Fin n) ⊕ Unit
  | Sum.inl a => Sum.inl (Sum.inl a)
  | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j)
  | Sum.inr (Sum.inr j) => cupπ n i hi (Sum.inr j)

theorem cupπ_lt (n i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j < n + 2) (h : j < i) :
    cupπ (α := α) n i hi (Sum.inr ⟨j, hj⟩) = Sum.inl (Sum.inr ⟨j, by omega⟩) := by
  simp only [cupπ]; rw [dif_neg (by omega)]; simp [h]
theorem cupπ_mid (n i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j < n + 2) (h : i ≤ j ∧ j < i + 2) :
    cupπ (α := α) n i hi (Sum.inr ⟨j, hj⟩) = Sum.inr () := by
  simp only [cupπ]; rw [dif_pos h]
theorem cupπ_ge (n i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j < n + 2) (h : i + 2 ≤ j) :
    cupπ (α := α) n i hi (Sum.inr ⟨j, hj⟩) = Sum.inl (Sum.inr ⟨j - 2, by omega⟩) := by
  simp only [cupπ]; rw [dif_neg (by omega)]; simp [show ¬ j < i by omega]

/-- Forget the `Fin` bounds (injective), so that label arithmetic has no dependent proofs. -/
def vg (n : ℕ) : (α ⊕ Fin n) ⊕ Unit → (α ⊕ ℕ) ⊕ Unit := Sum.map (Sum.map id Fin.val) id
theorem vg_inj (n : ℕ) : Injective (vg (α := α) n) :=
  Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨injective_id, Fin.val_injective⟩, injective_id⟩
def cupF (i l : ℕ) : (α ⊕ ℕ) ⊕ Unit :=
  if l = i then Sum.inr () else Sum.inl (Sum.inr (if l < i then l else l - 2))

theorem vg_cupCol_e12 (n i : ℕ) (hi : i ≤ n) (u : Fin n ⊕ Fin (n + 2)) :
    vg n (cupCol (α := α) n i hi (e12 u)) = cupF i (cupL n i u) := by
  rcases u with ⟨p, hp⟩ | ⟨p, hp⟩
  · simp only [cupCol, e12, vg, cupF, cupL, Sum.elim_inl, Sum.map_inl, id]
    split_ifs <;> first | omega | (simp <;> (try split_ifs) <;> first | omega | rfl)
  · simp only [cupCol, cupπ, e12, vg, cupF, cupL, Sum.elim_inr]
    split_ifs <;> first | omega | (simp <;> (try split_ifs) <;> first | omega | rfl)

theorem cupCol_e12 (n i : ℕ) (hi : i ≤ n) (u w : Fin n ⊕ Fin (n + 2)) (h : cupL n i u = cupL n i w) :
    cupCol (α := α) n i hi (e12 u) = cupCol n i hi (e12 w) :=
  vg_inj n (by rw [vg_cupCol_e12, vg_cupCol_e12, h])

theorem glue_cup (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin n)) :
    glue (cupP n i) y = (addPt y).comap (cupCol n i hi) := by
  set R := (addPt y).comap (cupCol (α := α) n i hi)
  apply le_antisymm
  · refine sup_le ((map_le_iff _ _ _).2 fun u w h => ?_) ((map_le_iff _ _ _).2 fun u w h => ?_)
    · show addPt y (cupCol n i hi (e01 u)) (cupCol n i hi (e01 w))
      rcases u with _ | _ <;> rcases w with _ | _ <;> exact (addPt_inl_inl _ _ _).2 h
    · have h' : cupL n i u = cupL n i w := h
      suffices e : cupCol (α := α) n i hi (e12 u) = cupCol n i hi (e12 w) by
        show addPt y _ _; rw [e]
      exact cupCol_e12 n i hi u w h'
  · set G := glue (cupP n i) y
    let σ : (α ⊕ Fin n) ⊕ Unit → α ⊕ Fin n ⊕ Fin (n + 2) :=
      Sum.elim e01 (fun _ => Sum.inr (Sum.inr ⟨i, by omega⟩))
    have back : ∀ v, G v (σ (cupCol n i hi v)) := by
      rintro (a | ⟨j, hj⟩ | ⟨j, hj⟩)
      · exact G.refl' _
      · exact G.refl' _
      · simp only [cupCol, cupπ]
        split_ifs with h1 h2
        · exact step_x (u := (Sum.inr ⟨j, hj⟩ : Fin n ⊕ Fin (n + 2))) (w := Sum.inr ⟨i, by omega⟩)
            (show cupL n i _ = cupL n i _ by simp only [cupL, Sum.elim_inr]; split_ifs <;> omega)
        · exact step_x (u := (Sum.inr ⟨j, hj⟩ : Fin n ⊕ Fin (n + 2))) (w := Sum.inl ⟨j, by omega⟩)
            (show cupL n i _ = cupL n i _ by simp only [cupL, Sum.elim_inr, Sum.elim_inl]; split_ifs <;> omega)
        · exact step_x (u := (Sum.inr ⟨j, hj⟩ : Fin n ⊕ Fin (n + 2))) (w := Sum.inl ⟨j - 2, by omega⟩)
            (show cupL n i _ = cupL n i _ by simp only [cupL, Sum.elim_inr, Sum.elim_inl]; split_ifs <;> omega)
    have emb : addPt y ≤ G.comap σ := by
      rintro (u | u) (w | w) h
      · exact step_y ((addPt_inl_inl _ _ _).1 h)
      · exact absurd h (addPt_inl_inr _ _ _)
      · exact absurd h (addPt_inr_inl _ _ _)
      · exact G.refl' _
    intro u w h
    exact G.trans' (G.trans' (back u) (emb h)) (G.symm' (back w))

theorem comp_cup (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin n)) :
    comp (cupP n i) y = (addPt y).comap (cupπ n i hi) := by
  rw [comp, glue_cup n i hi]
  ext u w; rcases u with _ | _ <;> rcases w with _ | _ <;> exact Iff.rfl

theorem cupCol_surj (n i : ℕ) (hi : i ≤ n) : Surjective (cupCol (α := α) n i hi) := by
  rintro ((a | j) | u)
  · exact ⟨Sum.inl a, rfl⟩
  · exact ⟨Sum.inr (Sum.inl j), rfl⟩
  · refine ⟨Sum.inr (Sum.inr ⟨i, by omega⟩), ?_⟩
    simp [cupCol, cupπ]

theorem nloops_cup (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin n)) : nloops (cupP n i) y = 0 := by
  rw [nloops, glue_cup n i hi, ncard_innerSet_comap _ (cupCol_surj n i hi)]
  have : Set.range (cupCol (α := α) n i hi ∘ e02) = Set.univ := by
    rw [Set.range_eq_univ]
    rintro ((a | j) | u)
    · exact ⟨Sum.inl a, rfl⟩
    · refine ⟨Sum.inr ⟨if (j : ℕ) < i then j else j + 2, by split_ifs <;> omega⟩, ?_⟩
      simp only [comp_apply, e02, Sum.elim_inr, cupCol, cupπ]
      split_ifs <;> first | omega | (congr 2 <;> ext <;> simp <;> omega)
    · refine ⟨Sum.inr ⟨i, by omega⟩, ?_⟩
      simp [e02, cupCol, cupπ]
  rw [this, innerSet_univ, Set.ncard_empty]
end cupTop

/-! ### Kernels under a cup; boundary points without dependent proofs -/

theorem comp_cup_ker {α L : Type*} (n i : ℕ) (hi : i ≤ n) (f : α ⊕ Fin n → L) :
    comp (cupP n i) (Setoid.ker f) = Setoid.ker (Sum.map f id ∘ cupπ n i hi) := by
  rw [comp_cup n i hi, addPt_ker]; rfl

/-- Side and value of a boundary point (no dependent proofs). -/
def sv {n m : ℕ} : Fin n ⊕ Fin m → Bool × ℕ
  | Sum.inl p => (false, p)
  | Sum.inr p => (true, p)

/-! ### Mirror images of the generators -/

theorem dual_idP (n : ℕ) : dual (idP n) = idP n := by
  ext u w
  rcases u with u | u <;> rcases w with w | w <;> exact Iff.rfl
theorem dual_cupP (n i : ℕ) : dual (cupP n i) = capP n i := by
  ext u w
  rcases u with u | u <;> rcases w with w | w <;> exact Iff.rfl
theorem dual_capP (n i : ℕ) : dual (capP n i) = cupP n i := by
  ext u w
  rcases u with u | u <;> rcases w with w | w <;> exact Iff.rfl

/-! ### A cap underneath, and the loop of a cap on top -/

section capLoops
variable {α γ : Type*}
/-- A cap underneath never closes a loop (mirror of `nloops_cup`). -/
theorem nloops_capB (n i : ℕ) (hi : i ≤ n) (x : Part (Fin n) γ) : nloops x (capP n i) = 0 := by
  rw [← nloops_dual, dual_capP, nloops_cup n i hi]
/-- Every point is kept by `skip` or is one of the two capped points. -/
private theorem cap_cover (n i : ℕ) (hi : i ≤ n) (v : α ⊕ Fin (n + 2)) :
    (∃ w, Sum.map id (skip n i) w = v) ∨ v = Sum.inr ⟨i, by omega⟩ ∨ v = Sum.inr ⟨i + 1, by omega⟩ := by
  rcases v with a | ⟨j, hj⟩
  · exact Or.inl ⟨Sum.inl a, rfl⟩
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

/-- The inner classes of the capped join are at most the class of the left capped point. -/
private theorem cap_inner_sub (n i : ℕ) (hi : i ≤ n) (R : Setoid (α ⊕ Fin (n + 2)))
    (hab : R (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩)) :
    innerSet R (Set.range (Sum.map id (skip n i))) ⊆ {Quotient.mk R (Sum.inr ⟨i, by omega⟩)} := by
  intro c hc
  induction c using Quotient.inductionOn with
  | h v =>
    rcases cap_cover n i hi v with hv | rfl | rfl
    · exact absurd hv (hc v rfl)
    · rfl
    · exact Quotient.sound (R.symm' hab)

private theorem cap_hab (n i : ℕ) (y : Part α (Fin (n + 2))) (hi : i ≤ n) :
    (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩))
      (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩) :=
  (le_sup_right : pairS _ _ ≤ y ⊔ _) (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)

/-- A cap on top: no loop when the joined class reaches the outer layers ... -/
theorem nloops_cap_of_reach (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin (n + 2)))
    (h : ∃ v, (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩))
      (Sum.inr ⟨i, by omega⟩) (Sum.map id (skip n i) v)) : nloops (capP n i) y = 0 := by
  rw [nloops_cap n i hi]
  have hsub := cap_inner_sub n i hi _ (cap_hab n i y hi)
  obtain ⟨v, hv⟩ := h
  have hempty : innerSet (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩))
      (Set.range (Sum.map id (skip n i))) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun c hc => ?_
    have hc' := hsub hc
    rw [Set.mem_singleton_iff] at hc'
    subst hc'
    exact hc (Sum.map id (skip n i) v) (Quotient.sound (Setoid.symm' _ hv)) ⟨v, rfl⟩
  rw [hempty, Set.ncard_empty]
/-- ... and exactly one loop otherwise. -/
theorem nloops_cap_of_not_reach (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin (n + 2)))
    (h : ¬ ∃ v, (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩))
      (Sum.inr ⟨i, by omega⟩) (Sum.map id (skip n i) v)) : nloops (capP n i) y = 1 := by
  rw [nloops_cap n i hi]
  have hsub := cap_inner_sub n i hi _ (cap_hab n i y hi)
  have heq : innerSet (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩))
      (Set.range (Sum.map id (skip n i))) =
        {Quotient.mk _ (Sum.inr ⟨i, by omega⟩)} := by
    refine Set.Subset.antisymm hsub ?_
    rw [Set.singleton_subset_iff]
    rintro v hv ⟨w, rfl⟩
    exact h ⟨w, Setoid.symm' _ (Quotient.exact hv)⟩
  rw [heq, Set.ncard_singleton]
end capLoops

/-! ### The identity -/

section identity
variable {α γ : Type*}
/-- Collapse the top layer of `id ∘ y` onto the middle one. -/
private def idColL (n : ℕ) : α ⊕ Fin n ⊕ Fin n → α ⊕ Fin n :=
  Sum.elim Sum.inl (Sum.elim Sum.inr Sum.inr)

private theorem idColL_surj (n : ℕ) : Surjective (idColL (α := α) n) := by
  rintro (a | j)
  · exact ⟨Sum.inl a, rfl⟩
  · exact ⟨Sum.inr (Sum.inl j), rfl⟩

private theorem idColL_e02 (n : ℕ) : idColL (α := α) n ∘ e02 = id := by
  funext v; rcases v with _ | _ <;> rfl

private theorem glue_idP_left (n : ℕ) (y : Part α (Fin n)) : glue (idP n) y = y.comap (idColL n) := by
  apply le_antisymm
  · refine sup_le ((map_le_iff _ _ _).2 fun u w h => ?_) ((map_le_iff _ _ _).2 fun u w h => ?_)
    · show y (idColL n (e01 u)) (idColL n (e01 w))
      rcases u with _ | _ <;> rcases w with _ | _ <;> exact h
    · show y (idColL n (e12 u)) (idColL n (e12 w))
      rcases u with j | j <;> rcases w with k | k <;>
        (have e : j = k := Fin.ext h
         subst e; exact y.refl' _)
  · set G := glue (idP n) y
    have back : ∀ v, G v (e01 (idColL n v)) := by
      rintro (a | j | j)
      · exact G.refl' _
      · exact G.refl' _
      · exact step_x (u := (Sum.inr j : Fin n ⊕ Fin n)) (w := Sum.inl j) rfl
    have emb : y ≤ G.comap e01 := fun u w h => step_y h
    intro u w h
    exact G.trans' (G.trans' (back u) (emb h)) (G.symm' (back w))

theorem idP_comp (n : ℕ) (y : Part α (Fin n)) : comp (idP n) y = y := by
  rw [comp, glue_idP_left]
  ext u w; rcases u with _ | _ <;> rcases w with _ | _ <;> exact Iff.rfl

theorem nloops_idP_left (n : ℕ) (y : Part α (Fin n)) : nloops (idP n) y = 0 := by
  rw [nloops, glue_idP_left, ncard_innerSet_comap _ (idColL_surj n), idColL_e02, Set.range_id,
    innerSet_univ, Set.ncard_empty]

/-- Collapse the bottom layer of `x ∘ id` onto the middle one. -/
private def idColR (n : ℕ) : Fin n ⊕ Fin n ⊕ γ → Fin n ⊕ γ :=
  Sum.elim Sum.inl (Sum.elim Sum.inl Sum.inr)

private theorem idColR_surj (n : ℕ) : Surjective (idColR (γ := γ) n) := by
  rintro (j | c)
  · exact ⟨Sum.inl j, rfl⟩
  · exact ⟨Sum.inr (Sum.inr c), rfl⟩

private theorem idColR_e02 (n : ℕ) : idColR (γ := γ) n ∘ e02 = id := by
  funext v; rcases v with _ | _ <;> rfl

private theorem glue_idP_right (n : ℕ) (x : Part (Fin n) γ) : glue x (idP n) = x.comap (idColR n) := by
  apply le_antisymm
  · refine sup_le ((map_le_iff _ _ _).2 fun u w h => ?_) ((map_le_iff _ _ _).2 fun u w h => ?_)
    · show x (idColR n (e01 u)) (idColR n (e01 w))
      rcases u with j | j <;> rcases w with k | k <;>
        (have e : j = k := Fin.ext h
         subst e; exact x.refl' _)
    · show x (idColR n (e12 u)) (idColR n (e12 w))
      rcases u with _ | _ <;> rcases w with _ | _ <;> exact h
  · set G := glue x (idP n)
    have back : ∀ v, G v (e12 (idColR n v)) := by
      rintro (j | j | c)
      · exact step_y (u := (Sum.inl j : Fin n ⊕ Fin n)) (w := Sum.inr j) rfl
      · exact G.refl' _
      · exact G.refl' _
    have emb : x ≤ G.comap e12 := fun u w h => step_x h
    intro u w h
    exact G.trans' (G.trans' (back u) (emb h)) (G.symm' (back w))

theorem comp_idP (n : ℕ) (x : Part (Fin n) γ) : comp x (idP n) = x := by
  rw [comp, glue_idP_right]
  ext u w; rcases u with _ | _ <;> rcases w with _ | _ <;> exact Iff.rfl

theorem nloops_idP_right (n : ℕ) (x : Part (Fin n) γ) : nloops x (idP n) = 0 := by
  rw [nloops, glue_idP_right, ncard_innerSet_comap _ (idColR_surj n), idColR_e02, Set.range_id,
    innerSet_univ, Set.ncard_empty]
end identity

/-! ### Adding a strand on the right -/

section wr
/-- Collapse for `wr`: both last points go to the fresh point. -/
def wrπ (n m : ℕ) : Fin (n + 1) ⊕ Fin (m + 1) → (Fin n ⊕ Fin m) ⊕ Unit
  | Sum.inl j => if h : (j : ℕ) < n then Sum.inl (Sum.inl ⟨j, h⟩) else Sum.inr ()
  | Sum.inr j => if h : (j : ℕ) < m then Sum.inl (Sum.inr ⟨j, h⟩) else Sum.inr ()

/-- One straight strand added on the right. -/
def wrP {n m : ℕ} (p : Part (Fin n) (Fin m)) : Part (Fin (n + 1)) (Fin (m + 1)) := (addPt p).comap (wrπ n m)

private theorem wrπ_surj (n m : ℕ) : Surjective (wrπ n m) := by
  rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | u)
  · exact ⟨Sum.inl ⟨j, by omega⟩, by simp [wrπ, hj]⟩
  · exact ⟨Sum.inr ⟨j, by omega⟩, by simp [wrπ, hj]⟩
  · exact ⟨Sum.inl (Fin.last n), by simp [wrπ]⟩

private theorem wrP_ker {n m : ℕ} {L : Type*} (f : Fin n ⊕ Fin m → L) :
    wrP (Setoid.ker f) = Setoid.ker (Sum.map f id ∘ wrπ n m) := by
  rw [wrP, addPt_ker]; rfl

/-- The three-layer collapse: the three last points go to the fresh point. -/
private def wrπ3 (n m k : ℕ) : Fin (n + 1) ⊕ Fin (m + 1) ⊕ Fin (k + 1) → (Fin n ⊕ Fin m ⊕ Fin k) ⊕ Unit
  | Sum.inl j => if h : (j : ℕ) < n then Sum.inl (Sum.inl ⟨j, h⟩) else Sum.inr ()
  | Sum.inr (Sum.inl j) => if h : (j : ℕ) < m then Sum.inl (Sum.inr (Sum.inl ⟨j, h⟩)) else Sum.inr ()
  | Sum.inr (Sum.inr j) => if h : (j : ℕ) < k then Sum.inl (Sum.inr (Sum.inr ⟨j, h⟩)) else Sum.inr ()

private def wrσ3 (n m k : ℕ) : (Fin n ⊕ Fin m ⊕ Fin k) ⊕ Unit → Fin (n + 1) ⊕ Fin (m + 1) ⊕ Fin (k + 1)
  | Sum.inl v => Sum.map Fin.castSucc (Sum.map Fin.castSucc Fin.castSucc) v
  | Sum.inr _ => Sum.inr (Sum.inl (Fin.last m))

private theorem wrπ3_e01 (n m k : ℕ) (v : Fin (n + 1) ⊕ Fin (m + 1)) :
    wrπ3 n m k (e01 v) = Sum.map e01 id (wrπ n m v) := by
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [wrπ3, wrπ, e01, Sum.elim_inl, Sum.elim_inr, comp_apply] <;>
    split_ifs <;> rfl

private theorem wrπ3_e12 (n m k : ℕ) (v : Fin (m + 1) ⊕ Fin (k + 1)) :
    wrπ3 n m k (e12 v) = Sum.map e12 id (wrπ m k v) := by
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [wrπ3, wrπ, e12] <;> split_ifs <;> rfl

private theorem wrπ3_e02 (n m k : ℕ) (v : Fin (n + 1) ⊕ Fin (k + 1)) :
    wrπ3 n m k (e02 v) = Sum.map e02 id (wrπ n k v) := by
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [wrπ3, wrπ, e02, Sum.elim_inl, Sum.elim_inr, comp_apply] <;>
    split_ifs <;> rfl

private theorem wrπ_cs {n m : ℕ} (u : Fin n ⊕ Fin m) :
    wrπ n m (Sum.map Fin.castSucc Fin.castSucc u) = Sum.inl u := by
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [wrπ, hj]

private theorem wrσ3_e01 {n m k : ℕ} (u : Fin n ⊕ Fin m) :
    wrσ3 n m k (Sum.inl (e01 u)) = e01 (Sum.map Fin.castSucc Fin.castSucc u) := by
  rcases u with _ | _ <;> rfl

private theorem wrσ3_e12 {n m k : ℕ} (u : Fin m ⊕ Fin k) :
    wrσ3 n m k (Sum.inl (e12 u)) = e12 (Sum.map Fin.castSucc Fin.castSucc u) := by
  rcases u with _ | _ <;> rfl

private theorem wr_glue {n m k : ℕ} (x : Part (Fin m) (Fin k)) (y : Part (Fin n) (Fin m)) :
    glue (wrP x) (wrP y) = (addPt (glue x y)).comap (wrπ3 n m k) := by
  set R := (addPt (glue x y)).comap (wrπ3 n m k)
  apply le_antisymm
  · refine sup_le ((map_le_iff _ _ _).2 fun u w h => ?_) ((map_le_iff _ _ _).2 fun u w h => ?_)
    · show addPt (glue x y) (wrπ3 n m k (e01 u)) (wrπ3 n m k (e01 w))
      rw [wrπ3_e01, wrπ3_e01]
      have h1 : addPt ((glue x y).comap e01) (wrπ n m u) (wrπ n m w) :=
        addPt_mono (fun a b hab => step_y hab) h
      rwa [addPt_comap] at h1
    · show addPt (glue x y) (wrπ3 n m k (e12 u)) (wrπ3 n m k (e12 w))
      rw [wrπ3_e12, wrπ3_e12]
      have h1 : addPt ((glue x y).comap e12) (wrπ m k u) (wrπ m k w) :=
        addPt_mono (fun a b hab => step_x hab) h
      rwa [addPt_comap] at h1
  · set G := glue (wrP x) (wrP y)
    have back : ∀ v, G v (wrσ3 n m k (wrπ3 n m k v)) := by
      rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩)
      · by_cases h : j < n
        · simp only [wrπ3, dif_pos h, wrσ3]; exact G.refl' _
        · simp only [wrπ3, dif_neg h, wrσ3]
          refine step_y (u := (Sum.inl ⟨j, hj⟩ : Fin (n + 1) ⊕ Fin (m + 1))) (w := Sum.inr (Fin.last m)) ?_
          show addPt y (wrπ n m _) (wrπ n m _)
          simp [wrπ, h]
      · by_cases h : j < m
        · simp only [wrπ3, dif_pos h, wrσ3]; exact G.refl' _
        · simp only [wrπ3, dif_neg h, wrσ3]
          have : j = m := by omega
          subst this; exact G.refl' _
      · by_cases h : j < k
        · simp only [wrπ3, dif_pos h, wrσ3]; exact G.refl' _
        · simp only [wrπ3, dif_neg h, wrσ3]
          refine step_x (u := (Sum.inr ⟨j, hj⟩ : Fin (m + 1) ⊕ Fin (k + 1))) (w := Sum.inl (Fin.last m)) ?_
          show addPt x (wrπ m k _) (wrπ m k _)
          simp [wrπ, h]
    have embG : glue x y ≤ (G.comap (wrσ3 n m k)).comap Sum.inl := by
      refine sup_le ((map_le_iff _ _ _).2 fun u w h => ?_) ((map_le_iff _ _ _).2 fun u w h => ?_)
      · show G (wrσ3 n m k (Sum.inl (e01 u))) (wrσ3 n m k (Sum.inl (e01 w)))
        rw [wrσ3_e01, wrσ3_e01]
        refine step_y ?_
        show addPt y (wrπ n m _) (wrπ n m _)
        rw [wrπ_cs, wrπ_cs]; exact (addPt_inl_inl _ _ _).2 h
      · show G (wrσ3 n m k (Sum.inl (e12 u))) (wrσ3 n m k (Sum.inl (e12 w)))
        rw [wrσ3_e12, wrσ3_e12]
        refine step_x ?_
        show addPt x (wrπ m k _) (wrπ m k _)
        rw [wrπ_cs, wrπ_cs]; exact (addPt_inl_inl _ _ _).2 h
    have emb : addPt (glue x y) ≤ G.comap (wrσ3 n m k) := by
      rintro (u | u) (w | w) h
      · exact embG ((addPt_inl_inl _ _ _).1 h)
      · exact absurd h (addPt_inl_inr _ _ _)
      · exact absurd h (addPt_inr_inl _ _ _)
      · exact G.refl' _
    intro u w h
    exact G.trans' (G.trans' (back u) (emb h)) (G.symm' (back w))

theorem wrP_comp {n m k : ℕ} (x : Part (Fin m) (Fin k)) (y : Part (Fin n) (Fin m)) :
    comp (wrP x) (wrP y) = wrP (comp x y) := by
  rw [comp, wr_glue, wrP, comp, addPt_comap e02]
  ext u w
  show addPt (glue x y) (wrπ3 n m k (e02 u)) (wrπ3 n m k (e02 w)) ↔
    addPt (glue x y) (Sum.map e02 id (wrπ n k u)) (Sum.map e02 id (wrπ n k w))
  rw [wrπ3_e02, wrπ3_e02]

private theorem wrπ3_surj (n m k : ℕ) : Surjective (wrπ3 n m k) := by
  rintro ((⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩) | u)
  · exact ⟨Sum.inl ⟨j, by omega⟩, by simp [wrπ3, hj]⟩
  · exact ⟨Sum.inr (Sum.inl ⟨j, by omega⟩), by simp [wrπ3, hj]⟩
  · exact ⟨Sum.inr (Sum.inr ⟨j, by omega⟩), by simp [wrπ3, hj]⟩
  · exact ⟨Sum.inl (Fin.last n), by simp [wrπ3]⟩

theorem nloops_wrP {n m k : ℕ} (x : Part (Fin m) (Fin k)) (y : Part (Fin n) (Fin m)) :
    nloops (wrP x) (wrP y) = nloops x y := by
  rw [nloops, wr_glue, ncard_innerSet_comap _ (wrπ3_surj n m k)]
  have : Set.range (wrπ3 n m k ∘ e02) = Set.range (Sum.map e02 id) := by
    rw [show wrπ3 n m k ∘ e02 = Sum.map e02 id ∘ wrπ n k from funext (wrπ3_e02 n m k), Set.range_comp,
      (wrπ_surj n k).range_eq, Set.image_univ]
  rw [this, ncard_innerSet_addPt, nloops]

theorem wrP_idP (n : ℕ) : wrP (idP n) = idP (n + 1) := by
  rw [show idP n = Setoid.ker (idL n) from rfl, wrP_ker, show idP (n + 1) = Setoid.ker (idL (n + 1)) from rfl]
  ext u w
  simp only [Setoid.ker_def, comp_apply]
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
    simp only [wrπ, idL, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp <;> omega

theorem wrP_cupP (n i : ℕ) (hi : i ≤ n) : wrP (cupP n i) = cupP (n + 1) i := by
  rw [show cupP n i = Setoid.ker (cupL n i) from rfl, wrP_ker,
    show cupP (n + 1) i = Setoid.ker (cupL (n + 1) i) from rfl]
  ext u w
  simp only [Setoid.ker_def, comp_apply]
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
    simp only [wrπ, cupL, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp [cupL] <;> (try split_ifs) <;> omega

theorem wrP_capP (n i : ℕ) (hi : i ≤ n) : wrP (capP n i) = capP (n + 1) i := by
  rw [show capP n i = Setoid.ker (capL n i) from rfl, wrP_ker,
    show capP (n + 1) i = Setoid.ker (capL (n + 1) i) from rfl]
  ext u w
  simp only [Setoid.ker_def, comp_apply]
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
    simp only [wrπ, capL, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp [capL] <;> (try split_ifs) <;> omega

theorem ncl_wrP {n : ℕ} (p : Part (Fin n) (Fin n)) : ncl (wrP p) = ncl p + 1 := by
  have hc : closer (Fin (n + 1)) = (addPt (closer (Fin n))).comap (wrπ n n) := by
    rw [show closer (Fin n) = Setoid.ker (Sum.elim id id) from rfl, addPt_ker,
      show closer (Fin (n + 1)) = Setoid.ker (Sum.elim id id) from rfl]
    ext u w
    simp only [Setoid.comap_rel, Setoid.ker_def]
    rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨l, hl⟩ | ⟨l, hl⟩ <;>
      simp only [wrπ, Sum.elim_inl, Sum.elim_inr, id] <;> split_ifs <;> simp [Fin.ext_iff] <;> omega
  rw [ncl, ncl, wrP, hc, comap_sup_of_surj _ (wrπ_surj n n), addPt_sup, card_comap_surj _ (wrπ_surj n n),
    card_quotient_addPt]
end wr

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.Match.zig_comp
#print axioms JonesRec.TLC.Match.comp_cap
#print axioms JonesRec.TLC.Match.comp_cup
#print axioms JonesRec.TLC.Match.nloops_cup
#print axioms JonesRec.TLC.Match.nloops_capB
#print axioms JonesRec.TLC.Match.nloops_cap_of_reach
#print axioms JonesRec.TLC.Match.nloops_cap_of_not_reach
#print axioms JonesRec.TLC.Match.idP_comp
#print axioms JonesRec.TLC.Match.comp_idP
#print axioms JonesRec.TLC.Match.wrP_comp
#print axioms JonesRec.TLC.Match.nloops_wrP
#print axioms JonesRec.TLC.Match.wrP_cupP
#print axioms JonesRec.TLC.Match.wrP_capP
#print axioms JonesRec.TLC.Match.ncl_wrP
