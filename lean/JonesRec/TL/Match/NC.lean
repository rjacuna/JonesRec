import JonesRec.TL.Match.DiagCat

/-!
# The matchings model, VI: reachable diagrams are the non-crossing perfect matchings

`Reach n m p`: `p` is built from the identity by cups and caps on top (the shape of `TLCat.Word`); the reachable
diagrams form an admissible family (`admissible_reach`).

Boundary points are numbered counterclockwise, `pos (inl j) = j` (bottom, left to right) and
`pos (inr j) = n + m - 1 - j` (top, right to left). `IsNC p`: every block has exactly two points and no two blocks
interleave in `pos`.

* `Reach → IsNC`: the identity is non-crossing, and a cup on top (`IsNC.cup_top`) or a cap on top
  (`IsNC.cap_top`, the rerouting argument) keeps it non-crossing.
* `IsNC → Reach`, through the *loop-free* generation `LF` (cups on top, caps underneath, neither closes a loop):
  `IsNC.lf` peels an innermost arc — an adjacent top pair (`IsNC.adj_top`) is a cup on top of a smaller
  non-crossing matching (`peel_top`); otherwise an adjacent bottom pair is handled by the mirror (`IsNC.dual`,
  `LF.dual`); otherwise every strand is a through strand and `p` is the identity (`IsNC.noArc_eq_idP`).

Hence `reach_iff_nc` and `admissible_nc`.
-/

namespace JonesRec
namespace TLC
namespace Match

open Function

/-! ### Reachable diagrams (generators composed on the left, as `TLCat.Word`) -/
inductive Reach : ∀ n m : ℕ, Part (Fin n) (Fin m) → Prop
  | id (n : ℕ) : Reach n n (idP n)
  | cup {n m : ℕ} (i : ℕ) (hi : i ≤ m) {p : Part (Fin n) (Fin m)} : Reach n m p → Reach n (m + 2) (comp (cupP m i) p)
  | cap {n m : ℕ} (i : ℕ) (hi : i ≤ m) {p : Part (Fin n) (Fin (m + 2))} : Reach n (m + 2) p →
      Reach n m (comp (capP m i) p)

theorem Reach.comp' {m k : ℕ} {x : Part (Fin m) (Fin k)} (hx : Reach m k x) :
    ∀ {n : ℕ} {y : Part (Fin n) (Fin m)}, Reach n m y → Reach n k (comp x y) := by
  induction hx with
  | id => intro n y hy; rw [idP_comp]; exact hy
  | cup i hi _ ih => intro n y hy; rw [comp_assoc']; exact Reach.cup i hi (ih hy)
  | cap i hi _ ih => intro n y hy; rw [comp_assoc']; exact Reach.cap i hi (ih hy)

theorem Reach.wr' {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : Reach n m p) : Reach (n + 1) (m + 1) (wrP p) := by
  induction hp with
  | id => rw [wrP_idP]; exact Reach.id _
  | cup i hi _ ih => rw [← wrP_comp, wrP_cupP _ i hi]; exact Reach.cup i (by omega) ih
  | cap i hi _ ih => rw [← wrP_comp, wrP_capP _ i hi]; exact Reach.cap i (by omega) ih

theorem admissible_reach : Admissible Reach where
  id n := Reach.id n
  cup n i h := by have := Reach.cup i h (Reach.id n); rwa [comp_idP] at this
  cap n i h := by have := Reach.cap i h (Reach.id (n + 2)); rwa [comp_idP] at this
  comp hx hy := hx.comp' hy
  wr hp := hp.wr'

/-! ### Non-crossing perfect matchings -/
/-- Boundary position, counterclockwise: bottom left to right, then top right to left. -/
def pos {n m : ℕ} : Fin n ⊕ Fin m → ℕ
  | Sum.inl j => j
  | Sum.inr j => n + m - 1 - j

/-- A non-crossing perfect matching: every block has exactly two points, no two blocks interleave. -/
structure IsNC {n m : ℕ} (p : Part (Fin n) (Fin m)) : Prop where
  partner : ∀ u, ∃ w, w ≠ u ∧ p u w
  two : ∀ u w z, p u w → p u z → w ≠ u → z ≠ u → w = z
  nc : ∀ a b c d, p a c → p b d → pos a < pos b → pos b < pos c → pos c < pos d → False

def NC : ∀ n m : ℕ, Part (Fin n) (Fin m) → Prop := fun _ _ p => IsNC p

theorem pos_lt {n m : ℕ} (u : Fin n ⊕ Fin m) : pos u < n + m := by
  rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ <;> simp only [pos] <;> omega

theorem pos_inj {n m : ℕ} {u w : Fin n ⊕ Fin m} (h : pos u = pos w) : u = w := by
  rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases w with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    simp only [pos, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] at h ⊢ <;> omega

theorem pos_swap {n m : ℕ} (u : Fin m ⊕ Fin n) : pos u + pos (Sum.swap u) + 1 = n + m := by
  rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ <;> simp only [pos, Sum.swap_inl, Sum.swap_inr] <;> omega

/-- A non-crossing perfect matching as a fixed-point-free involution `σ` with `p u w ↔ w = u ∨ w = σ u`. -/
theorem IsNC.partnerFun {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p) :
    ∃ σ : Fin n ⊕ Fin m → Fin n ⊕ Fin m,
      (∀ u w, p u w ↔ w = u ∨ w = σ u) ∧ (∀ u, σ u ≠ u) ∧ (∀ u, σ (σ u) = u) := by
  choose σ hσne hσ using hp.partner
  have key : ∀ u w, p u w ↔ w = u ∨ w = σ u := by
    intro u w
    constructor
    · intro h
      by_cases hw : w = u
      · exact Or.inl hw
      · exact Or.inr (hp.two u w (σ u) h (hσ u) hw (hσne u))
    · rintro (rfl | rfl)
      · exact p.refl' _
      · exact hσ u
  refine ⟨σ, key, hσne, fun u => ?_⟩
  have h1 : p (σ u) u := p.symm' (hσ u)
  rcases (key _ _).1 h1 with h | h
  · exact absurd h.symm (hσne u)
  · exact h.symm

theorem isNC_idP (n : ℕ) : IsNC (idP n) := by
  have hr : ∀ u w, idP n u w ↔ idL n u = idL n w := fun _ _ => Iff.rfl
  refine ⟨fun u => ?_, fun u w z h1 h2 h3 h4 => ?_, fun a b c d h1 h2 h3 h4 h5 => ?_⟩
  · rcases u with j | j
    · exact ⟨Sum.inr j, by simp, (hr _ _).2 rfl⟩
    · exact ⟨Sum.inl j, by simp, (hr _ _).2 rfl⟩
  · rw [hr] at h1 h2
    rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases w with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rcases z with ⟨c, hc⟩ | ⟨c, hc⟩ <;>
      simp only [idL, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq,
        reduceCtorEq, not_false_eq_true] at h1 h2 h3 h4 ⊢ <;> omega
  · rw [hr] at h1 h2
    rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rcases c with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rcases d with ⟨d, hd⟩ | ⟨d, hd⟩ <;>
      simp only [idL, pos, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5 <;> omega

section cupTopNC
variable {n m : ℕ}

theorem cupπ_inr_pos (i : ℕ) (hi : i ≤ m) {u : Fin n ⊕ Fin (m + 2)}
    (h : cupπ m i hi u = Sum.inr ()) : pos u = n + m - i ∨ pos u = n + m - i + 1 := by
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact absurd h (by simp [cupπ])
  · simp only [pos]
    rcases Nat.lt_or_ge j i with h1 | h1
    · rw [cupπ_lt m i hi j hj h1] at h; exact absurd h (by simp)
    rcases Nat.lt_or_ge j (i + 2) with h2 | h2
    · omega
    · rw [cupπ_ge m i hi j hj h2] at h; exact absurd h (by simp)

theorem cupπ_inl_pos (i : ℕ) (hi : i ≤ m) {u : Fin n ⊕ Fin (m + 2)} {v : Fin n ⊕ Fin m}
    (h : cupπ m i hi u = Sum.inl v) :
    (pos v < n + m - i ∧ pos u = pos v) ∨ (n + m - i ≤ pos v ∧ pos u = pos v + 2) := by
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩
  · simp only [cupπ, Sum.inl.injEq] at h; subst h; refine Or.inl ⟨?_, rfl⟩; simp only [pos]; omega
  · rcases Nat.lt_or_ge j i with h1 | h1
    · rw [cupπ_lt m i hi j hj h1] at h; simp only [Sum.inl.injEq] at h; subst h
      simp only [pos]; omega
    rcases Nat.lt_or_ge j (i + 2) with h2 | h2
    · rw [cupπ_mid m i hi j hj ⟨h1, h2⟩] at h; exact absurd h (by simp)
    · rw [cupπ_ge m i hi j hj h2] at h; simp only [Sum.inl.injEq] at h; subst h
      simp only [pos]; omega

theorem cupπ_surj_inl (i : ℕ) (hi : i ≤ m) (v : Fin n ⊕ Fin m) :
    ∃ u : Fin n ⊕ Fin (m + 2), cupπ m i hi u = Sum.inl v := by
  rcases v with j | ⟨j, hj⟩
  · exact ⟨Sum.inl j, rfl⟩
  · rcases Nat.lt_or_ge j i with h1 | h1
    · exact ⟨Sum.inr ⟨j, by omega⟩, by rw [cupπ_lt m i hi j (by omega) h1]⟩
    · refine ⟨Sum.inr ⟨j + 2, by omega⟩, ?_⟩
      rw [cupπ_ge m i hi (j + 2) (by omega) (by omega)]; simp

theorem cupπ_other_end (i : ℕ) (hi : i ≤ m) (u : Fin n ⊕ Fin (m + 2)) :
    ∃ w : Fin n ⊕ Fin (m + 2), w ≠ u ∧ cupπ m i hi w = Sum.inr () := by
  have e0 := cupπ_mid (α := Fin n) m i hi i (by omega) ⟨le_refl _, by omega⟩
  have e1 := cupπ_mid (α := Fin n) m i hi (i + 1) (by omega) ⟨by omega, by omega⟩
  by_cases h : (Sum.inr ⟨i, by omega⟩ : Fin n ⊕ Fin (m + 2)) = u
  · refine ⟨Sum.inr ⟨i + 1, by omega⟩, ?_, e1⟩
    rw [← h]; simp
  · exact ⟨_, h, e0⟩

end cupTopNC

theorem IsNC.cup_top {n m : ℕ} (i : ℕ) (hi : i ≤ m) {p : Part (Fin n) (Fin m)} (hp : IsNC p) :
    IsNC (comp (cupP m i) p) := by
  rw [comp_cup m i hi]
  have hr : ∀ u w, (addPt p).comap (cupπ m i hi) u w ↔ addPt p (cupπ m i hi u) (cupπ m i hi w) :=
    fun _ _ => Iff.rfl
  have inj : ∀ u w (v : Fin n ⊕ Fin m), cupπ m i hi u = Sum.inl v → cupπ m i hi w = Sum.inl v → u = w := by
    intro u w v hu hw
    apply pos_inj
    rcases cupπ_inl_pos i hi hu with h1 | h1 <;> rcases cupπ_inl_pos i hi hw with h2 | h2 <;> omega
  refine ⟨fun u => ?_, fun u w z h1 h2 h3 h4 => ?_, fun a b c d h1 h2 h3 h4 h5 => ?_⟩
  · rcases hu : cupπ m i hi u with v | ⟨⟩
    · obtain ⟨w', hw'ne, hw'⟩ := hp.partner v
      obtain ⟨w, hw⟩ := cupπ_surj_inl i hi w'
      refine ⟨w, fun e => hw'ne ?_, ?_⟩
      · rw [e, hu] at hw; exact (Sum.inl_injective hw).symm
      · rw [hr, hu, hw]; exact (addPt_inl_inl _ _ _).2 hw'
    · obtain ⟨w, hne, hw⟩ := cupπ_other_end i hi u
      exact ⟨w, hne, by rw [hr, hu, hw]; try exact addPt_inr_inr _ _ _⟩
  · rw [hr] at h1 h2
    rcases hu : cupπ m i hi u with v | ⟨⟩ <;> rcases hw : cupπ m i hi w with v1 | ⟨⟩ <;>
      rcases hz : cupπ m i hi z with v2 | ⟨⟩ <;> rw [hu, hw] at h1 <;> rw [hu, hz] at h2 <;>
      simp only [addPt_inl_inl, addPt_inl_inr, addPt_inr_inl, addPt_inr_inr] at h1 h2
    · have hv1 : v1 ≠ v := fun e => h3 (inj w u v (e ▸ hw) hu)
      have hv2 : v2 ≠ v := fun e => h4 (inj z u v (e ▸ hz) hu)
      have e := hp.two v v1 v2 h1 h2 hv1 hv2
      subst e
      exact inj w z v1 hw hz
    · apply pos_inj
      have a1 := cupπ_inr_pos i hi hu
      have a2 := cupπ_inr_pos i hi hw
      have a3 := cupπ_inr_pos i hi hz
      have b1 : pos w ≠ pos u := fun e => h3 (pos_inj e)
      have b2 : pos z ≠ pos u := fun e => h4 (pos_inj e)
      omega
  · rw [hr] at h1 h2
    rcases ha : cupπ m i hi a with va | ⟨⟩ <;> rcases hc : cupπ m i hi c with vc | ⟨⟩ <;>
      rw [ha, hc] at h1 <;> simp only [addPt_inl_inl, addPt_inl_inr, addPt_inr_inl, addPt_inr_inr] at h1
    · rcases hb : cupπ m i hi b with vb | ⟨⟩ <;> rcases hd : cupπ m i hi d with vd | ⟨⟩ <;>
        rw [hb, hd] at h2 <;> simp only [addPt_inl_inl, addPt_inl_inr, addPt_inr_inl, addPt_inr_inr] at h2
      · apply hp.nc va vb vc vd h1 h2 <;>
        rcases cupπ_inl_pos i hi ha with k1 | k1 <;> rcases cupπ_inl_pos i hi hb with k2 | k2 <;>
        rcases cupπ_inl_pos i hi hc with k3 | k3 <;> rcases cupπ_inl_pos i hi hd with k4 | k4 <;> omega
      · have := cupπ_inr_pos i hi hb
        have := cupπ_inr_pos i hi hd
        omega
    · have := cupπ_inr_pos i hi ha
      have := cupπ_inr_pos i hi hc
      omega

section capTopNC

private theorem capT_pos_inj {n m : ℕ} {u w : Fin n ⊕ Fin m} (h : pos u = pos w) : u = w := by
  rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases w with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    simp only [pos, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] at h ⊢ <;> omega

private theorem capT_pos {n m : ℕ} (i : ℕ) (hi : i ≤ m) (v : Fin n ⊕ Fin m) :
    (pos v < n + m - i ∧ pos (Sum.map id (skip m i) v) = pos v) ∨
    (n + m - i ≤ pos v ∧ pos (Sum.map id (skip m i) v) = pos v + 2) := by
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩
  · left; exact ⟨show j < n + m - i by omega, rfl⟩
  · by_cases h : j < i
    · right
      have e : skip m i ⟨j, hj⟩ = ⟨j, by omega⟩ := by simp [skip, h]
      simp only [Sum.map_inr, e, pos]; omega
    · left
      have e : skip m i ⟨j, hj⟩ = ⟨j + 2, by omega⟩ := by simp [skip, h]
      simp only [Sum.map_inr, e, pos]; omega

private theorem capT_cover {n m : ℕ} (i : ℕ) (hi : i ≤ m) (x : Fin n ⊕ Fin (m + 2)) :
    x = Sum.inr ⟨i, by omega⟩ ∨ x = Sum.inr ⟨i + 1, by omega⟩ ∨ ∃ v, Sum.map id (skip m i) v = x := by
  rcases x with j | ⟨j, hj⟩
  · exact Or.inr (Or.inr ⟨Sum.inl j, rfl⟩)
  · rcases Nat.lt_or_ge j i with h | h
    · refine Or.inr (Or.inr ⟨Sum.inr ⟨j, by omega⟩, ?_⟩); simp [skip, h]
    · rcases Nat.lt_or_ge j (i + 2) with h' | h'
      · by_cases h'' : j = i
        · subst h''; exact Or.inl rfl
        · refine Or.inr (Or.inl ?_); simp only [Sum.inr.injEq, Fin.mk.injEq]; omega
      · refine Or.inr (Or.inr ⟨Sum.inr ⟨j - 2, by omega⟩, ?_⟩)
        have h3 : ¬ (j - 2 < i) := by omega
        simp only [Sum.map_inr, skip, h3, if_false, Sum.inr.injEq, Fin.mk.injEq]; omega

/-- A rerouted arc `x ~ e`, `e' ~ z` (`e, e'` adjacent) cannot interleave with a plain arc `y ~ w`. -/
private theorem capT_Rr {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p) {x e e' z y w : Fin n ⊕ Fin m}
    (P : ℕ) (h1 : p x e) (h2 : p e' z) (h3 : p y w)
    (he : (pos e = P ∧ pos e' = P + 1) ∨ (pos e = P + 1 ∧ pos e' = P))
    (hx : pos x < P ∨ P + 1 < pos x) (hz : pos z < P ∨ P + 1 < pos z)
    (hy : pos y < P ∨ P + 1 < pos y) (hw : pos w < P ∨ P + 1 < pos w)
    (hI : (pos x < pos y ∧ pos y < pos z ∧ pos z < pos w) ∨
      (pos y < pos x ∧ pos x < pos w ∧ pos w < pos z)) : False := by
  have h1s := p.symm' h1
  have h2s := p.symm' h2
  rcases he with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hI with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hx with _ | _ <;> rcases hy with _ | _ <;> rcases hz with _ | _ <;> rcases hw with _ | _ <;>
    first
    | omega
    | exact hp.nc x y e w h1 h3 (by omega) (by omega) (by omega)
    | exact hp.nc y z w e' h3 h2s (by omega) (by omega) (by omega)
    | exact hp.nc e' y z w h2 h3 (by omega) (by omega) (by omega)
    | exact hp.nc y e' w z h3 h2 (by omega) (by omega) (by omega)
    | exact hp.nc y x w e h3 h1 (by omega) (by omega) (by omega)
    | exact hp.nc e y x w h1s h3 (by omega) (by omega) (by omega)

end capTopNC

theorem IsNC.cap_top {n m : ℕ} (i : ℕ) (hi : i ≤ m) {p : Part (Fin n) (Fin (m + 2))} (hp : IsNC p) :
    IsNC (comp (capP m i) p) := by
  have hr : ∀ u w, comp (capP m i) p u w ↔
      p (Sum.map id (skip m i) u) (Sum.map id (skip m i) w) ∨
      (p (Sum.map id (skip m i) u) (Sum.inr ⟨i, by omega⟩) ∧
        p (Sum.inr ⟨i + 1, by omega⟩) (Sum.map id (skip m i) w)) ∨
      (p (Sum.map id (skip m i) u) (Sum.inr ⟨i + 1, by omega⟩) ∧
        p (Sum.inr ⟨i, by omega⟩) (Sum.map id (skip m i) w)) := by
    intro u w; rw [comp_cap m i hi]; exact sup_pairS_iff _ _ _ _ _
  have ta : pos (Sum.inr ⟨i, by omega⟩ : Fin n ⊕ Fin (m + 2)) = n + m - i + 1 := by
    simp only [pos]; omega
  have tb : pos (Sum.inr ⟨i + 1, by omega⟩ : Fin n ⊕ Fin (m + 2)) = n + m - i := by
    simp only [pos]; omega
  have hna : ∀ v : Fin n ⊕ Fin m, Sum.map id (skip m i) v ≠ Sum.inr ⟨i, by omega⟩ := by
    intro v e; have := congrArg pos e; have := capT_pos i hi v; omega
  have hnb : ∀ v : Fin n ⊕ Fin m, Sum.map id (skip m i) v ≠ Sum.inr ⟨i + 1, by omega⟩ := by
    intro v e; have := congrArg pos e; have := capT_pos i hi v; omega
  have hab : (Sum.inr ⟨i, by omega⟩ : Fin n ⊕ Fin (m + 2)) ≠ Sum.inr ⟨i + 1, by omega⟩ := by
    intro e; have := congrArg pos e; omega
  have hinj : ∀ v w : Fin n ⊕ Fin m, Sum.map id (skip m i) v = Sum.map id (skip m i) w → v = w := by
    intro v w e; apply capT_pos_inj; have := congrArg pos e
    have := capT_pos i hi v; have := capT_pos i hi w; omega
  refine ⟨fun u => ?_, fun u w z h1 h2 h3 h4 => ?_, fun c1 c2 c3 c4 h1 h2 o1 o2 o3 => ?_⟩
  · -- partner
    obtain ⟨y, hyne, hy⟩ := hp.partner (Sum.map id (skip m i) u)
    rcases capT_cover i hi y with rfl | rfl | ⟨w, rfl⟩
    · obtain ⟨y', hy'ne, hy'⟩ := hp.partner (Sum.inr ⟨i + 1, by omega⟩)
      rcases capT_cover i hi y' with rfl | rfl | ⟨w, rfl⟩
      · exact absurd (hp.two _ _ _ (p.symm' hy) (p.symm' hy') (hna u) hab.symm) (hnb u)
      · exact absurd rfl hy'ne
      · refine ⟨w, fun e => ?_, (hr u w).2 (Or.inr (Or.inl ⟨hy, hy'⟩))⟩
        rw [e] at hy'
        exact hab (hp.two _ _ _ hy (p.symm' hy') hyne (hnb u).symm)
    · obtain ⟨y', hy'ne, hy'⟩ := hp.partner (Sum.inr ⟨i, by omega⟩)
      rcases capT_cover i hi y' with rfl | rfl | ⟨w, rfl⟩
      · exact absurd rfl hy'ne
      · exact absurd (hp.two _ _ _ (p.symm' hy) (p.symm' hy') (hnb u) hab) (hna u)
      · refine ⟨w, fun e => ?_, (hr u w).2 (Or.inr (Or.inr ⟨hy, hy'⟩))⟩
        rw [e] at hy'
        exact hab (hp.two _ _ _ (p.symm' hy') hy (hna u).symm hyne)
    · exact ⟨w, fun e => hyne (by rw [e]), (hr u w).2 (Or.inl hy)⟩
  · -- two
    rw [hr] at h1 h2
    have n3 : Sum.map id (skip m i) w ≠ Sum.map id (skip m i) u := fun e => h3 (hinj _ _ e)
    have n4 : Sum.map id (skip m i) z ≠ Sum.map id (skip m i) u := fun e => h4 (hinj _ _ e)
    apply hinj
    rcases h1 with h1 | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact hp.two _ _ _ h1 h2 n3 n4
    · exact absurd (hp.two _ _ _ h1 h2 n3 (hna u).symm) (hna w)
    · exact absurd (hp.two _ _ _ h1 h2 n3 (hnb u).symm) (hnb w)
    · exact absurd (hp.two _ _ _ h2 h1 n4 (hna u).symm) (hna z)
    · exact hp.two _ _ _ h1' h2' (hnb w) (hnb z)
    · exact absurd (hp.two _ _ _ h1 h2 (hna u).symm (hnb u).symm) hab
    · exact absurd (hp.two _ _ _ h2 h1 n4 (hnb u).symm) (hnb z)
    · exact absurd (hp.two _ _ _ h2 h1 (hna u).symm (hnb u).symm) hab
    · exact hp.two _ _ _ h1' h2' (hna w) (hna z)
  · -- nc
    rw [hr] at h1 h2
    have t1 := capT_pos i hi c1
    have t2 := capT_pos i hi c2
    have t3 := capT_pos i hi c3
    have t4 := capT_pos i hi c4
    have ne12 : c1 ≠ c2 := fun e => by rw [e] at o1; omega
    have ne23 : c2 ≠ c3 := fun e => by rw [e] at o2; omega
    rcases h1 with h1 | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact hp.nc _ _ _ _ h1 h2 (by omega) (by omega) (by omega)
    · exact capT_Rr hp (n + m - i) h2 h2' h1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact capT_Rr hp (n + m - i) h2 h2' h1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact capT_Rr hp (n + m - i) h1 h1' h2 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact ne12 (hinj _ _ (hp.two _ _ _ (p.symm' h1) (p.symm' h2) (hna c1) (hna c2)))
    · exact ne23.symm (hinj _ _ (hp.two _ _ _ h1' (p.symm' h2) (hnb c3) (hnb c2)))
    · exact capT_Rr hp (n + m - i) h1 h1' h2 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · exact ne23.symm (hinj _ _ (hp.two _ _ _ h1' (p.symm' h2) (hna c3) (hna c2)))
    · exact ne12 (hinj _ _ (hp.two _ _ _ (p.symm' h1) (p.symm' h2) (hnb c1) (hnb c2)))

theorem IsNC.dual {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p) : IsNC (dual p) := by
  have hr : ∀ u w, (JonesRec.TLC.Match.dual p) u w ↔ p (Sum.swap u) (Sum.swap w) := fun _ _ => Iff.rfl
  refine ⟨fun u => ?_, fun u w z h1 h2 h3 h4 => ?_, fun a b c d h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨w, hne, hw⟩ := hp.partner (Sum.swap u)
    refine ⟨Sum.swap w, fun e => hne ?_, ?_⟩
    · rw [← e, Sum.swap_swap]
    · rw [hr, Sum.swap_swap]; exact hw
  · have sinj : ∀ {x y : Fin m ⊕ Fin n}, Sum.swap x = Sum.swap y → x = y := fun e => by
      simpa using congrArg Sum.swap e
    rw [hr] at h1 h2
    have := hp.two _ _ _ h1 h2 (fun e => h3 (sinj e)) (fun e => h4 (sinj e))
    exact sinj this
  · rw [hr] at h1 h2
    have := pos_swap a; have := pos_swap b; have := pos_swap c; have := pos_swap d
    exact hp.nc _ _ _ _ (p.symm' h2) (p.symm' h1) (by omega) (by omega) (by omega)

theorem Reach.isNC {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : Reach n m p) : IsNC p := by
  induction hp with
  | id => exact isNC_idP _
  | cup i hi _ ih => exact ih.cup_top i hi
  | cap i hi _ ih => exact ih.cap_top i hi

/-- Loop-free generation: cups on top, caps underneath (neither closes a loop). -/
inductive LF : ∀ n m : ℕ, Part (Fin n) (Fin m) → Prop
  | id (n : ℕ) : LF n n (idP n)
  | cup {n m : ℕ} (i : ℕ) (hi : i ≤ m) {p : Part (Fin n) (Fin m)} : LF n m p → LF n (m + 2) (comp (cupP m i) p)
  | capB {n m : ℕ} (i : ℕ) (hi : i ≤ n) {p : Part (Fin n) (Fin m)} : LF n m p → LF (n + 2) m (comp p (capP n i))

theorem LF.reach {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : LF n m p) : Reach n m p := by
  induction hp with
  | id => exact Reach.id _
  | cup i hi _ ih => exact Reach.cup i hi ih
  | capB i hi _ ih => exact ih.comp' (admissible_reach.cap _ i hi)

/-! ### Peeling an innermost arc -/
theorem LF.dual {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : LF n m p) : LF m n (dual p) := by
  induction hp with
  | id => rw [dual_idP]; exact LF.id _
  | cup i hi _ ih => rw [dual_comp, dual_cupP]; exact LF.capB i hi ih
  | capB i hi _ ih => rw [dual_comp, dual_capP]; exact LF.cup i hi ih

private theorem u11_pos_inl {n m : ℕ} (j : Fin n) : pos (Sum.inl j : Fin n ⊕ Fin m) = j := rfl
private theorem u11_pos_inr {n m : ℕ} (j : Fin m) : pos (Sum.inr j : Fin n ⊕ Fin m) = n + m - 1 - j := rfl

private theorem u11_adj_aux {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p) :
    ∀ (g a b : ℕ) (ha : a < m) (hb : b < m), a < b → b - a ≤ g →
      p (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩) →
      ∃ (l : ℕ) (hl : l + 1 < m), p (Sum.inr ⟨l, by omega⟩) (Sum.inr ⟨l + 1, hl⟩) := by
  intro g
  induction g with
  | zero => intro a b ha hb hab hg; omega
  | succ g ih =>
    intro a b ha hb hab hg h
    by_cases hb1 : b = a + 1
    · subst hb1; exact ⟨a, hb, h⟩
    · obtain ⟨w, hw, hpw⟩ := hp.partner (Sum.inr ⟨a + 1, by omega⟩)
      rcases w with ⟨e, he⟩ | ⟨d, hd⟩
      · exfalso
        exact hp.nc (Sum.inl ⟨e, he⟩) (Sum.inr ⟨b, hb⟩) (Sum.inr ⟨a + 1, by omega⟩) (Sum.inr ⟨a, ha⟩)
          (p.symm' hpw) (p.symm' h)
          (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)
          (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)
          (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)
      · have hda1 : d ≠ a + 1 := fun e => hw (by subst e; rfl)
        rcases lt_trichotomy d a with hda | hda | hda
        · exfalso
          exact hp.nc (Sum.inr ⟨b, hb⟩) (Sum.inr ⟨a + 1, by omega⟩) (Sum.inr ⟨a, ha⟩) (Sum.inr ⟨d, hd⟩)
            (p.symm' h) hpw
            (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)
            (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)
            (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)
        · exfalso
          subst hda
          have e := hp.two _ _ _ (p.symm' hpw) h
            (by simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]; omega)
            (by simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]; omega)
          simp only [Sum.inr.injEq, Fin.mk.injEq] at e; omega
        · rcases lt_trichotomy d b with hdb | hdb | hdb
          · exact ih (a + 1) d (by omega) hd (by omega) (by omega) hpw
          · exfalso
            subst hdb
            have e := hp.two _ _ _ (p.symm' hpw) (p.symm' h)
              (by simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]; omega)
              (by simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]; omega)
            simp only [Sum.inr.injEq, Fin.mk.injEq] at e; omega
          · exfalso
            exact hp.nc (Sum.inr ⟨d, hd⟩) (Sum.inr ⟨b, hb⟩) (Sum.inr ⟨a + 1, by omega⟩) (Sum.inr ⟨a, ha⟩)
              (p.symm' hpw) (p.symm' h)
              (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)
              (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)
              (by simp only [u11_pos_inl, u11_pos_inr, Fin.val_mk]; omega)

theorem IsNC.adj_top {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p) {j j' : Fin m} (hne : j ≠ j')
    (h : p (Sum.inr j) (Sum.inr j')) :
    ∃ (l : ℕ) (hl : l + 1 < m), p (Sum.inr ⟨l, by omega⟩) (Sum.inr ⟨l + 1, hl⟩) := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨j', hj'⟩ := j'
  have hne' : j ≠ j' := fun e => hne (by subst e; rfl)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact u11_adj_aux hp _ j j' hj hj' hlt le_rfl h
  · exact u11_adj_aux hp _ j' j hj' hj hlt le_rfl (p.symm' h)

private theorem u11_skip_val (m l : ℕ) (k : Fin m) :
    (skip m l k : ℕ) = if (k : ℕ) < l then (k : ℕ) else k + 2 := by
  unfold skip; split_ifs <;> rfl

private theorem u11_cupπ_cases {n m l : ℕ} (hl : l ≤ m) (u : Fin n ⊕ Fin (m + 2)) :
    (cupπ m l hl u = Sum.inr () ∧ ∃ (j : ℕ) (hj : j < m + 2), u = Sum.inr ⟨j, hj⟩ ∧ l ≤ j ∧ j < l + 2) ∨
    ∃ v, cupπ m l hl u = Sum.inl v ∧ Sum.map id (skip m l) v = u := by
  rcases u with a | ⟨j, hj⟩
  · right; exact ⟨Sum.inl a, rfl, rfl⟩
  · by_cases h1 : j < l
    · right
      refine ⟨Sum.inr ⟨j, by omega⟩, cupπ_lt m l hl j hj h1, ?_⟩
      simp only [Sum.map_inr, Sum.inr.injEq]
      apply Fin.ext; rw [u11_skip_val]; simp only [Fin.val_mk]; split_ifs <;> omega
    · by_cases h2 : j < l + 2
      · left; exact ⟨cupπ_mid m l hl j hj ⟨by omega, h2⟩, j, hj, rfl, by omega, h2⟩
      · right
        refine ⟨Sum.inr ⟨j - 2, by omega⟩, cupπ_ge m l hl j hj (by omega), ?_⟩
        simp only [Sum.map_inr, Sum.inr.injEq]
        apply Fin.ext; rw [u11_skip_val]; simp only [Fin.val_mk]; split_ifs <;> omega

theorem peel_top {n m : ℕ} {p : Part (Fin n) (Fin (m + 2))} (hp : IsNC p) (l : ℕ) (hl : l ≤ m)
    (h : p (Sum.inr ⟨l, by omega⟩) (Sum.inr ⟨l + 1, by omega⟩)) :
    comp (cupP m l) (comp (capP m l) p) = p := by
  have hle : pairS (Sum.inr ⟨l, by omega⟩ : Fin n ⊕ Fin (m + 2)) (Sum.inr ⟨l + 1, by omega⟩) ≤ p :=
    Setoid.eqvGen_le fun u w ⟨hu, hw⟩ => by subst hu hw; exact h
  rw [comp_cap m l hl, sup_eq_left.2 hle, comp_cup m l hl]
  have hne : ∀ (v : Fin n ⊕ Fin m) (k : ℕ) (hk : k < m + 2), l ≤ k → k < l + 2 →
      Sum.map id (skip m l) v ≠ (Sum.inr ⟨k, hk⟩ : Fin n ⊕ Fin (m + 2)) := by
    intro v k hk hk1 hk2 e
    rcases v with v | v
    · simp at e
    · simp only [Sum.map_inr, Sum.inr.injEq, Fin.ext_iff, u11_skip_val, Fin.val_mk] at e
      split_ifs at e <;> omega
  have hend : ∀ (j : ℕ) (hj : j < m + 2), l ≤ j → j < l + 2 → ∀ v,
      ¬ p (Sum.inr ⟨j, hj⟩) (Sum.map id (skip m l) v) := by
    intro j hj h1 h2 v hv
    obtain rfl | rfl : j = l ∨ j = l + 1 := by omega
    · have e := hp.two _ _ _ h hv (by simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]; omega)
        (hne v j hj h1 h2)
      exact hne v (j + 1) (by omega) (by omega) (by omega) e.symm
    · have e := hp.two _ _ _ (p.symm' h) hv (by simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]; omega)
        (hne v (l + 1) hj h1 h2)
      exact hne v l (by omega) (by omega) (by omega) e.symm
  ext u w
  rw [Setoid.comap_rel]
  rcases u11_cupπ_cases hl u with ⟨hu, j, hj, rfl, hj1, hj2⟩ | ⟨v, hu, rfl⟩ <;>
    rcases u11_cupπ_cases hl w with ⟨hw, j', hj', rfl, hj1', hj2'⟩ | ⟨v', hw, rfl⟩ <;>
    rw [hu, hw]
  · simp only [addPt_inr_inr, true_iff]
    obtain rfl | rfl : l = j ∨ j = l + 1 := by omega
    all_goals obtain rfl | rfl : l = j' ∨ j' = l + 1 := by omega
    all_goals first | exact p.refl' _ | exact h | exact p.symm' h
  · simp only [addPt_inr_inl, false_iff]
    exact hend j hj hj1 hj2 v'
  · simp only [addPt_inl_inr, false_iff]
    exact fun h' => hend j' hj' hj1' hj2' v (p.symm' h')
  · rw [addPt_inl_inl, Setoid.comap_rel]

private theorem u11_bot_partner {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p)
    (hb : ∀ j j' : Fin n, j ≠ j' → ¬ p (Sum.inl j) (Sum.inl j')) :
    ∀ j : Fin n, ∃ k : Fin m, p (Sum.inl j) (Sum.inr k) := by
  intro j
  obtain ⟨w, hw, hpw⟩ := hp.partner (Sum.inl j)
  rcases w with w | k
  · exact absurd hpw (hb j w (fun e => hw (by rw [e])))
  · exact ⟨k, hpw⟩

theorem IsNC.noArc_card {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p)
    (ht : ∀ j j' : Fin m, j ≠ j' → ¬ p (Sum.inr j) (Sum.inr j'))
    (hb : ∀ j j' : Fin n, j ≠ j' → ¬ p (Sum.inl j) (Sum.inl j')) : n = m := by
  have h2 : ∀ k : Fin m, ∃ j : Fin n, p (Sum.inl j) (Sum.inr k) := by
    intro k
    obtain ⟨w, hw, hpw⟩ := hp.partner (Sum.inr k)
    rcases w with j | w
    · exact ⟨j, p.symm' hpw⟩
    · exact absurd hpw (ht k w (fun e => hw (by rw [e])))
  choose τ hτ using u11_bot_partner hp hb
  choose σ hσ using h2
  apply le_antisymm
  · refine Fin.le_of_injective τ (fun a b e => ?_)
    by_contra hne
    have hb' : p (Sum.inl b) (Sum.inr (τ a)) := by rw [e]; exact hτ b
    exact hb a b hne (p.trans' (hτ a) (p.symm' hb'))
  · refine Fin.le_of_injective σ (fun a b e => ?_)
    by_contra hne
    have ha' : p (Sum.inl (σ b)) (Sum.inr a) := by rw [← e]; exact hσ a
    exact ht a b hne (p.trans' (p.symm' ha') (hσ b))

theorem IsNC.noArc_eq_idP {n : ℕ} {p : Part (Fin n) (Fin n)} (hp : IsNC p)
    (ht : ∀ j j' : Fin n, j ≠ j' → ¬ p (Sum.inr j) (Sum.inr j'))
    (hb : ∀ j j' : Fin n, j ≠ j' → ¬ p (Sum.inl j) (Sum.inl j')) : p = idP n := by
  choose τ hτ using u11_bot_partner hp hb
  have hinj : Injective τ := by
    intro a b e
    by_contra hne
    have hb' : p (Sum.inl b) (Sum.inr (τ a)) := by rw [e]; exact hτ b
    exact hb a b hne (p.trans' (hτ a) (p.symm' hb'))
  have hmono : StrictMono τ := by
    intro a b hab
    rcases lt_trichotomy (τ a) (τ b) with h | h | h
    · exact h
    · exact absurd (hinj h) (ne_of_lt hab)
    · exfalso
      have hab' : (a : ℕ) < b := hab
      have h' : (τ b : ℕ) < τ a := h
      have := b.isLt
      have := (τ a).isLt
      exact hp.nc (Sum.inl a) (Sum.inl b) (Sum.inr (τ a)) (Sum.inr (τ b)) (hτ a) (hτ b)
        (by simp only [u11_pos_inl, u11_pos_inr]; omega)
        (by simp only [u11_pos_inl, u11_pos_inr]; omega)
        (by simp only [u11_pos_inl, u11_pos_inr]; omega)
  have hid : ∀ j, τ j = j := fun j => Fin.ext
    (Fin.coe_orderIso_apply (StrictMono.orderIsoOfSurjective τ hmono (Finite.surjective_of_injective hinj)) j)
  have hj : ∀ j : Fin n, p (Sum.inl j) (Sum.inr j) := fun j => by
    have := hτ j; rwa [hid j] at this
  have hi : ∀ (j k : Fin n), p (Sum.inl j) (Sum.inr k) ↔ j = k := by
    intro j k
    constructor
    · intro h
      have e := hp.two _ _ _ (hj j) h (by simp) (by simp)
      simp only [Sum.inr.injEq] at e; exact e
    · rintro rfl; exact hj j
  ext u w
  rw [idP_apply]
  rcases u with j | j <;> rcases w with k | k <;> simp only [idL, Sum.elim_inl, Sum.elim_inr]
  · constructor
    · intro h; by_contra hne; exact hb j k (fun e => hne (by rw [e])) h
    · intro h; obtain rfl := Fin.ext h; exact p.refl' _
  · rw [hi, Fin.ext_iff]
  · rw [show p (Sum.inr j) (Sum.inl k) ↔ p (Sum.inl k) (Sum.inr j) from ⟨p.symm', p.symm'⟩, hi, Fin.ext_iff]
    exact eq_comm
  · constructor
    · intro h; by_contra hne; exact ht j k (fun e => hne (by rw [e])) h
    · intro h; obtain rfl := Fin.ext h; exact p.refl' _

private theorem u11_lf_top (N : ℕ)
    (IH : ∀ N' < N, ∀ (n m : ℕ), n + m = N' → ∀ p : Part (Fin n) (Fin m), IsNC p → LF n m p)
    {n m : ℕ} (hN : n + m = N) (p : Part (Fin n) (Fin m)) (hp : IsNC p) {j j' : Fin m} (hne : j ≠ j')
    (h : p (Sum.inr j) (Sum.inr j')) : LF n m p := by
  obtain ⟨l, hl, hl'⟩ := hp.adj_top hne h
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hq : IsNC (comp (capP m' l) p) := hp.cap_top l (by omega)
  have hLF := IH (n + m') (by omega) n m' rfl _ hq
  have := LF.cup l (by omega) hLF
  rwa [peel_top hp l (by omega) hl'] at this

/-- **Peeling an innermost arc** (the combinatorial heart of phase 2). -/
theorem IsNC.lf : ∀ (N n m : ℕ) (hN : n + m = N) (p : Part (Fin n) (Fin m)), IsNC p → LF n m p := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro n m hN p hp
    by_cases ht : ∃ j j' : Fin m, j ≠ j' ∧ p (Sum.inr j) (Sum.inr j')
    · obtain ⟨j, j', hne, h⟩ := ht
      exact u11_lf_top N IH hN p hp hne h
    · by_cases hb : ∃ j j' : Fin n, j ≠ j' ∧ p (Sum.inl j) (Sum.inl j')
      · obtain ⟨j, j', hne, h⟩ := hb
        have hd : LF m n (JonesRec.TLC.Match.dual p) :=
          u11_lf_top N IH (show m + n = N by omega) (JonesRec.TLC.Match.dual p) hp.dual (j := j) (j' := j') hne h
        have := hd.dual
        rwa [dual_dual] at this
      · have ht' : ∀ j j' : Fin m, j ≠ j' → ¬ p (Sum.inr j) (Sum.inr j') :=
          fun j j' hne h => ht ⟨j, j', hne, h⟩
        have hb' : ∀ j j' : Fin n, j ≠ j' → ¬ p (Sum.inl j) (Sum.inl j') :=
          fun j j' hne h => hb ⟨j, j', hne, h⟩
        obtain rfl := hp.noArc_card ht' hb'
        rw [hp.noArc_eq_idP ht' hb']
        exact LF.id _

theorem reach_iff_nc {n m : ℕ} (p : Part (Fin n) (Fin m)) : Reach n m p ↔ IsNC p :=
  ⟨Reach.isNC, fun h => (IsNC.lf _ n m rfl p h).reach⟩

theorem admissible_nc : Admissible NC where
  id n := (admissible_reach.id n).isNC
  cup n i h := (admissible_reach.cup n i h).isNC
  cap n i h := (admissible_reach.cap n i h).isNC
  comp hx hy := (((reach_iff_nc _).2 hx).comp' ((reach_iff_nc _).2 hy)).isNC
  wr hp := ((reach_iff_nc _).2 hp).wr'.isNC

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.Match.IsNC.cup_top
#print axioms JonesRec.TLC.Match.IsNC.cap_top
#print axioms JonesRec.TLC.Match.IsNC.lf
#print axioms JonesRec.TLC.Match.reach_iff_nc
#print axioms JonesRec.TLC.Match.admissible_nc
