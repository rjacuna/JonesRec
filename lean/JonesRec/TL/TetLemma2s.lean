import JonesRec.TL.TetPlanar

/-!
# MV Lemma 2, the two `PVs` forms (plan §4.2 forms (2), (6) and their zero variants)

* `PVs_cup_aLast`: a cup on the last two strands of the `a`-leg of `Vs(m+1, n, p+1)` (the `a` box missing its
  last strand) is `lam p m • PVs(m, n+1, p)`;
* `PVs_cup_bFirst`: a cup on the first two strands of the `b`-leg of `Vs(m+1, n+1, p)` (the `b` box missing its
  first strand) is `lam n m • PVs(m, n, p+1)`;
* `PVs_cup_aLast_p0`, `PVs_cup_bFirst_n0`: the zero variants (corner colour `0`).

These hold for every `TLCat` (no dagger). The proofs are the mirror images of the `PV` forms: the **opposite
category** `T.opCat` (`Hom' n m = Hom m n`, cups and caps exchanged, same `tr`) is a `TLCat`; its letters, its
Jones–Wenzl idempotents and hence its padded vertex are those of `T`, with the vertex and its dual exchanged
(`opCat_f`, `opCat_fsh`, `opCat_cupsG`, `opCat_PV`). The `PV` forms (3) and (5) are proved here for an arbitrary
`TLCat` (MV's induction on the turned strand's corner, generalised over the unboxed inner arcs) and read in `T.opCat`.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

open JW

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### The opposite Temperley–Lieb category -/

/-- **The opposite category**: `Hom' n m = Hom m n`, `comp' x y = comp y x`, cups and caps exchanged. -/
def opCat : TLCat.{u} K where
  Hom n m := T.Hom m n
  acg n m := T.acg m n
  mod n m := T.mod m n
  comp x y := T.comp y x
  id n := T.id n
  wr x := T.wr x
  cup n i := T.cap n i
  cap n i := T.cup n i
  δ := T.δ
  tr n := T.tr n
  comp_assoc x y z := (T.comp_assoc z y x).symm
  id_comp x := T.comp_id x
  comp_id x := T.id_comp x
  comp_add_left x y z := T.comp_add_right z x y
  comp_add_right x y z := T.comp_add_left y z x
  comp_smul_left c x z := T.comp_smul_right c z x
  comp_smul_right c x z := T.comp_smul_left c z x
  wr_comp x y := T.wr_comp y x
  wr_id := T.wr_id
  wr_add := T.wr_add
  wr_smul := T.wr_smul
  wr_cup n i h := T.wr_cap n i h
  wr_cap n i h := T.wr_cup n i h
  loop n i h := T.loop n i h
  zig n i h := T.zag n i h
  zag n i h := T.zig n i h
  cap_cap n i k h := T.cup_cup n i k h
  cup_cup n i k h := T.cap_cap n i k h
  cap_cup n i k h := T.cup_cap n i k h
  cup_cap n i k h := T.cap_cup n i k h
  tr_comp x y := T.tr_comp y x
  tr_zero := T.tr_zero
  tr_wr := T.tr_wr
  tr_wr_e n x := by
    show T.tr (n + 2) (T.comp (T.comp (T.cup n n) (T.cap n n)) (T.wr x)) = T.tr (n + 1) x
    rw [T.tr_comp, T.tr_wr_e]

@[simp] theorem opCat_δ : T.opCat.δ = T.δ := rfl

theorem opCat_comp {n m k : ℕ} (x : T.opCat.Hom m k) (y : T.opCat.Hom n m) :
    T.opCat.comp x y = (T.comp (y : T.Hom m n) (x : T.Hom k m) : T.Hom k n) := rfl

theorem opCat_e (n i : ℕ) : (T.opCat.e n i : T.Hom n n) = T.e n i := by
  rcases n with _ | _ | n <;> rfl

/-- Two Temperley–Lieb structures with the same letters, one on `T.opCat.End n` and one on `T.End n`, have the
same Jones–Wenzl idempotents (Wenzl's recursion is palindromic). -/
theorem opCat_JWf {n : ℕ} (S' : JW.TL K (T.opCat.End n)) (S : JW.TL K (T.End n)) (hδ : S'.δ = S.δ)
    (he : ∀ i, (S'.e i : T.Hom n n) = S.e i) :
    ∀ m, @Eq (T.Hom n n) (JW.f (R := T.opCat.End n) S' m) (JW.f (R := T.End n) S m)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    have ih := opCat_JWf S' S hδ he (m + 1)
    rw [JW.f_add_two, JW.f_add_two, hδ]
    show @HSub.hSub (T.Hom n n) (T.Hom n n) (T.Hom n n) _ (JW.f (R := T.opCat.End n) S' (m + 1))
        ((Δ S.δ m / Δ S.δ (m + 1)) • T.comp (JW.f (R := T.opCat.End n) S' (m + 1))
          (T.comp (S'.e (m + 1) : T.Hom n n) (JW.f (R := T.opCat.End n) S' (m + 1)))) = _
    rw [ih, he, ← T.comp_assoc]
    rfl

theorem opCat_f (n m : ℕ) : (T.opCat.f n m : T.Hom n n) = T.f n m :=
  T.opCat_JWf (T.opCat.tl n) (T.tl n) rfl (fun i => T.opCat_e n i) m

theorem opCat_fsh (n k m : ℕ) : (T.opCat.fsh n k m : T.Hom n n) = T.fsh n k m :=
  T.opCat_JWf (T.opCat.tlShift n k) (T.tlShift n k) rfl (fun i => T.opCat_e n (k + i)) m

theorem opCat_ff (N a b : ℕ) (hab : a + b ≤ N) : (T.opCat.ff N a b : T.Hom N N) = T.ff N a b := by
  show T.comp (T.opCat.fsh N a b : T.Hom N N) (T.opCat.f N a : T.Hom N N) = _
  rw [T.opCat_f, T.opCat_fsh, ← T.mul_def, ff, T.f_comm_fsh N a a b le_rfl hab]

theorem opCat_cupsG (C q : ℕ) : ∀ m, (T.opCat.cupsG C q m : T.Hom (C + 2 * m) C) = T.capsG C q m
  | 0 => rfl
  | m + 1 => by
    show T.comp (T.opCat.cupsG C q m : T.Hom (C + 2 * m) C) (T.cap (C + 2 * m) (q + m)) = _
    rw [opCat_cupsG C q m]; rfl

theorem opCat_PV (C p m a b c : ℕ) (hab : a + b ≤ C + 2 * m) :
    (T.opCat.PV C p m a b c : T.Hom (C + 2 * m) C) = T.PVs C p m a b c := by
  show T.comp (T.comp (T.opCat.f C c : T.Hom C C) (T.opCat.cupsG C p m : T.Hom (C + 2 * m) C))
      (T.opCat.ff (C + 2 * m) a b : T.Hom (C + 2 * m) (C + 2 * m)) = _
  rw [T.opCat_f, T.opCat_cupsG, T.opCat_ff _ _ _ hab, T.comp_assoc]; rfl

/-! ### The `PV`-side forms (3) and (5), for an arbitrary `TLCat` -/

/-- A cap on the last input strand before nested cups and the left end of the outermost arc straightens it. -/
theorem l2s_capL_outer (C q M : ℕ) (hq : q + 1 ≤ C) :
    T.comp (T.cap (C + 2 * M) q) (T.cupsG C (q + 1) (M + 1)) = T.cupsG C q M := by
  induction M with
  | zero =>
    show T.comp (T.cap C q) (T.comp (T.cup C (q + 1)) (T.id C)) = T.id C
    rw [T.comp_id]; exact T.zig' C q hq
  | succ M ih =>
    show T.comp (T.cap (C + 2 * M + 2) q)
        (T.comp (T.cup (C + 2 * M + 2) (q + 1 + (M + 1))) (T.cupsG C (q + 1) (M + 1))) =
      T.comp (T.cup (C + 2 * M) (q + M)) (T.cupsG C q M)
    have hcc := T.cup_cap (C + 2 * M) q M (by omega)
    rw [show q + 2 + M = q + 1 + (M + 1) by omega] at hcc
    rw [← T.comp_assoc, hcc, T.comp_assoc, ih]

/-- **Term 1 at the `a`-leg**: a cap on the left ends of two adjacent arcs, above a box on the first `a` strands
and the `b` box covering all right ends, vanishes (the two arcs make a turnback into the `b` box). -/
theorem l2s_T1a (C q M a b : ℕ) (hq : q ≤ a) (ha : a + 2 ≤ q + M + 1) (hb : q + M + 1 - a ≤ b)
    (hbC : q + (M + 1) + b ≤ C + 2 * (M + 1)) (hC : q ≤ C) (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) :
    T.comp (T.cap (C + 2 * M) a) (T.comp (T.f (C + 2 * (M + 1)) a * T.fsh (C + 2 * (M + 1)) (q + (M + 1)) b)
      (T.cupsG C q (M + 1))) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = q + M + 1 - a := ⟨_, rfl⟩
  have hδ : T.δ ≠ 0 := hΔ 1 (by omega)
  have habs : T.fsh (C + 2 * (M + 1)) (q + (M + 1)) b * T.fsh (C + 2 * (M + 1)) (q + (M + 1)) k =
      T.fsh (C + 2 * (M + 1)) (q + (M + 1)) b :=
    (T.fsh_mul_fsh _ _ b _ k le_rfl (by omega) hbC (fun i hi => hΔ i (by omega))).1
  have hz := T.fsh_cupsG_slide C q (M + 1) k (by omega) hC hΔ
  rw [show q + (M + 1) - k = a by omega] at hz
  have hz0 : T.comp (T.cap (C + 2 * M) a) (T.fsh (C + 2 * (M + 1)) a k) = 0 :=
    T.cap_fsh_eq_zero (C + 2 * M) a a k hδ le_rfl (by omega) (by omega) (by omega) (fun i hi => hΔ i (by omega))
  have c1 : T.fsh (C + 2 * (M + 1)) a k * T.fsh (C + 2 * (M + 1)) (q + (M + 1)) b =
      T.fsh (C + 2 * (M + 1)) (q + (M + 1)) b * T.fsh (C + 2 * (M + 1)) a k :=
    T.fsh_comm_fsh _ a k (q + (M + 1)) b (by omega) hbC
  have c2 : T.f (C + 2 * (M + 1)) a * T.fsh (C + 2 * (M + 1)) a k =
      T.fsh (C + 2 * (M + 1)) a k * T.f (C + 2 * (M + 1)) a := T.f_comm_fsh _ a a k le_rfl (by omega)
  rw [← habs, ← mul_assoc, T.mul_def (_ * _) (T.fsh _ _ k), T.comp_assoc, hz,
    ← T.comp_assoc (T.f _ a * T.fsh _ _ b), ← T.mul_def,
    mul_assoc, ← c1, ← mul_assoc, c2, mul_assoc, T.mul_def (T.fsh _ a k), T.comp_assoc,
    ← T.comp_assoc (T.cap _ _), hz0, T.zero_comp]

/-- **Term 1 at the `b`-leg**: a cap on the right ends of two adjacent arcs, below the `a` box covering all left
ends, vanishes. -/
theorem l2s_T1b (C q M a b : ℕ) (ha : q + (M + 1) ≤ a) (ha' : a + 2 ≤ q + 2 * (M + 1))
    (hbC : a + 2 + b ≤ C + 2 * (M + 1)) (hC : q ≤ C) (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) :
    T.comp (T.cap (C + 2 * M) a) (T.comp (T.fsh (C + 2 * (M + 1)) (a + 2) b * T.f (C + 2 * (M + 1)) (q + (M + 1)))
      (T.cupsG C q (M + 1))) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = a + 2 - (q + (M + 1)) := ⟨_, rfl⟩
  have hδ : T.δ ≠ 0 := hΔ 1 (by omega)
  have habs : T.f (C + 2 * (M + 1)) (q + (M + 1)) * T.fsh (C + 2 * (M + 1)) (q + (M + 1) - k) k =
      T.f (C + 2 * (M + 1)) (q + (M + 1)) :=
    (T.f_mul_fsh _ _ k _ (by omega) (by omega) (fun i hi => hΔ i (by omega))).1
  have hz := T.fsh_cupsG_slide C q (M + 1) k (by omega) hC hΔ
  have hz0 : T.comp (T.cap (C + 2 * M) a) (T.fsh (C + 2 * (M + 1)) (q + (M + 1)) k) = 0 :=
    T.cap_fsh_eq_zero (C + 2 * M) a (q + (M + 1)) k hδ ha (by omega) (by omega) (by omega)
      (fun i hi => hΔ i (by omega))
  have c1 : T.f (C + 2 * (M + 1)) (q + (M + 1)) * T.fsh (C + 2 * (M + 1)) (q + (M + 1)) k =
      T.fsh (C + 2 * (M + 1)) (q + (M + 1)) k * T.f (C + 2 * (M + 1)) (q + (M + 1)) :=
    T.f_comm_fsh _ _ _ k le_rfl (by omega)
  have c2 : T.fsh (C + 2 * (M + 1)) (q + (M + 1)) k * T.fsh (C + 2 * (M + 1)) (a + 2) b =
      T.fsh (C + 2 * (M + 1)) (a + 2) b * T.fsh (C + 2 * (M + 1)) (q + (M + 1)) k :=
    T.fsh_comm_fsh _ _ k (a + 2) b (by omega) hbC
  rw [← habs, ← mul_assoc, T.mul_def (_ * _) (T.fsh _ _ k), T.comp_assoc, ← hz,
    ← T.comp_assoc (T.fsh _ (a + 2) b * T.f _ _), ← T.mul_def,
    mul_assoc, c1, ← mul_assoc, ← c2, mul_assoc, T.mul_def (T.fsh _ _ k), T.comp_assoc,
    ← T.comp_assoc (T.cap _ _), hz0, T.zero_comp]

/-- **The Wenzl step at the `a`-leg**: peeling the last strand of the `a + 2` box, term 1 vanishes and term 2
straightens (the cap moves one strand left). -/
theorem l2s_stepA {Z : ℕ} (C q M a b : ℕ) (hq : q ≤ a + 1) (ha : a + 3 ≤ q + M + 1) (hb : q + M - a ≤ b)
    (hbC : q + (M + 1) + b ≤ C + 2 * (M + 1)) (hC : q ≤ C) (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0)
    (X : T.Hom Z C) :
    T.comp (T.cap (C + 2 * M) (a + 1)) (T.comp (T.f (C + 2 * (M + 1)) (a + 2) *
        T.fsh (C + 2 * (M + 1)) (q + (M + 1)) b) (T.comp (T.cupsG C q (M + 1)) X)) =
      (-rho T.δ (a + 1)) • T.comp (T.f (C + 2 * M) (a + 1)) (T.comp (T.cap (C + 2 * M) a)
        (T.comp (T.f (C + 2 * (M + 1)) (a + 1) * T.fsh (C + 2 * (M + 1)) (q + (M + 1)) b)
          (T.comp (T.cupsG C q (M + 1)) X))) := by
  have h1 : T.comp (T.cap (C + 2 * M) (a + 1)) (T.comp (T.f (C + 2 * (M + 1)) (a + 1) *
      T.fsh (C + 2 * (M + 1)) (q + (M + 1)) b) (T.comp (T.cupsG C q (M + 1)) X)) = 0 := by
    rw [← T.comp_assoc (_ * _), ← T.comp_assoc,
      T.l2s_T1a C q M (a + 1) b hq (by omega) (by omega) hbC hC hΔ, T.zero_comp]
  have hcf : T.comp (T.cap (C + 2 * M) (a + 1)) (T.f (C + 2 * (M + 1)) (a + 1)) =
      T.comp (T.f (C + 2 * M) (a + 1)) (T.cap (C + 2 * M) (a + 1)) := T.cap_f (C + 2 * M) (a + 1) (a + 1) le_rfl (by omega)
  have hz : T.comp (T.cap (C + 2 * M) (a + 1)) (T.cup (C + 2 * M) a) = T.id (C + 2 * M) := T.zag' (C + 2 * M) a (by omega)
  have he : T.e (C + 2 * (M + 1)) (a + 1) = T.comp (T.cup (C + 2 * M) a) (T.cap (C + 2 * M) a) :=
    T.e_eq (C + 2 * M) a (by omega)
  rw [T.f_succ_rho (C + 2 * (M + 1)) (a + 1), sub_mul, T.comp_sub_left, T.comp_sub_right, h1, zero_sub,
    smul_mul_assoc, T.comp_smul_left, T.comp_smul_right, neg_smul, he]
  congr 2
  simp only [T.mul_def, T.comp_assoc]
  erw [← T.comp_assoc (T.cap _ (a + 1)) (T.f _ _), hcf, T.comp_assoc, ← T.comp_assoc (T.cap _ (a + 1)) (T.cup _ _),
    hz, T.id_comp]

/-- **The Wenzl step at the `b`-leg**: peeling the first strand of the `b + 1` box, term 1 vanishes and term 2
straightens (the cap moves one strand right). -/
theorem l2s_stepB {Z : ℕ} (C q M a b : ℕ) (ha : q + (M + 1) ≤ a) (ha' : a + 2 ≤ q + 2 * (M + 1))
    (hbC : a + 2 + b ≤ C + 2 * (M + 1)) (hN : a + 1 ≤ C + 2 * M) (hC : q ≤ C)
    (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) (X : T.Hom Z C) :
    T.comp (T.cap (C + 2 * M) a) (T.comp (T.fsh (C + 2 * (M + 1)) (a + 1) (b + 1) *
        T.f (C + 2 * (M + 1)) (q + (M + 1))) (T.comp (T.cupsG C q (M + 1)) X)) =
      (-rho T.δ b) • T.comp (T.fsh (C + 2 * M) a b) (T.comp (T.cap (C + 2 * M) (a + 1))
        (T.comp (T.fsh (C + 2 * (M + 1)) (a + 2) b * T.f (C + 2 * (M + 1)) (q + (M + 1)))
          (T.comp (T.cupsG C q (M + 1)) X))) := by
  have h1 : T.comp (T.cap (C + 2 * M) a) (T.comp (T.fsh (C + 2 * (M + 1)) (a + 2) b *
      T.f (C + 2 * (M + 1)) (q + (M + 1))) (T.comp (T.cupsG C q (M + 1)) X)) = 0 := by
    rw [← T.comp_assoc (_ * _), ← T.comp_assoc, T.l2s_T1b C q M a b ha ha' hbC hC hΔ, T.zero_comp]
  have hw := T.fsh_succ_rho (C + 2 * (M + 1)) (a + 1) b (by omega) (fun i hi => hΔ i (by omega))
  have hcf : T.comp (T.cap (C + 2 * M) a) (T.fsh (C + 2 * (M + 1)) (a + 2) b) =
      T.comp (T.fsh (C + 2 * M) a b) (T.cap (C + 2 * M) a) := T.cap_fsh (C + 2 * M) a a b le_rfl (by omega)
  have hz : T.comp (T.cap (C + 2 * M) a) (T.cup (C + 2 * M) (a + 1)) = T.id (C + 2 * M) := T.zig' (C + 2 * M) a (by omega)
  have he : T.e (C + 2 * (M + 1)) (a + 2) = T.comp (T.cup (C + 2 * M) (a + 1)) (T.cap (C + 2 * M) (a + 1)) :=
    T.e_eq (C + 2 * M) (a + 1) (by omega)
  rw [hw, sub_mul, T.comp_sub_left, T.comp_sub_right, h1, zero_sub,
    smul_mul_assoc, T.comp_smul_left, T.comp_smul_right, neg_smul, he]
  congr 2
  simp only [T.mul_def, T.comp_assoc]
  erw [← T.comp_assoc (T.cap _ a) (T.fsh _ _ _), hcf, T.comp_assoc, ← T.comp_assoc (T.cap _ a) (T.cup _ _),
    hz, T.id_comp]

/-- The coefficient recursion `-rho (i + j + 1) * lam i j = lam i (j + 1)`. -/
theorem l2s_lam_succ (δ : K) (i j : ℕ) (h1 : Δ δ (i + j) ≠ 0) (h2 : Δ δ (i + j + 1) ≠ 0) :
    -rho δ (i + j + 1) * lam δ i j = lam δ i (j + 1) := by
  rw [rho_succ, lam, lam, show i + (j + 1) = i + j + 1 by omega, pow_succ]
  field_simp

/-- The base of the `a`-leg induction: the cap on the last input strand and the outermost arc straightens it. -/
theorem l2s_baseA (C q M b c : ℕ) (hc : q + 1 ≤ c) (hcC : c ≤ C) (hbC : q + 1 + (M + 1) + b ≤ C + 2 * (M + 1))
    (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) :
    T.comp (T.cap (C + 2 * M) q) (T.comp (T.f (C + 2 * (M + 1)) (q + 1) * T.fsh (C + 2 * (M + 1)) (q + 1 + (M + 1)) b)
      (T.comp (T.cupsG C (q + 1) (M + 1)) (T.f C c))) =
      T.comp (T.f (C + 2 * M) q * T.fsh (C + 2 * M) (q + M) b) (T.comp (T.cupsG C q M) (T.f C c)) := by
  have c1 : T.f (C + 2 * (M + 1)) (q + 1) * T.fsh (C + 2 * (M + 1)) (q + 1 + (M + 1)) b =
      T.fsh (C + 2 * (M + 1)) (q + 1 + (M + 1)) b * T.f (C + 2 * (M + 1)) (q + 1) :=
    T.f_comm_fsh _ (q + 1) _ b (by omega) hbC
  have hfc : T.comp (T.f (C + 2 * (M + 1)) (q + 1)) (T.cupsG C (q + 1) (M + 1)) =
      T.comp (T.cupsG C (q + 1) (M + 1)) (T.f C (q + 1)) := T.f_cupsG C (q + 1) (M + 1) (q + 1) le_rfl (by omega)
  have hab : T.comp (T.f C (q + 1)) (T.f C c) = T.f C c :=
    (JW.absorb (T.tl C) (m := q + 1) (n := c) hc (by show c ≤ C; omega) (fun i hi => hΔ i (by omega))).2
  have hcf : T.comp (T.cap (C + 2 * M) q) (T.fsh (C + 2 * (M + 1)) (q + 1 + (M + 1)) b) =
      T.comp (T.fsh (C + 2 * M) (q + M) b) (T.cap (C + 2 * M) q) := by
    have h := T.cap_fsh (C + 2 * M) q (q + M) b (by omega) (by omega)
    rw [show q + M + 2 = q + 1 + (M + 1) by omega] at h
    exact h
  have hst := T.l2s_capL_outer C q M (by omega)
  have c2 : T.f (C + 2 * M) q * T.fsh (C + 2 * M) (q + M) b = T.fsh (C + 2 * M) (q + M) b * T.f (C + 2 * M) q :=
    T.f_comm_fsh _ q (q + M) b (by omega) (by omega)
  have hfc2 : T.comp (T.f (C + 2 * M) q) (T.cupsG C q M) = T.comp (T.cupsG C q M) (T.f C q) :=
    T.f_cupsG C q M q le_rfl (by omega)
  have hab2 : T.comp (T.f C q) (T.f C c) = T.f C c :=
    (JW.absorb (T.tl C) (m := q) (n := c) (by omega) (by show c ≤ C; omega) (fun i hi => hΔ i (by omega))).2
  rw [c1, T.mul_def, T.comp_assoc, ← T.comp_assoc (T.f _ _) (T.cupsG _ _ _), hfc, T.comp_assoc, hab,
    ← T.comp_assoc (T.cap _ _), hcf, T.comp_assoc]
  have hst' : T.comp (T.cap (C + 2 * M) q) (T.comp (T.cupsG C (q + 1) (M + 1)) (T.f C c)) =
      T.comp (T.cupsG C q M) (T.f C c) := by
    rw [← hst]; exact (T.comp_assoc _ _ _).symm
  refine Eq.trans (congrArg (T.comp (T.fsh (C + 2 * M) (q + M) b)) hst') ?_
  rw [c2, T.mul_def, T.comp_assoc, ← T.comp_assoc (T.f _ q) (T.cupsG _ _ _), hfc2, T.comp_assoc, hab2]

/-- **Form (3), generalised over the unboxed inner arcs** (`M - m` of them): the `a` box covers the `q + 1` input
strands and the left ends of the outermost `m` arcs. -/
theorem l2s_aLast_gen (C q M b c : ℕ) (hc : q + 1 ≤ c) (hcC : c ≤ C) (hbC : q + 1 + (M + 1) + b ≤ C + 2 * (M + 1))
    (hbM : M + 1 ≤ b) (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) : ∀ m, m ≤ M →
    T.comp (T.cap (C + 2 * M) (q + m)) (T.comp (T.f (C + 2 * (M + 1)) (q + m + 1) *
        T.fsh (C + 2 * (M + 1)) (q + 1 + (M + 1)) b) (T.comp (T.cupsG C (q + 1) (M + 1)) (T.f C c))) =
      lam T.δ q m • T.comp (T.f (C + 2 * M) (q + m) * T.fsh (C + 2 * M) (q + M) b)
        (T.comp (T.cupsG C q M) (T.f C c))
  | 0, _ => by
    show T.comp (T.cap (C + 2 * M) q) (T.comp (T.f (C + 2 * (M + 1)) (q + 1) *
        T.fsh (C + 2 * (M + 1)) (q + 1 + (M + 1)) b) (T.comp (T.cupsG C (q + 1) (M + 1)) (T.f C c))) =
      lam T.δ q 0 • T.comp (T.f (C + 2 * M) q * T.fsh (C + 2 * M) (q + M) b) (T.comp (T.cupsG C q M) (T.f C c))
    rw [T.l2s_baseA C q M b c hc hcC hbC hΔ, lam, pow_zero, one_mul, Nat.add_zero,
      div_self (hΔ q (by omega)), one_smul]
  | m + 1, hm => by
    have ih := l2s_aLast_gen C q M b c hc hcC hbC hbM hΔ m (by omega)
    have hs := T.l2s_stepA C (q + 1) M (q + m) b (by omega) (by omega) (by omega) hbC (by omega) hΔ (T.f C c)
    have hab : T.f (C + 2 * M) (q + m + 1) * T.f (C + 2 * M) (q + m) = T.f (C + 2 * M) (q + m + 1) :=
      (JW.absorb (T.tl (C + 2 * M)) (m := q + m) (n := q + m + 1) (by omega) (by show q + m + 1 ≤ C + 2 * M; omega)
        (fun i hi => hΔ i (by omega))).1
    rw [show q + (m + 1) = q + m + 1 from rfl, show q + m + 1 + 1 = q + m + 2 from rfl, hs, ih, T.comp_smul_right,
      smul_smul, ← T.comp_assoc, ← T.mul_def, ← mul_assoc, hab,
      l2s_lam_succ T.δ q m (hΔ _ (by omega)) (hΔ _ (by omega))]

/-- The base of the `b`-leg induction: the cap on the right end of the outermost arc and the first input strand
straightens it. -/
theorem l2s_baseB (C q M b c : ℕ) (hc : q + 1 + b ≤ c) (hcC : c ≤ C)
    (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) :
    T.comp (T.cap (C + 2 * M) (q + 2 * M + 1)) (T.comp (T.fsh (C + 2 * (M + 1)) (q + 2 * M + 1 + 1) (b + 1) *
        T.f (C + 2 * (M + 1)) (q + (M + 1))) (T.comp (T.cupsG C q (M + 1)) (T.f C c))) =
      T.comp (T.f (C + 2 * M) (q + (M + 1)) * T.fsh (C + 2 * M) (q + 2 * M + 1) b)
        (T.comp (T.cupsG C (q + 1) M) (T.f C c)) := by
  have c1 : T.fsh (C + 2 * (M + 1)) (q + 2 * M + 1 + 1) (b + 1) * T.f (C + 2 * (M + 1)) (q + (M + 1)) =
      T.f (C + 2 * (M + 1)) (q + (M + 1)) * T.fsh (C + 2 * (M + 1)) (q + 2 * M + 1 + 1) (b + 1) :=
    (T.f_comm_fsh _ _ _ (b + 1) (by omega) (by omega)).symm
  have hfs : T.comp (T.fsh (C + 2 * (M + 1)) (q + 2 * M + 1 + 1) (b + 1)) (T.comp (T.cupsG C q (M + 1)) (T.f C c)) =
      T.comp (T.cupsG C q (M + 1)) (T.f C c) := by
    have h1 : T.comp (T.fsh (C + 2 * (M + 1)) (q + 2 * M + 1 + 1) (b + 1)) (T.cupsG C q (M + 1)) =
        T.comp (T.cupsG C q (M + 1)) (T.fsh C q (b + 1)) := T.fsh_cupsG C q (M + 1) q (b + 1) le_rfl (by omega)
    have h2 : T.comp (T.fsh C q (b + 1)) (T.f C c) = T.f C c :=
      (T.f_mul_fsh C q (b + 1) c (by omega) hcC (fun i hi => hΔ i (by omega))).2
    rw [← T.comp_assoc, h1, T.comp_assoc, h2]
  have hcf : T.comp (T.cap (C + 2 * M) (q + 2 * M + 1)) (T.f (C + 2 * (M + 1)) (q + (M + 1))) =
      T.comp (T.f (C + 2 * M) (q + (M + 1))) (T.cap (C + 2 * M) (q + 2 * M + 1)) :=
    T.cap_f (C + 2 * M) (q + 2 * M + 1) (q + (M + 1)) (by omega) (by omega)
  have hst : T.comp (T.cap (C + 2 * M) (q + 2 * M + 1)) (T.comp (T.cupsG C q (M + 1)) (T.f C c)) =
      T.comp (T.cupsG C (q + 1) M) (T.f C c) := by
    rw [← T.cap_cupsG_outer C q M (by omega)]; exact (T.comp_assoc _ _ _).symm
  have hfs2 : T.comp (T.fsh (C + 2 * M) (q + 2 * M + 1) b) (T.comp (T.cupsG C (q + 1) M) (T.f C c)) =
      T.comp (T.cupsG C (q + 1) M) (T.f C c) := by
    have h1 := T.fsh_cupsG C (q + 1) M (q + 1) b le_rfl (by omega)
    rw [show q + 1 + 2 * M = q + 2 * M + 1 by omega] at h1
    have h2 : T.comp (T.fsh C (q + 1) b) (T.f C c) = T.f C c :=
      (T.f_mul_fsh C (q + 1) b c (by omega) hcC (fun i hi => hΔ i (by omega))).2
    rw [← T.comp_assoc, h1, T.comp_assoc, h2]
  rw [c1, T.mul_def, T.comp_assoc, hfs, ← T.comp_assoc, hcf, T.comp_assoc, hst, T.mul_def, T.comp_assoc, hfs2]

/-- **Form (5), generalised over the unboxed inner right ends**: `r` Wenzl steps before the cap reaches the
outermost arc. -/
theorem l2s_bFirst_gen (C q M b c : ℕ) (hc : q + 1 + b ≤ c) (hcC : c ≤ C)
    (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) : ∀ r a, a + r = q + 2 * M + 1 → q + (M + 1) ≤ a →
    T.comp (T.cap (C + 2 * M) a) (T.comp (T.fsh (C + 2 * (M + 1)) (a + 1) (b + 1 + r) *
        T.f (C + 2 * (M + 1)) (q + (M + 1))) (T.comp (T.cupsG C q (M + 1)) (T.f C c))) =
      lam T.δ b r • T.comp (T.f (C + 2 * M) (q + (M + 1)) * T.fsh (C + 2 * M) a (b + r))
        (T.comp (T.cupsG C (q + 1) M) (T.f C c))
  | 0, a, ha, _ => by
    obtain rfl : a = q + 2 * M + 1 := by omega
    show T.comp (T.cap (C + 2 * M) (q + 2 * M + 1)) (T.comp (T.fsh (C + 2 * (M + 1)) (q + 2 * M + 1 + 1) (b + 1) *
        T.f (C + 2 * (M + 1)) (q + (M + 1))) (T.comp (T.cupsG C q (M + 1)) (T.f C c))) =
      lam T.δ b 0 • T.comp (T.f (C + 2 * M) (q + (M + 1)) * T.fsh (C + 2 * M) (q + 2 * M + 1) b)
        (T.comp (T.cupsG C (q + 1) M) (T.f C c))
    rw [T.l2s_baseB C q M b c hc hcC hΔ, lam, pow_zero, one_mul, show b + 0 = b from rfl,
      div_self (hΔ b (by omega)), one_smul]
  | r + 1, a, ha, ha' => by
    have ih := l2s_bFirst_gen C q M b c hc hcC hΔ r (a + 1) (by omega) (by omega)
    have hs := T.l2s_stepB C q M a (b + 1 + r) ha' (by omega) (by omega) (by omega) (by omega) hΔ (T.f C c)
    have hc1 : T.fsh (C + 2 * M) a (b + 1 + r) * T.f (C + 2 * M) (q + (M + 1)) =
        T.f (C + 2 * M) (q + (M + 1)) * T.fsh (C + 2 * M) a (b + 1 + r) :=
      (T.f_comm_fsh _ _ a _ ha' (by omega)).symm
    have hab : T.fsh (C + 2 * M) a (b + 1 + r) * T.fsh (C + 2 * M) (a + 1) (b + r) =
        T.fsh (C + 2 * M) a (b + 1 + r) :=
      (T.fsh_mul_fsh _ a _ (a + 1) (b + r) (by omega) (by omega) (by omega) (fun i hi => hΔ i (by omega))).1
    rw [show b + 1 + (r + 1) = b + 1 + r + 1 from rfl, hs, show a + 1 + 1 = a + 2 from rfl, ih, T.comp_smul_right,
      smul_smul, ← T.comp_assoc, ← T.mul_def, ← mul_assoc, hc1, mul_assoc, hab,
      show b + (r + 1) = b + 1 + r by omega, show b + 1 + r = b + r + 1 by omega,
      l2s_lam_succ T.δ b r (hΔ _ (by omega)) (hΔ _ (by omega))]

/-- The zero variant of the `a`-leg induction (no input strands on the `a` side: `q = 0`). -/
theorem l2s_aLast_zero_gen {Z : ℕ} (C M b : ℕ) (X : T.Hom Z C) (hbM : M + 1 ≤ b)
    (hbC : M + 1 + b ≤ C + 2 * (M + 1)) (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) : ∀ m, m + 1 ≤ M →
    T.comp (T.cap (C + 2 * M) m) (T.comp (T.f (C + 2 * (M + 1)) (m + 1) * T.fsh (C + 2 * (M + 1)) (M + 1) b)
      (T.comp (T.cupsG C 0 (M + 1)) X)) = 0
  | 0, hm => by
    have h := T.l2s_T1a C 0 M 0 b le_rfl (by omega) (by omega) (by omega) (by omega) hΔ
    simp only [Nat.zero_add] at h
    show T.comp (T.cap (C + 2 * M) 0) (T.comp (T.f (C + 2 * (M + 1)) 0 * T.fsh (C + 2 * (M + 1)) (M + 1) b)
      (T.comp (T.cupsG C 0 (M + 1)) X)) = 0
    rw [← T.comp_assoc (_ * _), ← T.comp_assoc, h, T.zero_comp]
  | m + 1, hm => by
    have hs := T.l2s_stepA C 0 M m b (by omega) (by omega) (by omega) (by omega) (by omega) hΔ X
    simp only [Nat.zero_add] at hs
    rw [show m + 1 + 1 = m + 2 from rfl, hs, l2s_aLast_zero_gen C M b X hbM hbC hΔ m (by omega), T.comp_zero,
      smul_zero]

/-- The zero variant of the `b`-leg induction (no input strands on the `b` side). -/
theorem l2s_bFirst_zero_gen {Z : ℕ} (C q M : ℕ) (X : T.Hom Z C) (hC : q ≤ C)
    (hΔ : ∀ i, i < C + 2 * (M + 1) → Δ T.δ i ≠ 0) : ∀ b a, 1 ≤ b → a + b = q + 2 * M + 1 → q + (M + 1) ≤ a →
    T.comp (T.cap (C + 2 * M) a) (T.comp (T.fsh (C + 2 * (M + 1)) (a + 1) b * T.f (C + 2 * (M + 1)) (q + (M + 1)))
      (T.comp (T.cupsG C q (M + 1)) X)) = 0
  | 0, _, h, _, _ => by omega
  | 1, a, _, hab, ha => by
    have h := T.l2s_T1b C q M a 0 ha (by omega) (by omega) hC hΔ
    show T.comp (T.cap (C + 2 * M) a) (T.comp (T.fsh (C + 2 * (M + 1)) (a + 2) 0 * T.f (C + 2 * (M + 1)) (q + (M + 1)))
      (T.comp (T.cupsG C q (M + 1)) X)) = 0
    rw [← T.comp_assoc (_ * _), ← T.comp_assoc, h, T.zero_comp]
  | b + 2, a, _, hab, ha => by
    have hs := T.l2s_stepB C q M a (b + 1) ha (by omega) (by omega) (by omega) hC hΔ X
    rw [show b + 2 = b + 1 + 1 from rfl, hs,
      show T.comp (T.cap (C + 2 * M) (a + 1)) (T.comp (T.fsh (C + 2 * (M + 1)) (a + 2) (b + 1) *
        T.f (C + 2 * (M + 1)) (q + (M + 1))) (T.comp (T.cupsG C q (M + 1)) X)) = 0 from
        l2s_bFirst_zero_gen C q M X hC hΔ (b + 1) (a + 1) (by omega) (by omega) (by omega),
      T.comp_zero, smul_zero]

/-- Form (3) for an arbitrary `TLCat`: the last strand of the `a`-leg of `V(m+1, n, p+1)` turned back. -/
theorem l2s_aLast (C p m n c : ℕ) (hc : c = n + p + 1) (hC : c ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + m)) (T.comp (T.f (C + 2 * (m + 1)) (p + m + 1) *
        T.fsh (C + 2 * (m + 1)) (p + 1 + (m + 1)) (n + m + 1)) (T.comp (T.cupsG C (p + 1) (m + 1)) (T.f C c))) =
      lam T.δ p m • T.PV C p m (p + m) (n + 1 + m) c := by
  rw [T.l2s_aLast_gen C p m (n + m + 1) c (by omega) hC (by omega) (by omega) (fun i hi => hΔ i (by omega)) m le_rfl,
    show n + m + 1 = n + 1 + m by omega]
  rfl

/-- Form (5) for an arbitrary `TLCat`: the first strand of the `b`-leg of `V(m+1, n+1, p)` turned back. -/
theorem l2s_bFirst (C p m n c : ℕ) (hc : c = n + 1 + p) (hC : c ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + m + 1)) (T.comp (T.fsh (C + 2 * (m + 1)) (p + m + 2) (n + m + 1) *
        T.f (C + 2 * (m + 1)) (p + m + 1)) (T.comp (T.cupsG C p (m + 1)) (T.f C c))) =
      lam T.δ n m • T.PV C (p + 1) m (p + 1 + m) (n + m) c := by
  have h := T.l2s_bFirst_gen C p m n c (by omega) hC (fun i hi => hΔ i (by omega)) m (p + m + 1) (by omega) (by omega)
  rw [show n + 1 + m = n + m + 1 by omega, show p + m + 1 + 1 = p + m + 2 from rfl] at h
  refine h.trans ?_
  rw [show p + (m + 1) = p + 1 + m by omega, show p + m + 1 = p + 1 + m by omega]
  rfl

/-- The zero variant of form (3) (`p`-corner colour `0`), for an arbitrary `TLCat`. -/
theorem l2s_aLast_p0 (C m n : ℕ) (hC : n ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * (m + 1)) m) (T.comp (T.f (C + 2 * (m + 2)) (m + 1) *
      T.fsh (C + 2 * (m + 2)) (m + 2) (n + m + 2)) (T.comp (T.cupsG C 0 (m + 2)) (T.f C n))) = 0 :=
  T.l2s_aLast_zero_gen C (m + 1) (n + m + 2) (T.f C n) (by omega) (by omega) (fun i hi => hΔ i (by omega)) m
    (by omega)

/-- The zero variant of form (5) (`n`-corner colour `0`), for an arbitrary `TLCat`. -/
theorem l2s_bFirst_n0 (C p m : ℕ) (hC : p ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * (m + 1)) (p + m + 2)) (T.comp (T.fsh (C + 2 * (m + 2)) (p + m + 3) (m + 1) *
      T.f (C + 2 * (m + 2)) (p + m + 2)) (T.comp (T.cupsG C p (m + 2)) (T.f C p))) = 0 :=
  T.l2s_bFirst_zero_gen C p (m + 1) (T.f C p) hC (fun i hi => hΔ i (by omega)) (m + 1) (p + m + 2) (by omega)
    (by omega) (by omega)

/-! ### Reading the `PV` forms in the opposite category: the `PVs` forms (2), (6) -/

theorem opCat_cap (n i : ℕ) : T.opCat.cap n i = (T.cup n i : T.Hom n (n + 2)) := rfl

theorem opCat_mul {n : ℕ} (x y : T.opCat.End n) :
    x * y = (T.comp (y : T.Hom n n) (x : T.Hom n n) : T.Hom n n) := rfl

/-- **MV Lemma 2, form (2)** (R_f at `S`): a cup on the last two strands of the `a`-leg of `Vs(m+1, n, p+1)`, whose
`a` box misses its last strand. -/
theorem PVs_cup_aLast (C p m n c : ℕ) (hc : c = n + p + 1) (hC : c ≤ C)
    (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.comp (T.f C c) (T.comp (T.capsG C (p + 1) (m + 1)) (T.fsh (C + 2 * (m + 1)) (p + 1 + m + 1) (n + m + 1))))
      (T.comp (T.f (C + 2 * (m + 1)) (p + 1 + m)) (T.cup (C + 2 * m) (p + m))) =
      lam T.δ p m • T.PVs C p m (p + m) (n + 1 + m) c := by
  have h := T.opCat.l2s_aLast C p m n c hc hC hΔ
  rw [T.opCat_PV _ _ _ _ _ _ (by omega)] at h
  simp only [opCat_comp, opCat_cap, opCat_mul, opCat_f, opCat_fsh, opCat_cupsG, opCat_δ] at h
  rw [show p + 1 + m = p + m + 1 by omega]
  refine Eq.trans ?_ h
  simp only [T.comp_assoc]
  rw [show p + m + 1 + 1 = p + 1 + (m + 1) by omega]

/-- **MV Lemma 2, form (6)** (R_d at `S`): a cup on the first two strands of the `b`-leg of `Vs(m+1, n+1, p)`,
whose `b` box misses its first strand. -/
theorem PVs_cup_bFirst (C p m n c : ℕ) (hc : c = n + 1 + p) (hC : c ≤ C)
    (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.comp (T.f C c) (T.comp (T.capsG C p (m + 1)) (T.f (C + 2 * (m + 1)) (p + m + 1))))
      (T.comp (T.fsh (C + 2 * (m + 1)) (p + m + 2) (n + m + 1)) (T.cup (C + 2 * m) (p + m + 1))) =
      lam T.δ n m • T.PVs C (p + 1) m (p + 1 + m) (n + m) c := by
  have h := T.opCat.l2s_bFirst C p m n c hc hC hΔ
  rw [T.opCat_PV _ _ _ _ _ _ (by omega)] at h
  simp only [opCat_comp, opCat_cap, opCat_mul, opCat_f, opCat_fsh, opCat_cupsG, opCat_δ] at h
  refine Eq.trans ?_ h
  simp only [T.comp_assoc]

/-- The zero variant of form (2) (`p`-corner colour `0`). -/
theorem PVs_cup_aLast_p0 (C m n : ℕ) (hC : n ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.comp (T.f C n) (T.comp (T.capsG C 0 (m + 2)) (T.fsh (C + 2 * (m + 2)) (m + 2) (n + m + 2))))
      (T.comp (T.f (C + 2 * (m + 2)) (m + 1)) (T.cup (C + 2 * (m + 1)) m)) = 0 := by
  have h := T.opCat.l2s_aLast_p0 C m n hC hΔ
  simp only [opCat_comp, opCat_cap, opCat_mul, opCat_f, opCat_fsh, opCat_cupsG] at h
  refine Eq.trans ?_ h
  simp only [T.comp_assoc]

/-- The zero variant of form (6) (`n`-corner colour `0`). -/
theorem PVs_cup_bFirst_n0 (C p m : ℕ) (hC : p ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.comp (T.f C p) (T.comp (T.capsG C p (m + 2)) (T.f (C + 2 * (m + 2)) (p + m + 2))))
      (T.comp (T.fsh (C + 2 * (m + 2)) (p + m + 3) (m + 1)) (T.cup (C + 2 * (m + 1)) (p + m + 2))) = 0 := by
  have h := T.opCat.l2s_bFirst_n0 C p m hC hΔ
  simp only [opCat_comp, opCat_cap, opCat_mul, opCat_f, opCat_fsh, opCat_cupsG] at h
  refine Eq.trans ?_ h
  simp only [T.comp_assoc]

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's standard axioms (or a subset).
#print axioms JonesRec.TLC.TLCat.PVs_cup_aLast
#print axioms JonesRec.TLC.TLCat.PVs_cup_bFirst
#print axioms JonesRec.TLC.TLCat.PVs_cup_aLast_p0
#print axioms JonesRec.TLC.TLCat.PVs_cup_bFirst_n0
#print axioms JonesRec.TLC.TLCat.l2s_aLast
#print axioms JonesRec.TLC.TLCat.l2s_bFirst
#print axioms JonesRec.TLC.TLCat.l2s_aLast_p0
#print axioms JonesRec.TLC.TLCat.l2s_bFirst_n0
#print axioms JonesRec.TLC.TLCat.opCat_PV
