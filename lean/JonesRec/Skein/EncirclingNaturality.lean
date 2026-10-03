import JonesRec.Skein.EncirclingProjector
import JonesRec.TL.CupSlide
import JonesRec.TL.MatchDagger
import JonesRec.TL.Plat.Comb

/-! Actual loop-through-cup geometry. The bare loop has no projector on its
whole enclosed block: lower fusion channels must remain present. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def loopBraid (T : TLCat.{u} K) (A : K) (n : ℕ) : T.End (n + 1) :=
  T.Xab A (n + 1) 0 1 n * T.Xab A (n + 1) 0 n 1

noncomputable def bareEncircling (T : TLCat.{u} K) (A : K) (n : ℕ) : T.End n :=
  T.comp (T.cap n n) (T.comp (T.wr (loopBraid T A n)) (T.cup n n))

/-- The inverse-side cup slide follows from the existing genuine block
Reidemeister slide, using exact inverse crossings on each side. -/
theorem left_cross_cup (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n i : ℕ) (hi : i ≤ n) :
    T.comp (T.Xab A (n + 3) 0 (n + 2) 1) (T.cup (n + 1) i) =
      T.comp (T.cup (n + 1) (i + 1)) (T.Xab A (n + 1) 0 n 1) := by
  let L := T.Xab A (n + 3) 0 (n + 2) 1
  let l := T.Xab A (n + 1) 0 n 1
  let R := T.Xab A⁻¹ (n + 3) 0 1 (n + 2)
  let r := T.Xab A⁻¹ (n + 1) 0 1 n
  let C := T.cup (n + 1) (i + 1)
  let c := T.cup (n + 1) i
  have hslide : T.comp R C = T.comp c r := by
    simpa only [R, C, c, r, Nat.zero_add, show 1 + i = i + 1 by omega] using
      T.Xab_cup (inv_ne_zero hA) hδ.inv (n + 1) 0 1 n i (by omega) hi
  have hs : T.comp r l = T.id (n + 1) := by
    simpa only [r, l, T.mul_def, T.one_def] using
      T.Xab_inv hA hδ (n + 1) 0 n 1 (by omega)
  have hb : T.comp L R = T.id (n + 3) := by
    simpa only [L, R, inv_inv, T.mul_def, T.one_def] using
      T.Xab_inv (inv_ne_zero hA) hδ.inv (n + 3) 0 1 (n + 2) (by omega)
  change T.comp L c = T.comp C l
  calc
    T.comp L c = T.comp L (T.comp c (T.comp r l)) := by rw [hs, T.comp_id]
    _ = T.comp L (T.comp (T.comp c r) l) := by rw [T.comp_assoc]
    _ = T.comp L (T.comp (T.comp R C) l) := by rw [hslide]
    _ = T.comp (T.comp L R) (T.comp C l) := by simp only [T.comp_assoc]
    _ = T.comp C l := by rw [hb, T.id_comp]

/-- The actual double braid transports a cup without changing its framing. -/
theorem loopBraid_cup (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n i : ℕ) (hi : i ≤ n) :
    T.comp (loopBraid T A (n + 2)) (T.wr (T.cup n i)) =
      T.comp (T.wr (T.cup n i)) (loopBraid T A n) := by
  have hr : T.comp (T.Xab A (n + 3) 0 1 (n + 2)) (T.cup (n + 1) (i + 1)) =
      T.comp (T.cup (n + 1) i) (T.Xab A (n + 1) 0 1 n) := by
    simpa only [Nat.zero_add, show 1 + i = i + 1 by omega] using
      T.Xab_cup hA hδ (n + 1) 0 1 n i (by omega) hi
  rw [T.wr_cup n i hi]
  unfold loopBraid
  rw [T.mul_def, T.mul_def, T.comp_assoc, left_cross_cup T A hA hδ n i hi,
    ← T.comp_assoc, hr, T.comp_assoc]

/-- This is the needed geometric naturality for every cup position. -/
theorem bareEncircling_cup (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n i : ℕ) (hi : i ≤ n) :
    T.comp (bareEncircling T A (n + 2)) (T.cup n i) =
      T.comp (T.cup n i) (bareEncircling T A n) := by
  have hc : T.comp (T.cap (n + 2) (n + 2)) (T.wr (T.wr (T.cup n i))) =
      T.comp (T.cup n i) (T.cap n n) := by
    rw [T.wr_cup n i hi, T.wr_cup (n + 1) i (by omega)]
    simpa only [show i + (n - i) = n by omega,
      show i + 2 + (n - i) = n + 2 by omega] using
      T.cap_cup n i (n - i) (by omega)
  unfold bareEncircling
  rw [T.comp_assoc, T.comp_assoc, T.cup_end_gen (T.cup_mem_gen n i hi),
    ← T.comp_assoc (T.wr (loopBraid T A (n + 2))), ← T.wr_comp,
    loopBraid_cup T A hA hδ n i hi, T.wr_comp, T.comp_assoc,
    ← T.comp_assoc (T.cap (n + 2) (n + 2)), hc, T.comp_assoc]

theorem dagger_X (T : TLCat.{u} K) (D : TLCat.Dagger T) (A : K) (N i : ℕ) :
    D.dag (T.X A N i) = T.X A N i := by
  unfold TLCat.X
  rw [map_add, map_smul, map_smul, D.dag_one, D.dag_e]

theorem dagger_sOver (T : TLCat.{u} K) (D : TLCat.Dagger T) (A : K) (N k b : ℕ) :
    D.dag (T.sOver A N k b) = T.Xab A N k b 1 := by
  induction b with
  | zero => simp only [TLCat.sOver, D.dag_one, TLCat.Xab]
  | succ b ih =>
    rw [TLCat.sOver, D.dag_mul, ih, dagger_X, T.Xab_succ]
    simp only [TLCat.sOver, mul_one]

theorem dagger_right_cross (T : TLCat.{u} K) (D : TLCat.Dagger T) (A : K)
    (N k b : ℕ) : D.dag (T.Xab A N k 1 b) = T.Xab A N k b 1 := by
  simpa only [T.sOver_eq_Xab] using dagger_sOver T D A N k b

theorem dagger_left_cross (T : TLCat.{u} K) (D : TLCat.Dagger T) (A : K)
    (N k b : ℕ) : D.dag (T.Xab A N k b 1) = T.Xab A N k 1 b := by
  have h := congrArg (fun x => D.dag x) (dagger_right_cross T D A N k b)
  rw [D.dag_dag] at h
  exact h.symm

theorem loopBraid_dagger (T : TLCat.{u} K) (D : TLCat.Dagger T) (A : K) (n : ℕ) :
    D.dag (loopBraid T A n) = loopBraid T A n := by
  unfold loopBraid
  rw [D.dag_mul, dagger_left_cross, dagger_right_cross]

theorem bareEncircling_dagger (T : TLCat.{u} K) (D : TLCat.Dagger T) (A : K) (n : ℕ) :
    D.dag (bareEncircling T A n) = bareEncircling T A n := by
  unfold bareEncircling
  rw [D.dag_comp, D.dag_comp, D.dag_cup n n le_rfl, D.dag_cap n n le_rfl,
    D.dag_wr, loopBraid_dagger]
  rw [T.comp_assoc]

/-- Mirror the actual cup slide; no abstract cap naturality is assumed. -/
theorem bareEncircling_cap (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (n i : ℕ) (hi : i ≤ n) :
    T.comp (bareEncircling T A n) (T.cap n i) =
      T.comp (T.cap n i) (bareEncircling T A (n + 2)) := by
  have h := congrArg (fun x => D.dag x) (bareEncircling_cup T A hA hδ n i hi)
  simp only [D.dag_comp, D.dag_cup n i hi, bareEncircling_dagger] at h
  exact h.symm

/-- Naturality on every generated TL morphism follows from actual positional
cup/cap slides and linearity. No channel eigenvalue is assumed. -/
theorem bareEncircling_natural (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    {n m : ℕ} {x : T.Hom n m} (hx : x ∈ T.Gen n m) :
    T.comp (bareEncircling T A m) x = T.comp x (bareEncircling T A n) := by
  have hw : ∀ (p q : ℕ) (u : T.Hom p q), T.Word p q u →
      T.comp (bareEncircling T A q) u = T.comp u (bareEncircling T A p) := by
    intro p q u hu
    induction hu with
    | id => rw [T.comp_id, T.id_comp]
    | cup i hi _ ih =>
      rw [← T.comp_assoc, bareEncircling_cup T A hA hδ _ i hi,
        T.comp_assoc, ih, ← T.comp_assoc]
    | cap i hi _ ih =>
      rw [← T.comp_assoc, bareEncircling_cap T D A hA hδ _ i hi,
        T.comp_assoc, ih, ← T.comp_assoc]
  induction hx using Submodule.span_induction with
  | mem x hx => exact hw _ _ x hx
  | zero => rw [T.comp_zero, T.zero_comp]
  | add x y _ _ hx hy =>
    rw [T.comp_add_right, T.comp_add_left, hx, hy]
  | smul c x _ hx =>
    rw [T.comp_smul_right, T.comp_smul_left, hx]

/-- Projecting the enclosed color is exactly the previously evaluated diagram.
The bare loop itself retains all lower fusion channels. -/
theorem bareEncircling_project (T : TLCat.{u} K) (A : K) (n : ℕ) :
    T.comp (bareEncircling T A n) (T.f n n) = encirclingDiagram T A n := by
  have hf : T.ff (n + 1) n 1 = T.f (n + 1) n := by
    unfold TLCat.ff TLCat.fsh
    rw [JW.f_one, mul_one]
  unfold bareEncircling encirclingDiagram
  rw [T.comp_assoc, T.comp_assoc, ← T.f_cup n n n le_rfl le_rfl,
    ← T.comp_assoc (T.wr (loopBraid T A n)),
    ← T.wr_f (n + 1) n (by omega), ← T.wr_comp]
  rw [hf]
  rfl

/-- The genuine encircling loop acts on every colored fusion vertex by its
channel eigenvalue. The whole enclosed a+b block is not projected. -/
theorem bareEncircling_Vg (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (a b c : ℕ)
    (hΔ : ∀ k ≤ c + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ c + 2 → Engine.qint A i ≠ 0) :
    T.comp (bareEncircling T A (a + b)) (T.Vg a b c) =
      (-Engine.casimir A c) • T.Vg a b c := by
  rw [bareEncircling_natural T D A hA hδ (T.VgM_mem_gen _ _ _ _)]
  have hv : T.comp (T.Vg a b c) (T.f c c) = T.Vg a b c :=
    T.VgM_f (fun k hk => hΔ k (by omega))
  have hn := bareEncircling_natural T D A hA hδ (T.A_le_gen c (T.f_mem_A c c le_rfl))
  calc
    T.comp (T.Vg a b c) (bareEncircling T A c) =
        T.comp (T.comp (T.Vg a b c) (T.f c c)) (bareEncircling T A c) := by rw [hv]
    _ = T.comp (T.Vg a b c) (encirclingDiagram T A c) := by
      rw [T.comp_assoc, ← hn, bareEncircling_project]
    _ = _ := by
      rw [encirclingDiagram_eq_all T A hA h4 hδ hδ0 c hΔ hq,
        T.comp_smul_right, hv]

#print axioms bareEncircling_Vg
#print axioms bareEncircling_natural
#print axioms bareEncircling_cap
#print axioms left_cross_cup
#print axioms bareEncircling_cup
end JonesRec.Skein
