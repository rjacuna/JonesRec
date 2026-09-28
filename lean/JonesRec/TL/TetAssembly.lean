import JonesRec.TL.TetLemma2
import JonesRec.TL.TetLemma2s

/-!
# The tetrahedral net: normal form, the three recursions and the base (plan §4.3)

`HX = S ∘ R ∘ X : e → b ⊗ c` (`TetNet.lean`) satisfies, in one fixed Hom type,
* `HX_Rf` (Wenzl on the `f` box), `HX_Ra` (Wenzl on the `a` box, `m3 = 0`), `HX_Rd` (Wenzl on the `d` box,
  `n2 = 0`), with their zero variants;
* `HX_base`: when two of the face colours `m1, n2, m3` vanish, `HX` is the vertex `V(b, c; e)`.

The normal form `HXnf` keeps one box per inner edge (`HX_eq_nf`; `HX_eq_nfT` is the same written in `T`).

Zero variants (a corner colour `0` makes a term absent): `HX_Rf_X0` (`m1 = 0`), `HX_Rf_R0` (`m2 = 0`),
`HX_Rf_S0` (`p3 = 0`), `HX_Rf_X0R0`, `HX_Rf_X0S0`; `HX_Ra_pX0` (`p1 = 0`), `HX_Ra_pR0` (`p2 = 0`);
`HX_Rd_X0` (`n1 = 0`), `HX_Rd_S0` (`n3 = 0`); in each the vanishing half of term 2 is the matching zero form of
Lemma 2 (or `rho 0 = 0`), and term 1 is the same as in the generic case.

`cap_PV_bLast_pad` reads Lemma 2 form (1) on a vertex with one strand of padding off the unpadded form (by `wr`), so
that `HX_Rf` needs `Δ` only up to the largest level of the net, as stated in the plan.

**Deviation from the plan:** `HX_base` has one extra hypothesis, `m3 ≤ d` (S's colour `n3` is not negative); the
plan's statement is not provable without it (see the docstring of `HX_base`).
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

open JW

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### Small helpers -/

/-- The dual vertex of level `0` in the left-shifted category is a shifted box. -/
theorem shiftL_PVs_zero (hδ : T.δ ≠ 0) (k c p a d : ℕ) (h : a + d = c) (hΔ : ∀ j, j < c → Δ T.δ j ≠ 0) :
    (T.shiftL k hδ).PVs c p 0 a d c = T.fsh (k + c) k c := by
  rw [(T.shiftL k hδ).PVs_zero c p a d c h le_rfl hΔ, T.shiftL_f k hδ c c le_rfl]

/-- A shifted block inside the big box `fsh (b + c) b c` is absorbed, through the cast. -/
theorem top_absorb (N b c k j : ℕ) (h : N = b + c) (hk : b ≤ k) (hkj : k + j ≤ b + c)
    (hΔ : ∀ i, i < c → Δ T.δ i ≠ 0) {Z : ℕ} (W : T.Hom Z N) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.fsh N k j) W)) =
      T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) W) := by
  subst h
  rw [T.eqH_self, T.id_comp, T.id_comp, ← T.comp_assoc, ← T.mul_def,
    (T.fsh_mul_fsh (b + c) b c k j hk hkj le_rfl (fun i hi => hΔ i (by omega))).1]

/-- R's input box is absorbed by X's `a` box. -/
theorem PV_comp_ff {Z : ℕ} (C p m a b a0 d : ℕ) (W : T.Hom Z C) (had : a0 + d ≤ C)
    (hΔ : ∀ k, k < a0 → Δ T.δ k ≠ 0) :
    T.comp (T.PV C p m a b a0) (T.comp (T.ff C a0 d) W) =
      T.comp (T.ff (C + 2 * m) a b) (T.comp (T.cupsG C p m) (T.comp (T.ff C a0 d) W)) := by
  unfold PV
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.f C a0), ← T.mul_def, ff, ← mul_assoc,
    JW.idem (T.tl C) a0 (by show a0 ≤ C; omega) (fun k hk => hΔ k hk)]

/-- R's `f` box is absorbed by S's big box. -/
theorem top_ff (N b c f : ℕ) (h : N = b + c) (hf : f ≤ c) (hΔ : ∀ i, i < c → Δ T.δ i ≠ 0) {Z : ℕ}
    (W : T.Hom Z N) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.ff N b f) W)) =
      T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.f N b) W)) := by
  rw [ff, T.f_comm_fsh N b b f le_rfl (by omega), T.mul_def, T.comp_assoc,
    T.top_absorb N b c b f h le_rfl (by omega) hΔ]

/-- A block right of R's arcs rises past them and `f b`, into S's big box. -/
theorem top_cupsG_fsh (N b c q m k j : ℕ) (h : N + 2 * m = b + c) (hq : q ≤ k) (hkj : k + j ≤ N)
    (hb : b ≤ k + 2 * m) (hΔ : ∀ i, i < c → Δ T.δ i ≠ 0) {Z : ℕ} (W : T.Hom Z N) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.f (N + 2 * m) b)
      (T.comp (T.cupsG N q m) (T.comp (T.fsh N k j) W)))) =
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.f (N + 2 * m) b) (T.comp (T.cupsG N q m) W))) := by
  rw [← T.comp_assoc (T.cupsG _ _ _), ← T.fsh_cupsG N q m k j hq hkj, T.comp_assoc, ← T.comp_assoc (T.f _ b),
    ← T.mul_def, T.f_comm_fsh (N + 2 * m) b (k + 2 * m) j hb (by omega), T.mul_def, T.comp_assoc,
    T.top_absorb (N + 2 * m) b c (k + 2 * m) j h hb (by omega) hΔ]

/-- A block equal to the `b` leg is absorbed by the vertex. -/
theorem fshB_PV (C p m a b c : ℕ) (hab : a + b ≤ C + 2 * m) (hΔ : ∀ k, k < C + 2 * m → Δ T.δ k ≠ 0) :
    T.comp (T.fsh (C + 2 * m) a b) (T.PV C p m a b c) = T.PV C p m a b c := by
  unfold PV
  rw [← T.comp_assoc, ← T.mul_def, ff, ← mul_assoc, ← T.f_comm_fsh (C + 2 * m) a a b le_rfl hab, mul_assoc,
    (T.fsh_mul_fsh (C + 2 * m) a b a b le_rfl le_rfl hab (fun k hk => hΔ k (by omega))).1]

/-- Two stacked vertices: the upper one's input box is absorbed by the lower one's `a` box. -/
theorem PV_comp_PV (C p0 m0 a d c0 p m a' b' : ℕ) (had : a + d ≤ C + 2 * m0)
    (hΔ : ∀ k, k < C + 2 * m0 → Δ T.δ k ≠ 0) :
    T.comp (T.PV (C + 2 * m0) p m a' b' a) (T.PV C p0 m0 a d c0) =
      T.comp (T.ff (C + 2 * m0 + 2 * m) a' b') (T.comp (T.cupsG (C + 2 * m0) p m) (T.PV C p0 m0 a d c0)) := by
  show T.comp (T.comp (T.ff _ a' b') (T.comp (T.cupsG _ p m) (T.f _ a))) _ = _
  rw [T.comp_assoc, T.comp_assoc, T.fA_PV C p0 m0 a d c0 a le_rfl had hΔ]

/-- `fsh b f ∘ ff b f = fsh b f ∘ f b`. -/
theorem fsh_comp_ff (N b f : ℕ) (hbf : b + f ≤ N) (hΔ : ∀ k, k < N → Δ T.δ k ≠ 0) {Z : ℕ} (W : T.Hom Z N) :
    T.comp (T.fsh N b f) (T.comp (T.ff N b f) W) = T.comp (T.fsh N b f) (T.comp (T.f N b) W) := by
  rw [← T.comp_assoc, ← T.mul_def, ff, T.f_comm_fsh N b b f le_rfl hbf, ← mul_assoc,
    (T.fsh_mul_fsh N b f b f le_rfl le_rfl hbf (fun k hk => hΔ k (by omega))).1, T.mul_def, T.comp_assoc]

/-- A cap after a cast, when the source is only propositionally of the form `n + 2`. -/
theorem cap_eqH2 {N n n' : ℕ} (h : N = n' + 2) (h2 : N = n + 2) (i : ℕ) :
    T.comp (T.cap n' i) (T.eqH h) = T.comp (T.eqH (by omega : n = n')) (T.comp (T.cap n i) (T.eqH h2)) := by
  obtain rfl : n = n' := by omega
  subst h
  rw [T.eqH_self, T.eqH_self, T.comp_id, T.id_comp]

/-- Lemma 2, form (2), read in `T.shiftL k hδ` and written in `T`. -/
theorem PVs_cup_aLast_T (hδ : T.δ ≠ 0) {Z : ℕ} (k C p m n c M : ℕ) (W : T.Hom Z M) (hM : M = k + (C + 2 * m))
    (H1 : M + 2 = k + C + 2 * m + 2) (H2 : M = k + (C + 2 * m)) (hc : c = n + p + 1) (hC : c ≤ C)
    (hΔ : ∀ i, i < C + 2 * m + 4 → Δ T.δ i ≠ 0) :
    T.comp (T.fsh (k + C) k c) (T.comp (T.capsG (k + C) (k + (p + 1)) (m + 1)) (T.comp (T.eqH H1)
      (T.comp (T.fsh (M + 2) (k + (p + 1 + m + 1)) (n + m + 1)) (T.comp (T.fsh (M + 2) k (p + 1 + m))
        (T.comp (T.cup M (k + (p + m))) W))))) =
    lam T.δ p m • T.comp ((T.shiftL k hδ).PVs C p m (p + m) (n + 1 + m) c) (T.comp (T.eqH H2) W) := by
  subst hM
  rw [T.eqH_self, T.id_comp]
  have key := (T.shiftL k hδ).PVs_cup_aLast C p m n c hc hC hΔ
  rw [T.shiftL_f k hδ C c hC, T.shiftL_f k hδ (C + 2 * (m + 1)) (p + 1 + m) (by omega),
    T.shiftL_fsh k hδ (C + 2 * (m + 1)) (p + 1 + m + 1) (n + m + 1) (by omega), T.shiftL_capsG] at key
  simp only [shiftL_comp, T.comp_assoc] at key
  rw [← T.comp_smul_left]
  refine Eq.trans ?_ (congrArg (fun x => T.comp x W) key)
  simp only [T.comp_assoc]
  rfl

/-- Lemma 2, form (6), read in `T.shiftL k hδ` and written in `T`. -/
theorem PVs_cup_bFirst_T (hδ : T.δ ≠ 0) {Z : ℕ} (k C p m n c M : ℕ) (W : T.Hom Z M) (hM : M = k + (C + 2 * m))
    (H1 : M + 2 = k + C + 2 * m + 2) (H2 : M = k + (C + 2 * m)) (hc : c = n + 1 + p) (hC : c ≤ C)
    (hΔ : ∀ i, i < C + 2 * m + 4 → Δ T.δ i ≠ 0) :
    T.comp (T.fsh (k + C) k c) (T.comp (T.capsG (k + C) (k + p) (m + 1)) (T.comp (T.eqH H1)
      (T.comp (T.fsh (M + 2) k (p + m + 1)) (T.comp (T.fsh (M + 2) (k + (p + m + 2)) (n + m + 1))
        (T.comp (T.cup M (k + (p + m + 1))) W))))) =
    lam T.δ n m • T.comp ((T.shiftL k hδ).PVs C (p + 1) m (p + 1 + m) (n + m) c) (T.comp (T.eqH H2) W) := by
  subst hM
  rw [T.eqH_self, T.id_comp]
  have key := (T.shiftL k hδ).PVs_cup_bFirst C p m n c hc hC hΔ
  rw [T.shiftL_f k hδ C c hC, T.shiftL_f k hδ (C + 2 * (m + 1)) (p + m + 1) (by omega),
    T.shiftL_fsh k hδ (C + 2 * (m + 1)) (p + m + 2) (n + m + 1) (by omega), T.shiftL_capsG] at key
  simp only [shiftL_comp, T.comp_assoc] at key
  rw [← T.comp_smul_left]
  refine Eq.trans ?_ (congrArg (fun x => T.comp x W) key)
  simp only [T.comp_assoc]
  rfl

/-! ### The normal form -/

/-- **Normal form, in `T`.** S's `d` box goes down into X's, S's `f` box merges with R's, R's input box is
absorbed by X's. -/
theorem HX_eq_nfT (hδ : T.δ ≠ 0) (e p1 m1 a d p2 m2 b f p3 m3 c : ℕ) (h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3))
    (hX : a + d = e + 2 * m1) (hR : b + f = a + 2 * m2) (hS : f + d = c + 2 * m3) (hp : p2 ≤ a)
    (hΔ : ∀ k, k ≤ e + 2 * m1 + 2 * m2 → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h =
      T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + p3) m3)
        (T.comp (T.eqH (by omega : e + 2 * m1 + 2 * m2 = b + c + 2 * m3))
          (T.comp (T.fsh (e + 2 * m1 + 2 * m2) b f) (T.comp (T.f (e + 2 * m1 + 2 * m2) b)
            (T.comp (T.cupsG (e + 2 * m1) p2 m2) (T.PV e p1 m1 a d e)))))) := by
  unfold HX
  rw [T.shiftL_PVs hδ b c p3 m3 f d c le_rfl hS.le]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH h), T.eqH_comp_eqH, ← T.comp_assoc (T.fsh _ (b + f) d), ← T.eqH_fsh,
    T.comp_assoc (T.eqH _), ← T.comp_assoc (T.fsh _ b f) (T.eqH _), ← T.eqH_fsh, T.comp_assoc (T.eqH _),
    show b + f = a + 2 * m2 from hR, ← T.comp_assoc (T.fsh _ (a + 2 * m2) d),
    T.fsh_PV (e + 2 * m1) p2 m2 b f a a d le_rfl hp (by omega) (by omega), T.comp_assoc,
    T.fshB_PV e p1 m1 a d e (by omega) (fun k hk => hΔ k (by omega)),
    T.PV_comp_PV e p1 m1 a d e p2 m2 b f (by omega) (fun k hk => hΔ k (by omega)),
    T.fsh_comp_ff _ b f (by omega) (fun k hk => hΔ k (by omega))]

/-- The normal form (plan §4.3): one box per inner edge; `B` is the box of the `f` edge. -/
noncomputable def HXnf (hδ : T.δ ≠ 0) (e p1 m1 a d p2 m2 b p3 m3 c : ℕ) (h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3))
    (B : T.End (e + 2 * m1 + 2 * m2)) : T.Hom e (b + c) :=
  T.comp (T.comp ((T.shiftL b hδ).f c c) ((T.shiftL b hδ).capsG c p3 m3))
    (T.comp (T.eqH h) (T.comp B (T.comp (T.comp (T.f (e + 2 * m1 + 2 * m2) b) (T.cupsG (e + 2 * m1) p2 m2))
      (T.PV e p1 m1 a d e))))

theorem HX_eq_nf (hδ : T.δ ≠ 0) (e p1 m1 a d p2 m2 b f p3 m3 c : ℕ) (h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3))
    (hX : a + d = e + 2 * m1) (hR : b + f = a + 2 * m2) (hS : f + d = c + 2 * m3) (hp : p2 ≤ a)
    (hΔ : ∀ k, k ≤ e + 2 * m1 + 2 * m2 → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h =
      T.HXnf hδ e p1 m1 a d p2 m2 b p3 m3 c h (T.fsh (e + 2 * m1 + 2 * m2) b f) := by
  rw [T.HX_eq_nfT hδ e p1 m1 a d p2 m2 b f p3 m3 c h hX hR hS hp hΔ]
  unfold HXnf
  rw [T.shiftL_f b hδ c c le_rfl, T.shiftL_capsG]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH h), T.eqH_comp_eqH]

/-! ### Pilot: `R_a`, term 1 vanishes -/

/-- `R_a`, term 1 (`m3 = 0`): X's innermost cup rises past R's arcs and turns back into S's box. -/
theorem Ra_t1 (hδ : T.δ ≠ 0) {Z : ℕ} (C q m2 b c i : ℕ) (Y : T.Hom Z C) (h : C + 2 + 2 * m2 = b + c)
    (hq : q ≤ i) (hiC : i ≤ C) (hb : b ≤ i + 2 * m2) (hbc : i + 2 * m2 + 2 ≤ b + c)
    (hΔ : ∀ j, j < c → Δ T.δ j ≠ 0) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.f (C + 2 + 2 * m2) b)
      (T.comp (T.cupsG (C + 2) q m2) (T.comp (T.f (C + 2) i) (T.comp (T.cup C i) Y))))) = 0 := by
  rw [← T.comp_assoc (T.f (C + 2) i), T.f_cup C i i le_rfl hiC, T.comp_assoc,
    ← T.comp_assoc (T.cupsG _ _ _), T.cupsG_cupR C q m2 i hq hiC, T.comp_assoc,
    ← T.comp_assoc (T.f _ b) (T.eqH _), ← T.eqH_f, T.comp_assoc, ← T.comp_assoc (T.eqH h), T.eqH_comp_eqH]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.f _ b), T.f_cup (C + 2 * m2) (i + 2 * m2) b hb (by omega), T.comp_assoc,
    ← T.comp_assoc (T.fsh _ _ _), ← T.eqH_fsh, T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _),
    T.fsh_cup_eq_zero (C + 2 * m2) (i + 2 * m2) b c hδ hb hbc (by omega) (by omega) hΔ]
  simp only [T.zero_comp, T.comp_zero]

/-- `R_a`, the Wenzl split on X's `a` box (`m3 = 0`): term 1 vanishes (`Ra_t1`); term 2 is `e = cup ∘ cap`. -/
theorem Ra_split (hδ : T.δ ≠ 0) {Z Z1 : ℕ} (C q m2 b f c d i j : ℕ) (Y1 : T.Hom Z1 C) (Y2 : T.Hom Z Z1)
    (h : C + 2 + 2 * m2 = b + c) (hq : q ≤ i + 1) (hb : b ≤ i + 1 + 2 * m2) (hj : j = i + 1) (hfc : f ≤ c)
    (hd : 1 ≤ d) (hiC : i + 2 + d ≤ C + 2) (hΔ : ∀ k, k < C + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.PV (C + 2) q m2 b f (i + 2))
      (T.comp (T.ff (C + 2) (i + 2) d) (T.comp (T.comp (T.cup C j) Y1) Y2)))) =
    -(rho T.δ (i + 1) • T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h)
      (T.comp (T.comp (T.ff (C + 2 + 2 * m2) b f) (T.comp (T.cupsG (C + 2) q m2)
        (T.comp (T.f (C + 2) (i + 1)) (T.cup C i))))
      (T.comp (T.cap C i) (T.comp (T.f (C + 2) (i + 1) * T.fsh (C + 2) (i + 2) d)
          (T.comp (T.comp (T.cup C j) Y1) Y2)))))) := by
  subst hj
  simp only [T.comp_assoc (T.cup C _)]
  have hΔc : ∀ k, k < c → Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  rw [T.PV_comp_ff (C + 2) q m2 b f (i + 2) d _ hiC (fun k hk => hΔ k (by omega)),
    T.top_ff (C + 2 + 2 * m2) b c f h hfc hΔc]
  rw [ff, show T.f (C + 2) (i + 2) = T.f (C + 2) (i + 1 + 1) from rfl, T.f_succ_rho, sub_mul,
    T.comp_sub_left, T.comp_sub_right, T.comp_sub_right, T.comp_sub_right, T.comp_sub_right]
  -- term 1
  rw [T.f_comm_fsh (C + 2) (i + 1) (i + 2) d (by omega) (by omega), T.mul_def (T.fsh _ _ _), T.comp_assoc (T.fsh _ _ _),
    T.top_cupsG_fsh (C + 2) b c q m2 (i + 2) d h (by omega) (by omega) (by omega) hΔc,
    T.Ra_t1 hδ C q m2 b c (i + 1) (T.comp Y1 Y2) h (by omega) (by omega) (by omega) (by omega) hΔc, zero_sub]
  -- term 2
  rw [smul_mul_assoc, T.comp_smul_left]
  simp only [T.comp_smul_right]
  rw [mul_assoc (T.f _ _ * T.e _ _), mul_assoc (T.f _ _), T.e_eq C i (by omega), T.mul_def (T.f _ _),
    T.mul_def (T.comp _ _)]
  simp only [T.comp_assoc]
  rw [← T.top_ff (C + 2 + 2 * m2) b c f h hfc hΔc]
  rw [T.f_comm_fsh (C + 2) (i + 1) (i + 2) d (by omega) (by omega), T.mul_def (T.fsh _ _ _), T.comp_assoc (T.fsh _ _ _)]

/-- `R_a` in generic form (`m3 = 0`): term 2 is Lemma 2 at X (the hypothesis `hW`) and at R (`PV_cup_cLast`). -/
theorem Ra_gen (hδ : T.δ ≠ 0) {Z Z1 : ℕ} (C p2 m2 n2 b c d i j : ℕ) (Y1 : T.Hom Z1 C) (Y2 : T.Hom Z Z1)
    (V : T.Hom Z C) (lamX : K)
    (h : C + 2 + 2 * m2 = b + c) (h' : C + 2 * (m2 + 1) = b + c)
    (hb : b = p2 + m2 + 1) (hi : i = n2 + p2) (hj : j = i + 1) (hc : n2 + m2 + 1 + d = c) (hd : 1 ≤ d)
    (hiC : i + 2 + d ≤ C + 2) (hΔ : ∀ k, k < C + 2 * m2 + 2 → Δ T.δ k ≠ 0)
    (hW : T.comp (T.cap C i) (T.comp (T.f (C + 2) (i + 1) * T.fsh (C + 2) (i + 2) d)
      (T.comp (T.comp (T.cup C j) Y1) Y2)) = lamX • V) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.PV (C + 2) (p2 + 1) m2 b (n2 + m2 + 1) (i + 2))
      (T.comp (T.ff (C + 2) (i + 2) d) (T.comp (T.comp (T.cup C j) Y1) Y2)))) =
    (-rho T.δ (i + 1) * lamX * lam T.δ p2 n2) •
      T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h') (T.comp (T.PV C p2 (m2 + 1) b (n2 + m2 + 1) i) V)) := by
  rw [T.Ra_split hδ C (p2 + 1) m2 b (n2 + m2 + 1) c d i j Y1 Y2 h (by omega) (by omega) hj (by omega) hd hiC hΔ, hW]
  subst hb hi
  have hP := T.PV_cup_cLast C p2 m2 n2 (by omega) hΔ
  rw [show p2 + 1 + m2 = p2 + m2 + 1 by omega, show n2 + 1 + m2 = n2 + m2 + 1 by omega] at hP
  rw [hP]
  simp only [T.comp_smul_left, T.comp_smul_right, smul_smul]
  rw [T.comp_assoc (T.eqH _), ← T.comp_assoc (T.eqH h), T.eqH_comp_eqH, ← neg_smul]
  congr 1
  ring

/-- `R_a` with a zero corner at X: the lower half of term 2 vanishes. -/
theorem Ra_zeroX (hδ : T.δ ≠ 0) {Z Z1 : ℕ} (C q m2 b f c d i j : ℕ) (Y1 : T.Hom Z1 C) (Y2 : T.Hom Z Z1)
    (h : C + 2 + 2 * m2 = b + c) (hq : q ≤ i + 1) (hb : b ≤ i + 1 + 2 * m2) (hj : j = i + 1) (hfc : f ≤ c)
    (hd : 1 ≤ d) (hiC : i + 2 + d ≤ C + 2) (hΔ : ∀ k, k < C + 2 * m2 + 2 → Δ T.δ k ≠ 0)
    (hW : T.comp (T.cap C i) (T.comp (T.f (C + 2) (i + 1) * T.fsh (C + 2) (i + 2) d)
      (T.comp (T.comp (T.cup C j) Y1) Y2)) = 0) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.PV (C + 2) q m2 b f (i + 2))
      (T.comp (T.ff (C + 2) (i + 2) d) (T.comp (T.comp (T.cup C j) Y1) Y2)))) = 0 := by
  rw [T.Ra_split hδ C q m2 b f c d i j Y1 Y2 h hq hb hj hfc hd hiC hΔ, hW]
  simp only [T.comp_zero, smul_zero, neg_zero]

/-- `R_a` with a zero corner at R (`p2 = 0`): the upper half of term 2 vanishes. -/
theorem Ra_zeroR (hδ : T.δ ≠ 0) {Z Z1 : ℕ} (C m2 f c d i j : ℕ) (Y1 : T.Hom Z1 C) (Y2 : T.Hom Z Z1)
    (h : C + 2 + 2 * m2 = m2 + c) (hf : f = i + 2 + m2) (hj : j = i + 1) (hfc : f ≤ c)
    (hd : 1 ≤ d) (hiC : i + 2 + d ≤ C + 2) (hΔ : ∀ k, k < C + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.fsh (m2 + c) m2 c) (T.comp (T.eqH h) (T.comp (T.PV (C + 2) 0 m2 m2 f (i + 2))
      (T.comp (T.ff (C + 2) (i + 2) d) (T.comp (T.comp (T.cup C j) Y1) Y2)))) = 0 := by
  rw [T.Ra_split hδ C 0 m2 m2 f c d i j Y1 Y2 h (by omega) (by omega) hj hfc hd hiC hΔ]
  subst hf
  rw [T.PV_cup_cLast_p0 C m2 i (by omega) hΔ]
  simp only [T.comp_zero, T.zero_comp, smul_zero, neg_zero]

/-- `R_a` at the corner `a = 1` (X = V(1, n, 0), R = V(m, 1, 0)): the Wenzl split is trivial and term 1 vanishes. -/
theorem Ra_corner (hδ : T.δ ≠ 0) {Z Z1 : ℕ} (C q m2 b f a c d j : ℕ) (Y1 : T.Hom Z1 C) (Y2 : T.Hom Z Z1)
    (h : C + 2 + 2 * m2 = b + c) (hq : q = 0) (hb : b = m2) (hf : f = m2 + 1) (ha : a = 1) (hj : j = 0)
    (hfc : m2 + 1 ≤ c) (hiC : 1 + d ≤ C + 2) (hΔ : ∀ k, k < C + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.eqH h) (T.comp (T.PV (C + 2) q m2 b f a)
      (T.comp (T.ff (C + 2) a d) (T.comp (T.comp (T.cup C j) Y1) Y2)))) = 0 := by
  subst hq hb hf ha hj
  have hΔc : ∀ k, k < c → Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  rw [T.PV_comp_ff (C + 2) 0 b b (b + 1) 1 d _ hiC (fun k hk => hΔ k (by omega)),
    T.top_ff (C + 2 + 2 * b) b c (b + 1) h hfc hΔc, ff, show T.f (C + 2) 1 = 1 from rfl, one_mul,
    T.top_cupsG_fsh (C + 2) b c 0 b 1 d h (by omega) (by omega) (by omega) hΔc, T.comp_assoc (T.cup C 0),
    ← T.id_comp (T.comp (T.cup C 0) _), ← T.one_def, show (1 : T.End (C + 2)) = T.f (C + 2) 0 from rfl]
  exact T.Ra_t1 hδ C 0 b b c 0 (T.comp Y1 Y2) h le_rfl (by omega) (by omega) (by omega) hΔc

/-- **`R_a`** (`m1, n2 ≥ 1`, `m3 = 0`): Wenzl on the `a` box, last strand. -/
theorem HX_Ra (hδ : T.δ ≠ 0) (n1 p1 m1 n2 p2 m2 n3 p3 : ℕ)
    (ha : p1 + m1 = n2 + p2) (hd : n1 + m1 + 1 = n3) (hf : n2 + m2 + 1 = p3)
    (hΔ : ∀ k, k ≤ n1 + p1 + 2 * m1 + 2 * m2 + 3 → Δ T.δ k ≠ 0) :
    T.HX hδ (n1 + p1 + 1) (p1 + 1) (m1 + 1) (p1 + m1 + 2) (n1 + m1 + 1) (p2 + 1) m2 (p2 + m2 + 1) (n2 + m2 + 1)
        p3 0 (n3 + p3) (by omega) =
      (-rho T.δ (p1 + m1 + 1) * lam T.δ p1 m1 * lam T.δ p2 n2) •
        T.HX hδ (n1 + p1 + 1) p1 m1 (p1 + m1) (n1 + m1 + 1) p2 (m2 + 1) (p2 + m2 + 1) (n2 + m2 + 1)
          p3 0 (n3 + p3) (by omega) := by
  have hΔc : ∀ k, k < n3 + p3 → Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  unfold HX
  rw [T.shiftL_PVs_zero hδ (p2 + m2 + 1) (n3 + p3) p3 (n2 + m2 + 1) (n1 + m1 + 1) (by omega) hΔc]
  have hX := T.cap_PV_aLast (n1 + p1 + 1) p1 m1 n1 (n1 + p1 + 1) (by omega) le_rfl (fun k hk => hΔ k (by omega))
  rw [show p1 + 1 + (m1 + 1) = p1 + m1 + 2 by omega, show n1 + 1 + m1 = n1 + m1 + 1 by omega] at hX
  exact T.Ra_gen hδ (n1 + p1 + 1 + 2 * m1) p2 m2 n2 (p2 + m2 + 1) (n3 + p3) (n1 + m1 + 1) (p1 + m1) (p1 + 1 + m1)
    (T.cupsG (n1 + p1 + 1) (p1 + 1) m1) (T.f (n1 + p1 + 1) (n1 + p1 + 1))
    (T.PV (n1 + p1 + 1) p1 m1 (p1 + m1) (n1 + m1 + 1) (n1 + p1 + 1)) (lam T.δ p1 m1) (by omega) (by omega) rfl ha
    (by omega) (by omega) (by omega) (by omega) (fun k hk => hΔ k (by omega)) hX

/-- `R_a`, zero variant: X's corner colour `p1` is `0` (then `HX = 0`). -/
theorem HX_Ra_pX0 (hδ : T.δ ≠ 0) (n1 m1 n2 p2 m2 n3 p3 : ℕ)
    (ha : m1 = n2 + p2) (hd : n1 + m1 + 1 = n3) (hf : n2 + m2 + 1 = p3)
    (hΔ : ∀ k, k ≤ n1 + 2 * m1 + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.HX hδ n1 0 (m1 + 1) (m1 + 1) (n1 + m1 + 1) p2 m2 (p2 + m2) (n2 + m2 + 1) p3 0 (n3 + p3) (by omega) = 0 := by
  have hΔc : ∀ k, k < n3 + p3 → Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  unfold HX
  rw [T.shiftL_PVs_zero hδ (p2 + m2) (n3 + p3) p3 (n2 + m2 + 1) (n1 + m1 + 1) (by omega) hΔc]
  obtain _ | m := m1
  · exact T.Ra_corner hδ (n1 + 2 * 0) p2 m2 (p2 + m2) (n2 + m2 + 1) (0 + 1) (n3 + p3) (n1 + 0 + 1) (0 + 0)
      (T.cupsG n1 0 0) (T.f n1 n1) (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega) (by omega)
      (fun k hk => hΔ k (by omega))
  · have hX := T.cap_PV_aLast_p0 n1 m n1 le_rfl (fun k hk => hΔ k (by omega))
    exact T.Ra_zeroX hδ (n1 + 2 * (m + 1)) p2 m2 (p2 + m2) (n2 + m2 + 1) (n3 + p3) (n1 + (m + 1) + 1) m (0 + (m + 1))
      (T.cupsG n1 0 (m + 1)) (T.f n1 n1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun k hk => hΔ k (by omega)) hX

/-- `R_a`, zero variant: R's corner colour `p2` is `0` (then `HX = 0`). -/
theorem HX_Ra_pR0 (hδ : T.δ ≠ 0) (n1 p1 m1 n2 m2 n3 p3 : ℕ)
    (ha : p1 + m1 + 1 = n2) (hd : n1 + m1 + 1 = n3) (hf : n2 + m2 + 1 = p3)
    (hΔ : ∀ k, k ≤ n1 + p1 + 2 * m1 + 2 * m2 + 3 → Δ T.δ k ≠ 0) :
    T.HX hδ (n1 + p1 + 1) (p1 + 1) (m1 + 1) (p1 + m1 + 2) (n1 + m1 + 1) 0 m2 m2 (n2 + m2 + 1)
        p3 0 (n3 + p3) (by omega) = 0 := by
  have hΔc : ∀ k, k < n3 + p3 → Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  unfold HX
  rw [T.shiftL_PVs_zero hδ m2 (n3 + p3) p3 (n2 + m2 + 1) (n1 + m1 + 1) (by omega) hΔc]
  exact T.Ra_zeroR hδ (n1 + p1 + 1 + 2 * m1) m2 (n2 + m2 + 1) (n3 + p3) (n1 + m1 + 1) (p1 + m1) (p1 + 1 + m1)
    (T.cupsG (n1 + p1 + 1) (p1 + 1) m1) (T.f (n1 + p1 + 1) (n1 + p1 + 1)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun k hk => hΔ k (by omega))

/-! ### `R_f`: Wenzl on the `f` box, last strand -/

/-- `R_f`, term 1: S's innermost cap passes the `f` box (now missing its last strand), `f b` and R's arcs, and
lands on X. -/
theorem Rf_t1 {Z : ℕ} (C0 q m b c q3 m3 f' i0 : ℕ) (X : T.Hom Z (C0 + 2))
    (H : C0 + 2 + 2 * m = b + c + 2 * m3 + 2) (H1 : C0 + 2 * m = b + c + 2 * m3) (hi : q3 + m3 = i0 + 2 * m)
    (hbf : b + f' ≤ i0 + 2 * m) (hq : q ≤ i0) (hiC : i0 ≤ C0) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (C0 + 2 + 2 * m) b f') (T.comp (T.f (C0 + 2 + 2 * m) b) (T.comp (T.cupsG (C0 + 2) q m) X))))) =
    T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 m3) (T.comp (T.eqH H1)
      (T.comp (T.fsh (C0 + 2 * m) b f') (T.comp (T.f (C0 + 2 * m) b)
        (T.comp (T.cupsG C0 q m) (T.comp (T.cap C0 i0) X)))))) := by
  rw [T.capsG_succ, T.comp_assoc (T.capsG _ _ _), ← T.comp_assoc (T.cap _ _) (T.eqH _), T.cap_eqH2 H (by omega : C0 + 2 + 2 * m = C0 + 2 * m + 2)]
  simp only [T.comp_assoc]
  rw [hi, ← T.comp_assoc (T.eqH (by omega : C0 + 2 + 2 * m = C0 + 2 * m + 2)) (T.fsh _ _ _), T.eqH_fsh,
    T.comp_assoc (T.fsh _ _ _), ← T.comp_assoc (T.cap _ _), T.L2_cap_fsh_R _ _ _ _ hbf (by omega),
    T.comp_assoc (T.fsh _ _ _), ← T.comp_assoc (T.eqH _) (T.f _ _), T.eqH_f, T.comp_assoc (T.f _ _),
    ← T.comp_assoc (T.cap _ _) (T.f _ _), T.cap_f _ _ _ (by omega) (by omega), T.comp_assoc (T.f _ _),
    ← T.comp_assoc (T.eqH _) (T.cupsG _ _ _), ← T.comp_assoc (T.cap _ _) (T.comp _ _),
    T.capR_cupsG C0 q m i0 hq hiC]
  simp only [T.comp_assoc]

/-- Lemma 2 form (1) with one strand of padding, read off the unpadded form by `wr`: this lowers the genericity
bound by one (the `Δ` levels needed are those of the unpadded vertex). -/
theorem cap_PV_bLast_pad (C' p m n c : ℕ) (hc : c = n + 1 + p) (hC : c ≤ C')
    (hΔ : ∀ k, k < C' + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C' + 1 + 2 * m) (p + m + 1 + n + m)) (T.comp (T.f (C' + 1 + 2 * m + 2) (p + m + 1) *
        T.fsh (C' + 1 + 2 * m + 2) (p + m + 1) (n + m + 1)) (T.comp (T.cupsG (C' + 1) p (m + 1)) (T.f (C' + 1) c))) =
      lam T.δ m n • T.PV (C' + 1) (p + 1) m (p + 1 + m) (n + m) c := by
  have h := congrArg T.wr (T.cap_PV_bLast C' p m n c hc hC hΔ)
  rw [T.wr_smul, show T.wr (T.PV C' (p + 1) m (p + 1 + m) (n + m) c) = T.wrn 1 (T.PV C' (p + 1) m (p + 1 + m) (n + m) c)
      from rfl, T.wrn_PV _ _ _ _ _ _ 1 (by omega) hC (by omega), T.wr_comp, T.wr_comp, T.wr_cap _ _ (by omega),
    T.wr_mul, T.wr_f _ _ (by omega), T.wr_fsh _ _ _ (by omega), T.wr_comp, T.wr_cupsG _ _ _ (by omega),
    T.wr_f _ _ hC] at h
  simp only [T.mul_def, T.comp_assoc] at h
  have E2 : C' + 1 + 2 * m = C' + 2 * m + 1 := by omega
  suffices key : T.comp (T.eqH E2) (T.comp (T.cap (C' + 1 + 2 * m) (p + m + 1 + n + m))
      (T.comp (T.f (C' + 1 + 2 * m + 2) (p + m + 1) * T.fsh (C' + 1 + 2 * m + 2) (p + m + 1) (n + m + 1))
        (T.comp (T.cupsG (C' + 1) p (m + 1)) (T.f (C' + 1) c)))) =
      T.comp (T.eqH E2) (lam T.δ m n • T.PV (C' + 1) (p + 1) m (p + 1 + m) (n + m) c) by
    have := congrArg (T.comp (T.eqH E2.symm)) key
    simp only [← T.comp_assoc, T.eqH_comp_eqH, T.eqH_self, T.id_comp] at this
    simpa only [T.comp_assoc] using this
  rw [T.comp_smul_right, ← T.comp_assoc, T.eqH_cap, T.comp_assoc, T.mul_def, T.comp_assoc,
    ← T.comp_assoc (T.eqH _) (T.f _ _), T.eqH_f, T.comp_assoc, ← T.comp_assoc (T.eqH _) (T.fsh _ _ _), T.eqH_fsh,
    T.comp_assoc]
  exact h

/-- `R_f`, term 2: `e = cup ∘ cap`; the cap is Lemma 2 at R, the cup is Lemma 2 at S. -/
theorem Rf_t2 (hδ : T.δ ≠ 0) {Z : ℕ} (C0 q m2 n2 b c p3 m3 n3 a d F2 D : ℕ) (X : T.Hom Z (C0 + 2))
    (H : C0 + 2 + 2 * m2 + 2 = b + c + 2 * m3 + 2) (H2 : C0 + 2 + 2 * m2 = b + (c + 2 * m3))
    (hb : b = q + m2 + 1) (ha : a = n2 + 1 + q) (hfS : p3 + m3 = n2 + m2)
    (hd : d = n3 + m3 + 1) (hc : c = n3 + p3 + 1) (had : a + d = C0 + 2) (hF2 : F2 = n2 + m2)
    (hD : D = n3 + 1 + m3) (hΔ : ∀ k, k < C0 + 2 * m2 + 5 → Δ T.δ k ≠ 0)
    (hXa : T.comp (T.f (C0 + 2) a) X = X) (hXd : T.comp (T.fsh (C0 + 2) a d) X = X) :
    -T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + (p3 + 1)) (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (rho T.δ (n2 + m2 + 1) • (T.fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1) *
          T.e (C0 + 2 + 2 * m2 + 2) (b + (n2 + m2 + 1)) * T.fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1)))
        (T.comp (T.f (C0 + 2 + 2 * m2 + 2) b) (T.comp (T.cupsG (C0 + 2) q (m2 + 1)) X))))) =
    (-rho T.δ (n2 + m2 + 1) * lam T.δ m2 n2 * lam T.δ p3 m3) •
      T.comp ((T.shiftL b hδ).PVs c p3 m3 F2 D c) (T.comp (T.eqH H2) (T.comp (T.PV (C0 + 2) (q + 1) m2 b F2 a) X)) := by
  subst hF2 hD
  -- the lower half: Lemma 2 at R
  have hlow : T.comp (T.cap (C0 + 2 + 2 * m2) (b + (n2 + m2))) (T.comp (T.fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1))
      (T.comp (T.f (C0 + 2 + 2 * m2 + 2) b) (T.comp (T.cupsG (C0 + 2) q (m2 + 1)) X))) =
      lam T.δ m2 n2 • T.comp (T.PV (C0 + 2) (q + 1) m2 b (n2 + m2) a) X := by
    have hP := T.cap_PV_bLast_pad (C0 + 1) q m2 n2 a (by omega) (by omega) (fun k hk => hΔ k (by omega))
    rw [show q + m2 + 1 + n2 + m2 = b + (n2 + m2) by omega, show q + 1 + m2 = b by omega, ← hb] at hP
    conv_lhs => rw [← hXa]
    rw [← T.comp_assoc (T.fsh _ _ _) (T.f _ _), ← T.mul_def,
      ← T.f_comm_fsh (C0 + 2 + 2 * m2 + 2) b b (n2 + m2 + 1) le_rfl (by omega), ← T.comp_assoc (T.cupsG _ _ _),
      ← T.comp_assoc (T.f _ _ * T.fsh _ _ _), ← T.comp_assoc (T.cap _ _)]
    erw [hP]
    rw [T.comp_smul_left]
  -- the upper half: Lemma 2 at S
  have hup : T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + (p3 + 1)) (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1)) (T.comp (T.cup (C0 + 2 + 2 * m2) (b + (n2 + m2)))
        (T.comp (T.PV (C0 + 2) (q + 1) m2 b (n2 + m2) a) X))))) =
      lam T.δ p3 m3 • T.comp ((T.shiftL b hδ).PVs c p3 m3 (n2 + m2) (n3 + 1 + m3) c)
        (T.comp (T.eqH H2) (T.comp (T.PV (C0 + 2) (q + 1) m2 b (n2 + m2) a) X)) := by
    subst hd
    conv_lhs => rw [← hXd]
    rw [← T.comp_assoc (T.PV _ _ _ _ _ _) (T.fsh _ _ _),
      ← T.fsh_PV (C0 + 2) (q + 1) m2 b (n2 + m2) a a (n3 + m3 + 1) le_rfl (by omega) (by omega) (by omega),
      T.comp_assoc (T.fsh _ _ _), ← T.comp_assoc (T.cup _ _) (T.fsh _ _ _),
      ← T.fsh_cup (C0 + 2 + 2 * m2) (b + (n2 + m2)) (a + 2 * m2) (n3 + m3 + 1) (by omega) (by omega)]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc (T.fsh _ b _) (T.fsh _ _ (n3 + m3 + 1)), ← T.mul_def,
      T.fsh_comm_fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1) (a + 2 * m2 + 2) (n3 + m3 + 1) (by omega) (by omega),
      T.mul_def, T.comp_assoc, show a + 2 * m2 + 2 = b + (p3 + 1 + m3 + 1) by omega,
      show n2 + m2 + 1 = p3 + 1 + m3 by omega, show b + (n2 + m2) = b + (p3 + m3) by omega,
      T.PVs_cup_aLast_T hδ b c p3 m3 n3 c (C0 + 2 + 2 * m2) _ H2 H H2 hc le_rfl
        (fun k hk => hΔ k (by omega)), hfS]
  rw [T.comp_smul_left]
  simp only [T.comp_smul_right]
  rw [mul_assoc, show T.e (C0 + 2 + 2 * m2 + 2) (b + (n2 + m2 + 1)) =
      T.comp (T.cup (C0 + 2 + 2 * m2) (b + (n2 + m2))) (T.cap (C0 + 2 + 2 * m2) (b + (n2 + m2))) from
      T.e_eq (C0 + 2 + 2 * m2) (b + (n2 + m2)) (by omega), T.mul_def, T.mul_def]
  simp only [T.comp_assoc]
  rw [hlow]
  simp only [T.comp_smul_right]
  rw [hup, smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

/-- `R_f` in generic form: Wenzl on the `f` box; term 1 is `cap_PV` at X (the hypothesis `hcap`), term 2 is Lemma 2
at R (`cap_PV_bLast`) and at S (`PVs_cup_aLast`). -/
theorem Rf_gen (hδ : T.δ ≠ 0) {Z : ℕ} (C0 q m2 n2 b c p3 m3 n3 a d i0 F2 D : ℕ) (X : T.Hom Z (C0 + 2))
    (X1 : T.Hom Z C0) (kap : K)
    (H : C0 + 2 + 2 * (m2 + 1) = b + c + 2 * m3 + 2) (H1 : C0 + 2 * (m2 + 1) = b + c + 2 * m3)
    (H2 : C0 + 2 + 2 * m2 = b + (c + 2 * m3))
    (hb : b = q + m2 + 1) (ha : a = n2 + 1 + q) (hi0 : i0 + 1 = a) (hfS : p3 + m3 = n2 + m2)
    (hd : d = n3 + m3 + 1) (hc : c = n3 + p3 + 1) (had : a + d = C0 + 2) (hF2 : F2 = n2 + m2)
    (hD : D = n3 + 1 + m3) (hΔ : ∀ k, k < C0 + 2 * m2 + 5 → Δ T.δ k ≠ 0)
    (hcap : T.comp (T.cap C0 i0) X = kap • X1) (hXa : T.comp (T.f (C0 + 2) a) X = X)
    (hXd : T.comp (T.fsh (C0 + 2) a d) X = X) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + (p3 + 1)) (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (C0 + 2 + 2 * (m2 + 1)) b (n2 + m2 + 2)) (T.comp (T.f (C0 + 2 + 2 * (m2 + 1)) b)
        (T.comp (T.cupsG (C0 + 2) q (m2 + 1)) X))))) =
    kap • T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + (p3 + 1)) m3) (T.comp (T.eqH H1)
      (T.comp (T.fsh (C0 + 2 * (m2 + 1)) b (n2 + m2 + 1)) (T.comp (T.f (C0 + 2 * (m2 + 1)) b)
        (T.comp (T.cupsG C0 q (m2 + 1)) X1))))) +
    (-rho T.δ (n2 + m2 + 1) * lam T.δ m2 n2 * lam T.δ p3 m3) •
      T.comp ((T.shiftL b hδ).PVs c p3 m3 F2 D c) (T.comp (T.eqH H2) (T.comp (T.PV (C0 + 2) (q + 1) m2 b F2 a) X)) := by
  rw [show T.fsh (C0 + 2 + 2 * (m2 + 1)) b (n2 + m2 + 2) = T.fsh _ b (n2 + m2 + 1 + 1) from rfl,
    T.fsh_succ_rho_last, T.comp_sub_left, T.comp_sub_right, T.comp_sub_right, T.comp_sub_right,
    T.Rf_t1 C0 q (m2 + 1) b c (b + (p3 + 1)) m3 (n2 + m2 + 1) i0 X H H1 (by omega) (by omega) (by omega)
      (by omega), hcap, sub_eq_add_neg]
  simp only [T.comp_smul_right]
  congr 1
  exact T.Rf_t2 hδ C0 q m2 n2 b c p3 m3 n3 a d F2 D X H H2 hb ha hfS hd hc had hF2 hD hΔ hXa hXd

/-- `R_f`, the Wenzl split, with term 2 left as a hypothesis (used for the zero variants). -/
theorem Rf_gen' {Z : ℕ} (C0 q mR b c q3 m3 f' i0 : ℕ) (X : T.Hom Z (C0 + 2)) (X1 : T.Hom Z C0) (kap : K)
    (Y2 : T.Hom Z (b + c)) (H : C0 + 2 + 2 * mR = b + c + 2 * m3 + 2) (H1 : C0 + 2 * mR = b + c + 2 * m3)
    (hi : q3 + m3 = i0 + 2 * mR) (hbf : b + f' ≤ i0 + 2 * mR) (hq : q ≤ i0) (hiC : i0 ≤ C0)
    (hcap : T.comp (T.cap C0 i0) X = kap • X1)
    (hT2 : -T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (rho T.δ f' • (T.fsh (C0 + 2 + 2 * mR) b f' * T.e (C0 + 2 + 2 * mR) (b + f') *
          T.fsh (C0 + 2 + 2 * mR) b f'))
        (T.comp (T.f (C0 + 2 + 2 * mR) b) (T.comp (T.cupsG (C0 + 2) q mR) X))))) = Y2) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (C0 + 2 + 2 * mR) b (f' + 1)) (T.comp (T.f (C0 + 2 + 2 * mR) b)
        (T.comp (T.cupsG (C0 + 2) q mR) X))))) =
    kap • T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 m3) (T.comp (T.eqH H1)
      (T.comp (T.fsh (C0 + 2 * mR) b f') (T.comp (T.f (C0 + 2 * mR) b) (T.comp (T.cupsG C0 q mR) X1))))) + Y2 := by
  rw [T.fsh_succ_rho_last, T.comp_sub_left, T.comp_sub_right, T.comp_sub_right, T.comp_sub_right,
    T.Rf_t1 C0 q mR b c q3 m3 f' i0 X H H1 hi hbf hq hiC, hcap, sub_eq_add_neg, hT2]
  simp only [T.comp_smul_right]

/-- `R_f`, term 2 is absent when the `f` edge has colour `1` (`rho 0 = 0`). -/
theorem Rf_T2_f1 {Z : ℕ} (C0 q mR b c q3 m3 : ℕ) (X : T.Hom Z (C0 + 2))
    (H : C0 + 2 + 2 * mR = b + c + 2 * m3 + 2) :
    -T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (rho T.δ 0 • (T.fsh (C0 + 2 + 2 * mR) b 0 * T.e (C0 + 2 + 2 * mR) (b + 0) *
          T.fsh (C0 + 2 + 2 * mR) b 0))
        (T.comp (T.f (C0 + 2 + 2 * mR) b) (T.comp (T.cupsG (C0 + 2) q mR) X))))) = 0 := by
  simp only [rho_zero, zero_smul, T.zero_comp, T.comp_zero, neg_zero]

/-- `R_f`, term 2 vanishes when R has no `m` arcs (the zero variant `cap_PV_bLast_m0` at R). -/
theorem Rf_t2_R0 {Z : ℕ} (C0 q b c q3 m3 f' a : ℕ) (X : T.Hom Z (C0 + 2))
    (H : C0 + 2 + 2 * 0 = b + c + 2 * m3 + 2) (ha : a = b + f' + 1) (haC : a ≤ C0 + 2)
    (hΔ : ∀ k, k < C0 + 2 → Δ T.δ k ≠ 0) (hXa : T.comp (T.f (C0 + 2) a) X = X) :
    -T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (rho T.δ f' • (T.fsh (C0 + 2 + 2 * 0) b f' * T.e (C0 + 2 + 2 * 0) (b + f') *
          T.fsh (C0 + 2 + 2 * 0) b f'))
        (T.comp (T.f (C0 + 2 + 2 * 0) b) (T.comp (T.cupsG (C0 + 2) q 0) X))))) = 0 := by
  obtain _ | n := f'
  · exact T.Rf_T2_f1 C0 q 0 b c q3 m3 X H
  subst ha
  have hz := T.cap_PV_bLast_m0 C0 b n (by omega) hΔ
  rw [show T.e (C0 + 2 + 2 * 0) (b + (n + 1)) = T.comp (T.cup C0 (b + n)) (T.cap C0 (b + n)) from
      T.e_eq C0 (b + n) (by omega), T.cupsG_zero, T.id_comp, ← hXa, mul_assoc, T.mul_def, T.mul_def]
  simp only [T.comp_smul_left, T.comp_assoc]
  rw [← T.comp_assoc (T.fsh _ _ _) (T.f _ _), ← T.mul_def,
    ← T.f_comm_fsh (C0 + 2 + 2 * 0) b b (n + 1) le_rfl (by omega), ← T.comp_assoc (T.f _ _ * T.fsh _ _ _),
    ← T.comp_assoc (T.cap _ _)]
  erw [hz]
  simp only [T.zero_comp, T.comp_zero, smul_zero, neg_zero]

/-- Lemma 2, zero variant of form (2), read in `T.shiftL k hδ` and written in `T`. -/
theorem PVs_cup_aLast_p0_T (hδ : T.δ ≠ 0) {Z : ℕ} (k C m n M s : ℕ) (W : T.Hom Z M)
    (hM : M = k + (C + 2 * (m + 1))) (hs : s = m + 2) (H1 : M + 2 = k + C + 2 * s) (hC : n ≤ C)
    (hΔ : ∀ i, i < C + 2 * m + 4 → Δ T.δ i ≠ 0) :
    T.comp (T.fsh (k + C) k n) (T.comp (T.capsG (k + C) (k + 0) s) (T.comp (T.eqH H1)
      (T.comp (T.fsh (M + 2) (k + (m + 2)) (n + m + 2)) (T.comp (T.fsh (M + 2) k (m + 1))
        (T.comp (T.cup M (k + m)) W))))) = 0 := by
  subst hM hs
  have key := (T.shiftL k hδ).PVs_cup_aLast_p0 C m n hC hΔ
  rw [T.shiftL_f k hδ C n hC, T.shiftL_f k hδ (C + 2 * (m + 2)) (m + 1) (by omega),
    T.shiftL_fsh k hδ (C + 2 * (m + 2)) (m + 2) (n + m + 2) (by omega), T.shiftL_capsG] at key
  have := congrArg (fun x => T.comp x W) key
  simp only [shiftL_comp, T.comp_assoc] at this
  exact this.trans (T.zero_comp W)

/-- `R_f`, term 2 vanishes when S's corner colour `p3` is `0` (the zero variant of Lemma 2 at S). -/
theorem Rf_t2_S0 (hδ : T.δ ≠ 0) {Z : ℕ} (C0 q m2 n2 b c m3 a d : ℕ) (X : T.Hom Z (C0 + 2))
    (H : C0 + 2 + 2 * m2 + 2 = b + c + 2 * m3 + 2)
    (hb : b = q + m2 + 1) (ha : a = n2 + 1 + q) (hm3 : m3 = n2 + m2 + 1) (hd : d = c + m3 + 1)
    (_had : a + d = C0 + 2) (hΔ : ∀ k, k < C0 + 2 * m2 + 5 → Δ T.δ k ≠ 0)
    (hXa : T.comp (T.f (C0 + 2) a) X = X) (hXd : T.comp (T.fsh (C0 + 2) a d) X = X) :
    -T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + 0) (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (rho T.δ (n2 + m2 + 1) • (T.fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1) *
          T.e (C0 + 2 + 2 * m2 + 2) (b + (n2 + m2 + 1)) * T.fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1)))
        (T.comp (T.f (C0 + 2 + 2 * m2 + 2) b) (T.comp (T.cupsG (C0 + 2) q (m2 + 1)) X))))) = 0 := by
  have hlow : T.comp (T.cap (C0 + 2 + 2 * m2) (b + (n2 + m2))) (T.comp (T.fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1))
      (T.comp (T.f (C0 + 2 + 2 * m2 + 2) b) (T.comp (T.cupsG (C0 + 2) q (m2 + 1)) X))) =
      lam T.δ m2 n2 • T.comp (T.PV (C0 + 2) (q + 1) m2 b (n2 + m2) a) X := by
    have hP := T.cap_PV_bLast_pad (C0 + 1) q m2 n2 a (by omega) (by omega) (fun k hk => hΔ k (by omega))
    rw [show q + m2 + 1 + n2 + m2 = b + (n2 + m2) by omega, show q + 1 + m2 = b by omega, ← hb] at hP
    conv_lhs => rw [← hXa]
    rw [← T.comp_assoc (T.fsh _ _ _) (T.f _ _), ← T.mul_def,
      ← T.f_comm_fsh (C0 + 2 + 2 * m2 + 2) b b (n2 + m2 + 1) le_rfl (by omega), ← T.comp_assoc (T.cupsG _ _ _),
      ← T.comp_assoc (T.f _ _ * T.fsh _ _ _), ← T.comp_assoc (T.cap _ _)]
    erw [hP]
    rw [T.comp_smul_left]
  have hup : T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + 0) (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1)) (T.comp (T.cup (C0 + 2 + 2 * m2) (b + (n2 + m2)))
        (T.comp (T.PV (C0 + 2) (q + 1) m2 b (n2 + m2) a) X))))) = 0 := by
    conv_lhs => rw [← hXd]
    rw [← T.comp_assoc (T.PV _ _ _ _ _ _) (T.fsh _ _ _),
      ← T.fsh_PV (C0 + 2) (q + 1) m2 b (n2 + m2) a a d le_rfl (by omega) (by omega) (by omega),
      T.comp_assoc (T.fsh _ _ _), ← T.comp_assoc (T.cup _ _) (T.fsh _ _ _),
      ← T.fsh_cup (C0 + 2 + 2 * m2) (b + (n2 + m2)) (a + 2 * m2) d (by omega) (by omega)]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc (T.fsh _ b _) (T.fsh _ _ d), ← T.mul_def,
      T.fsh_comm_fsh (C0 + 2 + 2 * m2 + 2) b (n2 + m2 + 1) (a + 2 * m2 + 2) d (by omega) (by omega),
      T.mul_def, T.comp_assoc, show a + 2 * m2 + 2 = b + (n2 + m2 + 2) by omega,
      show d = c + (n2 + m2) + 2 by omega,
      T.PVs_cup_aLast_p0_T hδ b c (n2 + m2) c (C0 + 2 + 2 * m2) (m3 + 1) _ (by omega) (by omega) H le_rfl
        (fun k hk => hΔ k (by omega))]
  rw [T.comp_smul_left]
  simp only [T.comp_smul_right]
  rw [mul_assoc, show T.e (C0 + 2 + 2 * m2 + 2) (b + (n2 + m2 + 1)) =
      T.comp (T.cup (C0 + 2 + 2 * m2) (b + (n2 + m2))) (T.cap (C0 + 2 + 2 * m2) (b + (n2 + m2))) from
      T.e_eq (C0 + 2 + 2 * m2) (b + (n2 + m2)) (by omega), T.mul_def, T.mul_def]
  simp only [T.comp_assoc]
  rw [hlow]
  simp only [T.comp_smul_right]
  rw [hup]
  simp only [smul_zero, neg_zero]

/-- **`R_f`** (`n2, m3 ≥ 1`): Wenzl on the `f` box, last strand (generic form: `m1, m2, p3 ≥ 1`). -/
theorem HX_Rf (hδ : T.δ ≠ 0) (n1 p1 m1 n2 p2 m2 n3 p3 m3 b c : ℕ)
    (hd : n1 + m1 = n3 + m3) (ha : p1 + m1 = n2 + p2) (hf : n2 + m2 = p3 + m3) (hb : b = p2 + m2 + 1)
    (hc : c = n3 + p3 + 1) (hΔ : ∀ k, k ≤ n1 + p1 + 2 * m1 + 2 * m2 + 4 → Δ T.δ k ≠ 0) :
    T.HX hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) p2 (m2 + 1) b (n2 + m2 + 2)
        (p3 + 1) (m3 + 1) c (by omega) =
      kappa T.δ n1 p1 (m1 + 1) • T.HX hδ (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) p2 (m2 + 1) b
          (n2 + m2 + 1) (p3 + 1) m3 c (by omega) +
        (-rho T.δ (n2 + m2 + 1) * lam T.δ m2 n2 * lam T.δ p3 m3) •
          T.HX hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (p2 + 1) m2 b (n2 + m2)
            p3 m3 c (by omega) := by
  rw [T.HX_eq_nfT hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) p2 (m2 + 1) b (n2 + m2 + 2) (p3 + 1)
      (m3 + 1) c _ (by omega) (by omega) (by omega) (by omega) (fun k hk => hΔ k (by omega)),
    T.HX_eq_nfT hδ (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) p2 (m2 + 1) b (n2 + m2 + 1) (p3 + 1) m3 c _ (by omega)
      (by omega) (by omega) (by omega) (fun k hk => hΔ k (by omega))]
  exact T.Rf_gen hδ (n1 + p1 + 2 * m1) p2 m2 n2 b c p3 m3 n3 (p1 + m1 + 1) (n1 + m1 + 1) (p1 + m1) (n2 + m2)
    (n1 + m1 + 1) (T.PV (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (n1 + p1))
    (T.PV (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) (n1 + p1)) (kappa T.δ n1 p1 (m1 + 1))
    (by omega) (by omega) (by omega) hb (by omega) rfl (by omega) (by omega) hc (by omega) rfl (by omega)
    (fun k hk => hΔ k (by omega))
    (T.cap_PV (n1 + p1) p1 m1 n1 (n1 + p1) rfl le_rfl (fun k hk => hΔ k (by omega)))
    (T.fA_PV (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (n1 + p1) (p1 + m1 + 1) le_rfl (by omega)
      (fun k hk => hΔ k (by omega)))
    (T.fshB_PV (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (n1 + p1) (by omega) (fun k hk => hΔ k (by omega)))

/-- `R_f`, zero variant: X has no `m` arcs (`m1 = 0`); the `kappa` term is absent. -/
theorem HX_Rf_X0 (hδ : T.δ ≠ 0) (e n1 p1 n2 p2 m2 n3 p3 m3 b c : ℕ) (he : e = n1 + p1)
    (hd : n1 = n3 + m3 + 1) (ha : p1 = n2 + 1 + p2) (hf : n2 + m2 = p3 + m3) (hb : b = p2 + m2 + 1)
    (hc : c = n3 + p3 + 1) (hΔ : ∀ k, k ≤ e + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 0 p1 n1 p2 (m2 + 1) b (n2 + m2 + 2) (p3 + 1) (m3 + 1) c (by omega) =
      (-rho T.δ (n2 + m2 + 1) * lam T.δ m2 n2 * lam T.δ p3 m3) •
        T.HX hδ e p1 0 p1 n1 (p2 + 1) m2 b (n2 + m2) p3 m3 c (by omega) := by
  obtain ⟨C0, rfl⟩ : ∃ C0, e = C0 + 2 := ⟨e - 2, by omega⟩
  rw [T.HX_eq_nfT hδ (C0 + 2) p1 0 p1 n1 p2 (m2 + 1) b (n2 + m2 + 2) (p3 + 1) (m3 + 1) c _ (by omega) (by omega)
    (by omega) (by omega) (fun k hk => hΔ k (by omega))]
  have hcap : T.comp (T.cap C0 (p1 - 1)) (T.PV (C0 + 2) p1 0 p1 n1 (C0 + 2)) = (0 : K) • (0 : T.Hom (C0 + 2) C0) := by
    rw [T.PV_zero (C0 + 2) p1 p1 n1 (C0 + 2) (by omega) le_rfl (fun k hk => hΔ k (by omega)),
      T.cap_f_eq_zero C0 (p1 - 1) (C0 + 2) hδ (by omega) le_rfl (by omega) (fun k hk => hΔ k (by omega)), zero_smul]
  refine (T.Rf_gen' C0 p2 (m2 + 1) b c (b + (p3 + 1)) m3 (n2 + m2 + 1) (p1 - 1) (T.PV (C0 + 2) p1 0 p1 n1 (C0 + 2))
    0 0 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcap
    (T.Rf_t2 hδ C0 p2 m2 n2 b c p3 m3 n3 p1 n1 (n2 + m2) n1 _ (by omega) (by omega) hb ha hf.symm hd hc (by omega)
      rfl (by omega) (fun k hk => hΔ k (by omega))
      (T.fA_PV (C0 + 2) p1 0 p1 n1 (C0 + 2) p1 le_rfl (by omega) (fun k hk => hΔ k (by omega)))
      (T.fshB_PV (C0 + 2) p1 0 p1 n1 (C0 + 2) (by omega) (fun k hk => hΔ k (by omega))))).trans ?_
  rw [zero_smul, zero_add]
  rfl

/-- `R_f`, zero variant: R has no `m` arcs (`m2 = 0`); the second term is absent. -/
theorem HX_Rf_R0 (hδ : T.δ ≠ 0) (n1 p1 m1 n2 p2 n3 p3 m3 b c : ℕ)
    (hd : n1 + m1 = n3 + m3) (ha : p1 + m1 = n2 + p2) (hf : n2 = p3 + m3) (hb : b = p2)
    (hc : c = n3 + p3) (hΔ : ∀ k, k ≤ n1 + p1 + 2 * m1 + 2 → Δ T.δ k ≠ 0) :
    T.HX hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) p2 0 b (n2 + 1) p3 (m3 + 1) c (by omega) =
      kappa T.δ n1 p1 (m1 + 1) • T.HX hδ (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) p2 0 b n2 p3 m3 c (by omega) := by
  rw [T.HX_eq_nfT hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) p2 0 b (n2 + 1) p3 (m3 + 1) c _ (by omega)
      (by omega) (by omega) (by omega) (fun k hk => hΔ k (by omega)),
    T.HX_eq_nfT hδ (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) p2 0 b n2 p3 m3 c _ (by omega) (by omega) (by omega)
      (by omega) (fun k hk => hΔ k (by omega))]
  exact (T.Rf_gen' (n1 + p1 + 2 * m1) p2 0 b c (b + p3) m3 n2 (p1 + m1)
    (T.PV (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (n1 + p1))
    (T.PV (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) (n1 + p1)) (kappa T.δ n1 p1 (m1 + 1)) 0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (T.cap_PV (n1 + p1) p1 m1 n1 (n1 + p1) rfl le_rfl (fun k hk => hΔ k (by omega)))
    (T.Rf_t2_R0 (n1 + p1 + 2 * m1) p2 b c (b + p3) m3 n2 (p1 + m1 + 1) _ _ (by omega) (by omega)
      (fun k hk => hΔ k (by omega))
      (T.fA_PV (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (n1 + p1) (p1 + m1 + 1) le_rfl (by omega)
        (fun k hk => hΔ k (by omega))))).trans (add_zero _)

/-- `R_f`, zero variant: S's corner colour `p3` is `0`; the second term is absent. -/
theorem HX_Rf_S0 (hδ : T.δ ≠ 0) (n1 p1 m1 n2 p2 m2 n3 m3 b c : ℕ)
    (hd : n1 + m1 = n3 + m3) (ha : p1 + m1 = n2 + p2) (hf : n2 + m2 + 1 = m3) (hb : b = p2 + m2 + 1)
    (hc : c = n3) (hΔ : ∀ k, k ≤ n1 + p1 + 2 * m1 + 2 * m2 + 4 → Δ T.δ k ≠ 0) :
    T.HX hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) p2 (m2 + 1) b (n2 + m2 + 2) 0 (m3 + 1) c (by omega) =
      kappa T.δ n1 p1 (m1 + 1) • T.HX hδ (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) p2 (m2 + 1) b (n2 + m2 + 1) 0 m3 c
        (by omega) := by
  rw [T.HX_eq_nfT hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) p2 (m2 + 1) b (n2 + m2 + 2) 0 (m3 + 1) c _
      (by omega) (by omega) (by omega) (by omega) (fun k hk => hΔ k (by omega)),
    T.HX_eq_nfT hδ (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) p2 (m2 + 1) b (n2 + m2 + 1) 0 m3 c _ (by omega) (by omega)
      (by omega) (by omega) (fun k hk => hΔ k (by omega))]
  exact (T.Rf_gen' (n1 + p1 + 2 * m1) p2 (m2 + 1) b c (b + 0) m3 (n2 + m2 + 1) (p1 + m1)
    (T.PV (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (n1 + p1))
    (T.PV (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) (n1 + p1)) (kappa T.δ n1 p1 (m1 + 1)) 0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (T.cap_PV (n1 + p1) p1 m1 n1 (n1 + p1) rfl le_rfl (fun k hk => hΔ k (by omega)))
    (T.Rf_t2_S0 hδ (n1 + p1 + 2 * m1) p2 m2 n2 b c m3 (p1 + m1 + 1) (n1 + m1 + 1) _ (by omega) hb (by omega)
      (by omega) (by omega) (by omega) (fun k hk => hΔ k (by omega))
      (T.fA_PV (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (n1 + p1) (p1 + m1 + 1) le_rfl (by omega)
        (fun k hk => hΔ k (by omega)))
      (T.fshB_PV (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (n1 + p1) (by omega)
        (fun k hk => hΔ k (by omega))))).trans (add_zero _)

/-- `R_f`, zero variant: `m1 = 0` and `m2 = 0` (then `HX = 0`). -/
theorem HX_Rf_X0R0 (hδ : T.δ ≠ 0) (e n1 p1 n2 p2 n3 p3 m3 b c : ℕ) (he : e = n1 + p1)
    (hd : n1 = n3 + m3 + 1) (ha : p1 = n2 + 1 + p2) (hf : n2 = p3 + m3) (hb : b = p2) (hc : c = n3 + p3)
    (hΔ : ∀ k, k ≤ e → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 0 p1 n1 p2 0 b (n2 + 1) p3 (m3 + 1) c (by omega) = 0 := by
  obtain ⟨C0, rfl⟩ : ∃ C0, e = C0 + 2 := ⟨e - 2, by omega⟩
  rw [T.HX_eq_nfT hδ (C0 + 2) p1 0 p1 n1 p2 0 b (n2 + 1) p3 (m3 + 1) c _ (by omega) (by omega)
    (by omega) (by omega) (fun k hk => hΔ k (by omega))]
  have hcap : T.comp (T.cap C0 (p1 - 1)) (T.PV (C0 + 2) p1 0 p1 n1 (C0 + 2)) = (0 : K) • (0 : T.Hom (C0 + 2) C0) := by
    rw [T.PV_zero (C0 + 2) p1 p1 n1 (C0 + 2) (by omega) le_rfl (fun k hk => hΔ k (by omega)),
      T.cap_f_eq_zero C0 (p1 - 1) (C0 + 2) hδ (by omega) le_rfl (by omega) (fun k hk => hΔ k (by omega)), zero_smul]
  refine (T.Rf_gen' C0 p2 0 b c (b + p3) m3 n2 (p1 - 1) (T.PV (C0 + 2) p1 0 p1 n1 (C0 + 2))
    0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcap
    (T.Rf_t2_R0 C0 p2 b c (b + p3) m3 n2 p1 _ _ (by omega) (by omega) (fun k hk => hΔ k (by omega))
      (T.fA_PV (C0 + 2) p1 0 p1 n1 (C0 + 2) p1 le_rfl (by omega) (fun k hk => hΔ k (by omega))))).trans ?_
  rw [zero_smul, zero_add]

/-- `R_f`, zero variant: `m1 = 0` and `p3 = 0` (then `HX = 0`). -/
theorem HX_Rf_X0S0 (hδ : T.δ ≠ 0) (e n1 p1 n2 p2 m2 n3 m3 b c : ℕ) (he : e = n1 + p1)
    (hd : n1 = n3 + m3 + 1) (ha : p1 = n2 + 1 + p2) (hf : n2 + m2 + 1 = m3) (hb : b = p2 + m2 + 1) (hc : c = n3)
    (hΔ : ∀ k, k ≤ e + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 0 p1 n1 p2 (m2 + 1) b (n2 + m2 + 2) 0 (m3 + 1) c (by omega) = 0 := by
  obtain ⟨C0, rfl⟩ : ∃ C0, e = C0 + 2 := ⟨e - 2, by omega⟩
  rw [T.HX_eq_nfT hδ (C0 + 2) p1 0 p1 n1 p2 (m2 + 1) b (n2 + m2 + 2) 0 (m3 + 1) c _ (by omega) (by omega)
    (by omega) (by omega) (fun k hk => hΔ k (by omega))]
  have hcap : T.comp (T.cap C0 (p1 - 1)) (T.PV (C0 + 2) p1 0 p1 n1 (C0 + 2)) = (0 : K) • (0 : T.Hom (C0 + 2) C0) := by
    rw [T.PV_zero (C0 + 2) p1 p1 n1 (C0 + 2) (by omega) le_rfl (fun k hk => hΔ k (by omega)),
      T.cap_f_eq_zero C0 (p1 - 1) (C0 + 2) hδ (by omega) le_rfl (by omega) (fun k hk => hΔ k (by omega)), zero_smul]
  refine (T.Rf_gen' C0 p2 (m2 + 1) b c (b + 0) m3 (n2 + m2 + 1) (p1 - 1) (T.PV (C0 + 2) p1 0 p1 n1 (C0 + 2))
    0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcap
    (T.Rf_t2_S0 hδ C0 p2 m2 n2 b c m3 p1 n1 _ (by omega) hb ha (by omega) (by omega) (by omega)
      (fun k hk => hΔ k (by omega))
      (T.fA_PV (C0 + 2) p1 0 p1 n1 (C0 + 2) p1 le_rfl (by omega) (fun k hk => hΔ k (by omega)))
      (T.fshB_PV (C0 + 2) p1 0 p1 n1 (C0 + 2) (by omega) (fun k hk => hΔ k (by omega))))).trans ?_
  rw [zero_smul, zero_add]

/-! ### `R_d`: Wenzl on the `d` box, first strand -/

/-- Regrouping six composable arrows before a tail. -/
theorem comp6 {n0 n1 n2 n3 n4 n5 n6 : ℕ} (x1 : T.Hom n5 n6) (x2 : T.Hom n4 n5) (x3 : T.Hom n3 n4)
    (x4 : T.Hom n2 n3) (x5 : T.Hom n1 n2) (x6 : T.Hom n0 n1) {Z : ℕ} (W : T.Hom Z n0) :
    T.comp x1 (T.comp x2 (T.comp x3 (T.comp x4 (T.comp x5 (T.comp x6 W))))) =
      T.comp (T.comp x1 (T.comp x2 (T.comp x3 (T.comp x4 (T.comp x5 x6))))) W := by
  simp only [T.comp_assoc]

/-- `R_d`, term 1 (`n2 = 0`): after peeling X's innermost cup and S's innermost cap, what remains is the partial
closure of the `n = 0` vertex R round its right side (`cap_PV_cup_n0`), which vanishes. -/
theorem Rd_t1 (hδ : T.δ ≠ 0) {Z Z1 : ℕ} (D j m2 b c q3 m3 d' : ℕ) (Y1 : T.Hom Z1 D) (Y2 : T.Hom Z Z1)
    (H : D + 2 + 2 * m2 = b + c + 2 * m3 + 2) (hb : b = j + 1 + m2) (hq3 : q3 + m3 = j + 2 * m2) (hm2 : 1 ≤ m2)
    (hjD : j ≤ D) (hd' : j + 2 + d' ≤ D + 2) (hΔ : ∀ k, k < D + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (D + 2 + 2 * m2) b m2) (T.comp (T.f (D + 2 + 2 * m2) b)
        (T.comp (T.cupsG (D + 2) (j + 1) m2) (T.comp (T.f (D + 2) (j + 1) * T.fsh (D + 2) (j + 2) d')
          (T.comp (T.comp (T.cup D j) Y1) Y2))))))) = 0 := by
  rw [T.comp_assoc (T.cup D j)]
  subst hb
  have hz := T.cap_PV_cup_n0 D (j + 1) m2 (by omega) hm2 (by omega) hδ hΔ
  rw [show j + 1 + 2 * m2 - 1 = j + 2 * m2 by omega, show j + 1 - 1 = j by omega] at hz
  simp only [PV, T.comp_assoc] at hz
  rw [← T.comp_assoc (T.fsh _ _ _) (T.f _ _), ← T.mul_def,
    ← T.f_comm_fsh (D + 2 + 2 * m2) (j + 1 + m2) (j + 1 + m2) m2 le_rfl (by omega), T.mul_def (T.f (D + 2) _),
    T.comp_assoc (T.f (D + 2) _), ← T.comp_assoc (T.fsh (D + 2) (j + 2) d'), T.fsh_cup D j j d' le_rfl (by omega),
    T.capsG_succ, T.comp_assoc (T.capsG _ _ _), ← T.comp_assoc (T.cap _ _) (T.eqH _),
    T.cap_eqH2 H (by omega : D + 2 + 2 * m2 = D + 2 * m2 + 2), hq3]
  simp only [T.comp_assoc]
  rw [T.comp6 (T.cap _ _)]
  erw [hz]
  simp only [T.zero_comp, T.comp_zero]

/-- `R_d`, the upper half of term 2: the cup (with the `d` box missing its first strand) rises past R into S,
where it is Lemma 2 form (6). -/
theorem Rd_up (hδ : T.δ ≠ 0) {Z : ℕ} (D j m2 b c p3 m3 n3 : ℕ) (V : T.Hom Z D)
    (H : D + 2 + 2 * m2 = b + c + 2 * m3 + 2) (H2 : D + 2 * m2 = b + (c + 2 * m3)) (hb : b = j + 1 + m2)
    (hf : m2 = p3 + m3 + 1) (hc : c = n3 + p3 + 1) (hjD : j + 2 + (n3 + m3 + 1) ≤ D + 2)
    (hΔ : ∀ k, k < D + 2 * m2 + 3 → Δ T.δ k ≠ 0) (hVa : T.comp (T.f D (j + 1)) V = V) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + p3) (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (D + 2 + 2 * m2) b m2) (T.comp (T.f (D + 2 + 2 * m2) b)
        (T.comp (T.cupsG (D + 2) (j + 1) m2) (T.comp (T.fsh (D + 2) (j + 2) (n3 + m3 + 1))
          (T.comp (T.cup D (j + 1)) V))))))) =
    lam T.δ n3 m3 • T.comp ((T.shiftL b hδ).PVs c (p3 + 1) m3 (p3 + 1 + m3) (n3 + m3) c)
      (T.comp (T.eqH H2) (T.comp (T.PV D (j + 1) m2 b m2 (j + 1)) V)) := by
  rw [← T.comp_assoc (T.cupsG _ _ _) (T.fsh _ _ _),
    ← T.fsh_cupsG (D + 2) (j + 1) m2 (j + 2) (n3 + m3 + 1) (by omega) (by omega), T.comp_assoc (T.fsh _ _ _),
    ← T.comp_assoc (T.cupsG _ _ _) (T.cup _ _), T.cupsG_cupR D (j + 1) m2 (j + 1) le_rfl (by omega)]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.fsh _ (j + 2 + 2 * m2) _) (T.eqH _), ← T.eqH_fsh, T.comp_assoc,
    ← T.comp_assoc (T.f _ b) (T.eqH _), ← T.eqH_f, T.comp_assoc, ← T.comp_assoc (T.fsh _ b m2) (T.eqH _),
    ← T.eqH_fsh, T.comp_assoc, ← T.comp_assoc (T.eqH H) (T.eqH _), T.eqH_comp_eqH]
  rw [← T.comp_assoc (T.f _ b) (T.fsh _ _ _), ← T.mul_def,
    T.f_comm_fsh (D + 2 * m2 + 2) b (j + 2 + 2 * m2) (n3 + m3 + 1) (by omega) (by omega), T.mul_def, T.comp_assoc,
    ← T.comp_assoc (T.f _ b) (T.cup _ _), T.f_cup (D + 2 * m2) (j + 1 + 2 * m2) b (by omega) (by omega),
    T.comp_assoc]
  have hΔM : ∀ k, k < D + 2 * m2 + 2 → Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  rw [← (T.fsh_mul_fsh (D + 2 * m2 + 2) b m2 b m2 le_rfl le_rfl (by omega) (fun k hk => hΔM k (by omega))).1,
    T.mul_def, T.comp_assoc, ← T.comp_assoc (T.fsh _ b m2) (T.fsh _ _ (n3 + m3 + 1)), ← T.mul_def,
    T.fsh_comm_fsh (D + 2 * m2 + 2) b m2 (j + 2 + 2 * m2) (n3 + m3 + 1) (by omega) (by omega), T.mul_def,
    T.comp_assoc, ← T.comp_assoc (T.fsh _ b m2) (T.cup _ _),
    T.L2_fsh_cup_R (D + 2 * m2) (j + 1 + 2 * m2) b m2 (by omega) (by omega), T.comp_assoc,
    ← T.comp_assoc (T.fsh _ b m2) (T.f _ b), ← T.mul_def,
    ← T.f_comm_fsh (D + 2 * m2) b b m2 le_rfl (by omega)]
  conv_lhs => rw [← hVa]
  rw [← T.comp_assoc (T.cupsG _ _ _), ← T.comp_assoc (T.f _ _ * T.fsh _ _ _),
    show T.fsh (D + 2 * m2 + 2) b m2 = T.fsh (D + 2 * m2 + 2) b (p3 + m3 + 1) by rw [← hf],
    show j + 2 + 2 * m2 = b + (p3 + m3 + 2) by omega, show j + 1 + 2 * m2 = b + (p3 + m3 + 1) by omega,
    T.PVs_cup_bFirst_T hδ b c p3 m3 n3 c (D + 2 * m2) _ H2 _ H2 (by omega) le_rfl (fun k hk => hΔ k (by omega))]
  rfl

/-- `R_d`, term 2: `e = cup ∘ cap`; the cap is Lemma 2 form (5) at X (the hypothesis `hW`), the cup is `Rd_up`. -/
theorem Rd_t2 (hδ : T.δ ≠ 0) {Z : ℕ} (D j m2 b c p3 m3 n3 d' F2 D2 : ℕ) (W : T.Hom Z (D + 2)) (V : T.Hom Z D)
    (lamX : K) (H : D + 2 + 2 * m2 = b + c + 2 * m3 + 2) (H2 : D + 2 * m2 = b + (c + 2 * m3))
    (hb : b = j + 1 + m2) (hf : m2 = p3 + m3 + 1) (hc : c = n3 + p3 + 1) (hd' : d' = n3 + m3 + 1)
    (hjD : j + 2 + d' ≤ D + 2) (hF2 : F2 = m2) (hD2 : D2 = n3 + m3)
    (hΔ : ∀ k, k < D + 2 * m2 + 3 → Δ T.δ k ≠ 0) (hVa : T.comp (T.f D (j + 1)) V = V)
    (hW : T.comp (T.cap D (j + 1)) (T.comp (T.fsh (D + 2) (j + 2) d' * T.f (D + 2) (j + 1)) W) = lamX • V) :
    -T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + p3) (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (D + 2 + 2 * m2) b m2) (T.comp (T.f (D + 2 + 2 * m2) b)
        (T.comp (T.cupsG (D + 2) (j + 1) m2) (T.comp (T.f (D + 2) (j + 1) * (rho T.δ d' •
          (T.fsh (D + 2) (j + 1 + 1) d' * T.e (D + 2) (j + 1 + 1) * T.fsh (D + 2) (j + 1 + 1) d'))) W)))))) =
    (-rho T.δ d' * lamX * lam T.δ n3 m3) •
      T.comp ((T.shiftL b hδ).PVs c (p3 + 1) m3 F2 D2 c) (T.comp (T.eqH H2) (T.comp (T.PV D (j + 1) m2 b F2 (j + 1)) V)) := by
  subst F2 D2 d'
  have h1 : T.f (D + 2) (j + 1) * T.fsh (D + 2) (j + 1 + 1) (n3 + m3 + 1) =
      T.fsh (D + 2) (j + 1 + 1) (n3 + m3 + 1) * T.f (D + 2) (j + 1) := T.f_comm_fsh _ _ _ _ (by omega) (by omega)
  have h2 : T.f (D + 2) (j + 1) * T.e (D + 2) (j + 1 + 1) = T.e (D + 2) (j + 1 + 1) * T.f (D + 2) (j + 1) :=
    JW.f_comm (T.tl (D + 2)) (j + 1) (j + 1 + 1) (by omega) (by show j + 1 + 1 < D + 2; omega)
  rw [mul_smul_comm, T.comp_smul_left]
  simp only [T.comp_smul_right]
  rw [show T.f (D + 2) (j + 1) * (T.fsh (D + 2) (j + 1 + 1) (n3 + m3 + 1) * T.e (D + 2) (j + 1 + 1) *
        T.fsh (D + 2) (j + 1 + 1) (n3 + m3 + 1)) =
      T.fsh (D + 2) (j + 1 + 1) (n3 + m3 + 1) * T.e (D + 2) (j + 1 + 1) *
        (T.fsh (D + 2) (j + 1 + 1) (n3 + m3 + 1) * T.f (D + 2) (j + 1)) by
      rw [← mul_assoc, ← mul_assoc, h1, mul_assoc _ (T.f _ _), h2, ← mul_assoc, mul_assoc _ (T.f _ _), h1],
    T.e_eq D (j + 1) (by omega), T.mul_def (T.fsh _ _ _ * T.comp _ _), T.mul_def (T.fsh _ _ _) (T.comp _ _)]
  simp only [T.comp_assoc]
  rw [hW]
  simp only [T.comp_smul_right]
  rw [show j + 1 + 1 = j + 2 from rfl, T.Rd_up hδ D j m2 b c p3 m3 n3 V H H2 hb hf hc hjD hΔ hVa,
    show p3 + 1 + m3 = m2 by omega, smul_smul,
    smul_smul, ← neg_smul]
  congr 1
  ring

/-- Lemma 2, zero variant of form (6), read in `T.shiftL k hδ` and written in `T`. -/
theorem PVs_cup_bFirst_n0_T (hδ : T.δ ≠ 0) {Z : ℕ} (k C p m M s : ℕ) (W : T.Hom Z M)
    (hM : M = k + (C + 2 * (m + 1))) (hs : s = m + 2) (H1 : M + 2 = k + C + 2 * s) (hC : p ≤ C)
    (hΔ : ∀ i, i < C + 2 * m + 4 → Δ T.δ i ≠ 0) :
    T.comp (T.fsh (k + C) k p) (T.comp (T.capsG (k + C) (k + p) s) (T.comp (T.eqH H1)
      (T.comp (T.fsh (M + 2) k (p + m + 2)) (T.comp (T.fsh (M + 2) (k + (p + m + 3)) (m + 1))
        (T.comp (T.cup M (k + (p + m + 2))) W))))) = 0 := by
  subst hM hs
  have key := (T.shiftL k hδ).PVs_cup_bFirst_n0 C p m hC hΔ
  rw [T.shiftL_f k hδ C p hC, T.shiftL_f k hδ (C + 2 * (m + 2)) (p + m + 2) (by omega),
    T.shiftL_fsh k hδ (C + 2 * (m + 2)) (p + m + 3) (m + 1) (by omega), T.shiftL_capsG] at key
  have := congrArg (fun x => T.comp x W) key
  simp only [shiftL_comp, T.comp_assoc] at this
  exact this.trans (T.zero_comp W)

/-- `R_d`, the upper half of term 2 vanishes when S's corner colour `n3` is `0`. -/
theorem Rd_up0 (hδ : T.δ ≠ 0) {Z : ℕ} (D j m2 b c m : ℕ) (V : T.Hom Z D)
    (H : D + 2 + 2 * m2 = b + c + 2 * (m + 1) + 2) (hb : b = j + 1 + m2) (hf : m2 = c + m + 2)
    (hjD : j + 2 + (m + 1) ≤ D + 2) (hΔ : ∀ k, k < D + 2 * m2 + 3 → Δ T.δ k ≠ 0) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + c) (m + 1 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (D + 2 + 2 * m2) b m2) (T.comp (T.f (D + 2 + 2 * m2) b)
        (T.comp (T.cupsG (D + 2) (j + 1) m2) (T.comp (T.fsh (D + 2) (j + 2) (m + 1))
          (T.comp (T.cup D (j + 1)) V))))))) = 0 := by
  rw [← T.comp_assoc (T.cupsG _ _ _) (T.fsh _ _ _),
    ← T.fsh_cupsG (D + 2) (j + 1) m2 (j + 2) (m + 1) (by omega) (by omega), T.comp_assoc (T.fsh _ _ _),
    ← T.comp_assoc (T.cupsG _ _ _) (T.cup _ _), T.cupsG_cupR D (j + 1) m2 (j + 1) le_rfl (by omega)]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.fsh _ (j + 2 + 2 * m2) _) (T.eqH _), ← T.eqH_fsh, T.comp_assoc,
    ← T.comp_assoc (T.f _ b) (T.eqH _), ← T.eqH_f, T.comp_assoc, ← T.comp_assoc (T.fsh _ b m2) (T.eqH _),
    ← T.eqH_fsh, T.comp_assoc, ← T.comp_assoc (T.eqH H) (T.eqH _), T.eqH_comp_eqH]
  rw [← T.comp_assoc (T.f _ b) (T.fsh _ _ _), ← T.mul_def,
    T.f_comm_fsh (D + 2 * m2 + 2) b (j + 2 + 2 * m2) (m + 1) (by omega) (by omega), T.mul_def, T.comp_assoc,
    ← T.comp_assoc (T.f _ b) (T.cup _ _), T.f_cup (D + 2 * m2) (j + 1 + 2 * m2) b (by omega) (by omega),
    T.comp_assoc (T.cup _ _),
    show T.fsh (D + 2 * m2 + 2) b m2 = T.fsh (D + 2 * m2 + 2) b (c + m + 2) by rw [← hf],
    show j + 2 + 2 * m2 = b + (c + m + 3) by omega, show j + 1 + 2 * m2 = b + (c + m + 2) by omega,
    T.PVs_cup_bFirst_n0_T hδ b c c m (D + 2 * m2) (m + 1 + 1) _ (by omega) rfl _ le_rfl
      (fun k hk => hΔ k (by omega))]

/-- `R_d`, term 2 vanishes when S's corner colour `n3` is `0`. -/
theorem Rd_t2_S0 (hδ : T.δ ≠ 0) {Z : ℕ} (D j m2 b c m3 : ℕ) (W : T.Hom Z (D + 2))
    (H : D + 2 + 2 * m2 = b + c + 2 * m3 + 2) (hb : b = j + 1 + m2) (hf : m2 = c + m3 + 1)
    (hjD : j + 2 + m3 ≤ D + 2) (hΔ : ∀ k, k < D + 2 * m2 + 3 → Δ T.δ k ≠ 0) :
    -T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) (b + c) (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (D + 2 + 2 * m2) b m2) (T.comp (T.f (D + 2 + 2 * m2) b)
        (T.comp (T.cupsG (D + 2) (j + 1) m2) (T.comp (T.f (D + 2) (j + 1) * (rho T.δ m3 •
          (T.fsh (D + 2) (j + 1 + 1) m3 * T.e (D + 2) (j + 1 + 1) * T.fsh (D + 2) (j + 1 + 1) m3))) W)))))) = 0 := by
  obtain _ | m := m3
  · simp only [rho_zero, zero_smul, mul_zero, T.zero_comp, T.comp_zero, neg_zero]
  have h1 : T.f (D + 2) (j + 1) * T.fsh (D + 2) (j + 1 + 1) (m + 1) =
      T.fsh (D + 2) (j + 1 + 1) (m + 1) * T.f (D + 2) (j + 1) := T.f_comm_fsh _ _ _ _ (by omega) (by omega)
  have h2 : T.f (D + 2) (j + 1) * T.e (D + 2) (j + 1 + 1) = T.e (D + 2) (j + 1 + 1) * T.f (D + 2) (j + 1) :=
    JW.f_comm (T.tl (D + 2)) (j + 1) (j + 1 + 1) (by omega) (by show j + 1 + 1 < D + 2; omega)
  rw [mul_smul_comm, T.comp_smul_left]
  simp only [T.comp_smul_right]
  rw [show T.f (D + 2) (j + 1) * (T.fsh (D + 2) (j + 1 + 1) (m + 1) * T.e (D + 2) (j + 1 + 1) *
        T.fsh (D + 2) (j + 1 + 1) (m + 1)) =
      T.fsh (D + 2) (j + 1 + 1) (m + 1) * T.e (D + 2) (j + 1 + 1) *
        (T.fsh (D + 2) (j + 1 + 1) (m + 1) * T.f (D + 2) (j + 1)) by
      rw [← mul_assoc, ← mul_assoc, h1, mul_assoc _ (T.f _ _), h2, ← mul_assoc, mul_assoc _ (T.f _ _), h1],
    T.e_eq D (j + 1) (by omega), T.mul_def (T.fsh _ _ _ * T.comp _ _), T.mul_def (T.fsh _ _ _) (T.comp _ _)]
  simp only [T.comp_assoc]
  rw [show j + 1 + 1 = j + 2 from rfl, T.Rd_up0 hδ D j m2 b c m _ H hb (by omega) (by omega) hΔ]
  simp only [smul_zero, neg_zero]

/-- `R_d`, the Wenzl split on X's `d` box (first strand), with both terms left as hypotheses. -/
theorem Rd_gen' {Z : ℕ} (D j m2 b c q3 m3 d' : ℕ) (W : T.Hom Z (D + 2)) (Y : T.Hom Z (b + c))
    (H : D + 2 + 2 * m2 = b + c + 2 * m3 + 2) (hN : j + 1 + (d' + 1) ≤ D + 2)
    (hΔ : ∀ k, k < d' + 1 → Δ T.δ k ≠ 0)
    (hT1 : T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (D + 2 + 2 * m2) b m2) (T.comp (T.f (D + 2 + 2 * m2) b)
        (T.comp (T.cupsG (D + 2) (j + 1) m2) (T.comp (T.f (D + 2) (j + 1) * T.fsh (D + 2) (j + 1 + 1) d') W)))))) = 0)
    (hT2 : -T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (D + 2 + 2 * m2) b m2) (T.comp (T.f (D + 2 + 2 * m2) b)
        (T.comp (T.cupsG (D + 2) (j + 1) m2) (T.comp (T.f (D + 2) (j + 1) * (rho T.δ d' •
          (T.fsh (D + 2) (j + 1 + 1) d' * T.e (D + 2) (j + 1 + 1) * T.fsh (D + 2) (j + 1 + 1) d'))) W)))))) = Y) :
    T.comp (T.fsh (b + c) b c) (T.comp (T.capsG (b + c) q3 (m3 + 1)) (T.comp (T.eqH H)
      (T.comp (T.fsh (D + 2 + 2 * m2) b m2) (T.comp (T.f (D + 2 + 2 * m2) b)
        (T.comp (T.cupsG (D + 2) (j + 1) m2) (T.comp (T.ff (D + 2) (j + 1) (d' + 1)) W)))))) = Y := by
  rw [ff, T.fsh_succ_rho (D + 2) (j + 1) d' hN (fun k hk => hΔ k hk), mul_sub]
  simp only [T.comp_sub_left, T.comp_sub_right]
  rw [hT1, zero_sub, hT2]

/-- **`R_d`** (`m1, m3 ≥ 1`, `n2 = 0`): Wenzl on the `d` box, first strand. -/
theorem HX_Rd (hδ : T.δ ≠ 0) (n1 p1 m1 p2 m2 n3 p3 m3 : ℕ)
    (ha : p1 + m1 + 1 = p2) (hd : n1 + m1 = n3 + m3) (hf : m2 = p3 + m3 + 1)
    (hΔ : ∀ k, k ≤ n1 + p1 + 2 * m1 + 2 * m2 + 3 → Δ T.δ k ≠ 0) :
    T.HX hδ (n1 + p1 + 1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 2) p2 m2 (p2 + m2) m2
        p3 (m3 + 1) (n3 + p3 + 1) (by omega) =
      (-rho T.δ (n1 + m1 + 1) * lam T.δ n1 m1 * lam T.δ n3 m3) •
        T.HX hδ (n1 + p1 + 1) (p1 + 1) m1 (p1 + m1 + 1) (n1 + m1) p2 m2 (p2 + m2) m2
          (p3 + 1) m3 (n3 + p3 + 1) (by omega) := by
  subst ha
  rw [T.HX_eq_nfT hδ (n1 + p1 + 1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 2) (p1 + m1 + 1) m2 (p1 + m1 + 1 + m2) m2
    p3 (m3 + 1) (n3 + p3 + 1) _ (by omega) (by omega) (by omega) le_rfl (fun k hk => hΔ k (by omega))]
  have hW := T.cap_PV_bFirst (n1 + p1 + 1) p1 m1 n1 (n1 + p1 + 1) (by omega) le_rfl (fun k hk => hΔ k (by omega))
  rw [show p1 + 1 + m1 = p1 + m1 + 1 by omega] at hW
  exact T.Rd_gen' (n1 + p1 + 1 + 2 * m1) (p1 + m1) m2 (p1 + m1 + 1 + m2) (n3 + p3 + 1) (p1 + m1 + 1 + m2 + p3) m3
    (n1 + m1 + 1) _ _ (by omega) (by omega) (fun k hk => hΔ k (by omega))
    (T.Rd_t1 hδ (n1 + p1 + 1 + 2 * m1) (p1 + m1) m2 (p1 + m1 + 1 + m2) (n3 + p3 + 1) (p1 + m1 + 1 + m2 + p3) m3
      (n1 + m1 + 1) (T.cupsG (n1 + p1 + 1) p1 m1) (T.f (n1 + p1 + 1) (n1 + p1 + 1)) _ rfl (by omega) (by omega)
      (by omega) (by omega) (fun k hk => hΔ k (by omega)))
    (T.Rd_t2 hδ (n1 + p1 + 1 + 2 * m1) (p1 + m1) m2 (p1 + m1 + 1 + m2) (n3 + p3 + 1) p3 m3 n3 (n1 + m1 + 1) m2
      (n1 + m1) _ (T.PV (n1 + p1 + 1) (p1 + 1) m1 (p1 + m1 + 1) (n1 + m1) (n1 + p1 + 1)) (lam T.δ n1 m1) _ _ rfl hf
      rfl (by omega) (by omega) rfl (by omega) (fun k hk => hΔ k (by omega))
      (T.fA_PV (n1 + p1 + 1) (p1 + 1) m1 (p1 + m1 + 1) (n1 + m1) (n1 + p1 + 1) (p1 + m1 + 1) le_rfl (by omega)
        (fun k hk => hΔ k (by omega))) hW)

/-- `R_d`, zero variant: X's corner colour `n1` is `0` (then `HX = 0`). -/
theorem HX_Rd_X0 (hδ : T.δ ≠ 0) (p1 m1 p2 m2 n3 p3 m3 : ℕ)
    (ha : p1 + m1 + 1 = p2) (hd : m1 = n3 + m3 + 1) (hf : m2 = p3 + m3 + 1)
    (hΔ : ∀ k, k ≤ p1 + 2 * m1 + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.HX hδ p1 p1 (m1 + 1) (p1 + m1 + 1) (m1 + 1) p2 m2 (p2 + m2) m2 p3 (m3 + 1) (n3 + p3 + 1) (by omega) = 0 := by
  subst ha
  obtain ⟨m, rfl⟩ : ∃ m, m1 = m + 1 := ⟨m1 - 1, by omega⟩
  rw [T.HX_eq_nfT hδ p1 p1 (m + 1 + 1) (p1 + (m + 1) + 1) (m + 1 + 1) (p1 + (m + 1) + 1) m2 (p1 + (m + 1) + 1 + m2) m2
    p3 (m3 + 1) (n3 + p3 + 1) _ (by omega) (by omega) (by omega) le_rfl (fun k hk => hΔ k (by omega))]
  have hz := T.cap_PV_bFirst_n0 p1 p1 m le_rfl (fun k hk => hΔ k (by omega))
  exact T.Rd_gen' (p1 + 2 * (m + 1)) (p1 + (m + 1)) m2 (p1 + (m + 1) + 1 + m2) (n3 + p3 + 1)
    (p1 + (m + 1) + 1 + m2 + p3) m3 (m + 1) _ _ (by omega) (by omega) (fun k hk => hΔ k (by omega))
    (T.Rd_t1 hδ (p1 + 2 * (m + 1)) (p1 + (m + 1)) m2 (p1 + (m + 1) + 1 + m2) (n3 + p3 + 1)
      (p1 + (m + 1) + 1 + m2 + p3) m3 (m + 1) (T.cupsG p1 p1 (m + 1)) (T.f p1 p1) _ rfl (by omega) (by omega)
      (by omega) (by omega) (fun k hk => hΔ k (by omega)))
    ((T.Rd_t2 hδ (p1 + 2 * (m + 1)) (p1 + (m + 1)) m2 (p1 + (m + 1) + 1 + m2) (n3 + p3 + 1) p3 m3 n3 (m + 1) m2
      (n3 + m3) _ (0 : T.Hom p1 (p1 + 2 * (m + 1))) 0 _ (by omega) rfl hf rfl (by omega) (by omega) rfl rfl
      (fun k hk => hΔ k (by omega)) (T.comp_zero _) (by rw [zero_smul]; exact hz)).trans
      (by simp only [T.comp_zero, smul_zero]))

/-- `R_d`, zero variant: S's corner colour `n3` is `0` (then `HX = 0`). -/
theorem HX_Rd_S0 (hδ : T.δ ≠ 0) (n1 p1 m1 p2 m2 p3 m3 : ℕ)
    (ha : p1 + m1 + 1 = p2) (hd : n1 + m1 = m3) (hf : m2 = p3 + m3 + 1)
    (hΔ : ∀ k, k ≤ n1 + p1 + 2 * m1 + 2 * m2 + 2 → Δ T.δ k ≠ 0) :
    T.HX hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) p2 m2 (p2 + m2) m2 p3 (m3 + 1) p3 (by omega) = 0 := by
  subst ha hd
  rw [T.HX_eq_nfT hδ (n1 + p1) p1 (m1 + 1) (p1 + m1 + 1) (n1 + m1 + 1) (p1 + m1 + 1) m2 (p1 + m1 + 1 + m2) m2
    p3 (n1 + m1 + 1) p3 _ (by omega) (by omega) (by omega) le_rfl (fun k hk => hΔ k (by omega))]
  exact T.Rd_gen' (n1 + p1 + 2 * m1) (p1 + m1) m2 (p1 + m1 + 1 + m2) p3 (p1 + m1 + 1 + m2 + p3) (n1 + m1)
    (n1 + m1) _ _ (by omega) (by omega) (fun k hk => hΔ k (by omega))
    (T.Rd_t1 hδ (n1 + p1 + 2 * m1) (p1 + m1) m2 (p1 + m1 + 1 + m2) p3 (p1 + m1 + 1 + m2 + p3) (n1 + m1)
      (n1 + m1) (T.cupsG (n1 + p1) p1 m1) (T.f (n1 + p1) (n1 + p1)) _ rfl (by omega) (by omega)
      (by omega) (by omega) (fun k hk => hΔ k (by omega)))
    (T.Rd_t2_S0 hδ (n1 + p1 + 2 * m1) (p1 + m1) m2 (p1 + m1 + 1 + m2) p3 (n1 + m1) _ _ rfl hf (by omega)
      (fun k hk => hΔ k (by omega)))

/-! ### The base: two of the face colours `m1, n2, m3` vanish -/

/-- Base case `m1 = m3 = 0`: absorption only. -/
theorem HX_base_13 (hδ : T.δ ≠ 0) (e p1 a d p2 m2 b f p3 c p4 m4 : ℕ)
    (h : e + 2 * 0 + 2 * m2 = b + (c + 2 * 0)) (hbc : e + 2 * m4 = b + c)
    (hX : a = p1 ∧ a + d = e) (hR : b = p2 + m2 ∧ b + f = a + 2 * m2)
    (hS : f = p3 ∧ f + d = c) (hQ : b = p4 + m4 ∧ p4 + c = e + m4)
    (hΔ : ∀ k, k ≤ e + 2 * m2 → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 0 a d p2 m2 b f p3 0 c h = T.comp (T.eqH hbc) (T.PV e p4 m4 b c e) := by
  obtain rfl : m4 = m2 := by omega
  obtain rfl : p4 = p2 := by omega
  unfold HX
  rw [T.shiftL_PVs_zero hδ b c p3 f d hS.2 (fun k hk => hΔ k (by omega))]
  show T.comp (T.fsh (b + c) b c) (T.comp (T.eqH hbc) (T.comp (T.PV e p4 m4 b f a) (T.PV e p1 0 a d e))) = _
  rw [T.PV_zero e p1 a d e hX.2 le_rfl (fun k hk => hΔ k (by omega)),
    T.L2_PV_fbig e p4 m4 b f a e (by omega) le_rfl (fun k hk => hΔ k (by omega))]
  unfold PV
  rw [T.top_ff (e + 2 * m4) b c f hbc (by omega) (fun k hk => hΔ k (by omega)), ← T.comp_assoc (T.fsh _ _ _),
    ← T.eqH_fsh, T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _), ← T.mul_def,
    ← T.f_comm_fsh (e + 2 * m4) b b c le_rfl (by omega)]

/-- `capsG` lets a box on its left pass. -/
theorem capsG_f (C q m a : ℕ) (ha : a ≤ q) (hq : q ≤ C) :
    T.comp (T.capsG C q m) (T.f (C + 2 * m) a) = T.comp (T.f C a) (T.capsG C q m) := by
  induction m with
  | zero => show T.comp (T.id C) (T.f C a) = T.comp (T.f C a) (T.id C); rw [T.id_comp, T.comp_id]
  | succ m ih =>
    show T.comp (T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m))) (T.f (C + 2 * m + 2) a) =
      T.comp (T.f C a) (T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m)))
    rw [T.comp_assoc, T.cap_f (C + 2 * m) (q + m) a (by omega) (by omega), ← T.comp_assoc, ih, T.comp_assoc]

/-- Base case `n2 = m3 = 0`: R's arcs continue X's (`cupsG_add`); X's boxes rise into `f b` and S's box. -/
theorem HX_base_23 (hδ : T.δ ≠ 0) (e p1 m1 a d m2 b f p3 c p4 m4 : ℕ)
    (h : e + 2 * m1 + 2 * m2 = b + (c + 2 * 0)) (hbc : e + 2 * m4 = b + c)
    (hX : a = p1 + m1 ∧ a + d = e + 2 * m1) (hR : b = a + m2 ∧ b + f = a + 2 * m2)
    (hS : f = p3 ∧ f + d = c) (hQ : b = p4 + m4 ∧ p4 + c = e + m4)
    (hΔ : ∀ k, k ≤ e + 2 * m1 + 2 * m2 → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 m1 a d a m2 b f p3 0 c h = T.comp (T.eqH hbc) (T.PV e p4 m4 b c e) := by
  obtain rfl : m4 = m1 + m2 := by omega
  obtain rfl : p4 = p1 := by omega
  obtain rfl : a = p4 + m1 := hX.1
  have hΔc : ∀ k, k < c → Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  unfold HX
  rw [T.shiftL_PVs_zero hδ b c p3 f d hS.2 hΔc,
    T.PV_comp_PV e p4 m1 (p4 + m1) d e (p4 + m1) m2 b f (by omega) (fun k hk => hΔ k (by omega)),
    T.top_ff (e + 2 * m1 + 2 * m2) b c f h (by omega) hΔc]
  unfold PV
  rw [ff, T.mul_def (T.f _ _), T.comp_assoc (T.f _ _), ← T.comp_assoc (T.cupsG _ _ _) (T.f _ _),
    ← T.f_cupsG (e + 2 * m1) (p4 + m1) m2 (p4 + m1) le_rfl (by omega), T.comp_assoc,
    ← T.comp_assoc (T.f _ b) (T.f _ _), ← T.mul_def,
    (JW.absorb (T.tl (e + 2 * m1 + 2 * m2)) (m := p4 + m1) (n := b) (by omega) (by show b ≤ e + 2 * m1 + 2 * m2; omega)
      (fun k hk => hΔ k (by omega))).1,
    T.top_cupsG_fsh (e + 2 * m1) b c (p4 + m1) m2 (p4 + m1) d h le_rfl (by omega) (by omega) hΔc,
    ← T.comp_assoc (T.cupsG _ _ _) (T.cupsG _ _ _), T.cupsG_add, T.comp_assoc (T.eqH _),
    ← T.comp_assoc (T.f _ b) (T.eqH _), ← T.eqH_f, T.comp_assoc, ← T.comp_assoc (T.eqH h),
    T.eqH_comp_eqH, ← T.comp_assoc (T.fsh _ _ _), ← T.eqH_fsh, T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _),
    ← T.mul_def, ← T.f_comm_fsh (e + 2 * (m1 + m2)) b b c le_rfl (by omega)]

/-- Nested caps on an object equal to another. -/
theorem capsG_eqH {N N' : ℕ} (hN : N = N') (q m : ℕ) :
    T.capsG N' q m = T.comp (T.eqH hN) (T.comp (T.capsG N q m) (T.eqH (by omega : N' + 2 * m = N + 2 * m))) := by
  subst hN
  rw [T.eqH_self, T.eqH_self, T.id_comp, T.comp_id]

/-- Base case `m1 = n2 = 0`: `PV_n0` for R, Z1 removes S's `f` box, Z2 straightens S's caps against R's arcs. -/
theorem HX_base_12 (hδ : T.δ ≠ 0) (e p1 a d m2 b f p3 m3 c p4 m4 : ℕ)
    (h : e + 2 * 0 + 2 * m2 = b + (c + 2 * m3)) (hbc : e + 2 * m4 = b + c)
    (hX : a = p1 ∧ a + d = e) (hR : b = a + m2 ∧ b + f = a + 2 * m2)
    (hS : f = p3 + m3 ∧ f + d = c + 2 * m3) (hQ : b = p4 + m4 ∧ p4 + c = e + m4) (hd3 : m3 ≤ d)
    (hΔ : ∀ k, k ≤ e + 2 * m2 → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 0 a d a m2 b f p3 m3 c h = T.comp (T.eqH hbc) (T.PV e p4 m4 b c e) := by
  obtain hf : f = m2 := by omega
  subst f
  obtain hm2 : m2 = p3 + m3 := by omega
  subst m2
  obtain hm4 : m4 = p3 := by omega
  subst m4
  obtain hp4 : p4 = a + m3 := by omega
  subst p4
  obtain ha : a = p1 := hX.1
  subst a
  obtain hb : b = p1 + (p3 + m3) := hR.1
  subst b
  have hΔ' : ∀ k, k < e + 2 * (p3 + m3) → Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  unfold HX
  dsimp only [Nat.mul_zero, Nat.add_zero]
  rw [T.PV_zero e p1 p1 d e hX.2 le_rfl (fun k hk => hΔ k (by omega)), T.PV_n0 e p1 (p3 + m3) (by omega) hΔ',
    T.shiftL_PVs hδ (p1 + (p3 + m3)) c p3 m3 (p3 + m3) d c le_rfl (by omega)]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH _), T.eqH_comp_eqH, ← T.comp_assoc (T.fsh _ _ d), ← T.eqH_fsh,
    T.comp_assoc (T.eqH _), ← T.comp_assoc (T.fsh _ _ (p3 + m3)) (T.eqH _), ← T.eqH_fsh, T.comp_assoc (T.eqH _)]
  rw [← T.comp_assoc (T.fsh _ _ d) (T.f _ _), ← T.mul_def,
    ← T.f_comm_fsh (e + 2 * (p3 + m3)) (p1 + (p3 + m3)) (p1 + (p3 + m3) + (p3 + m3)) d (by omega) (by omega),
    T.mul_def, T.comp_assoc, show p1 + (p3 + m3) + (p3 + m3) = p1 + 2 * (p3 + m3) by omega,
    ← T.comp_assoc (T.fsh _ _ d), T.fsh_cupsG e p1 (p3 + m3) p1 d le_rfl (by omega), T.comp_assoc,
    ← T.mul_def (T.fsh _ _ d),
    (T.f_mul_fsh e p1 d e (by omega) le_rfl (fun k hk => hΔ k (by omega))).2]
  rw [← T.comp_assoc (T.fsh _ _ (p3 + m3)) (T.f _ _), ← T.mul_def,
    ← T.f_comm_fsh (e + 2 * (p3 + m3)) (p1 + (p3 + m3)) (p1 + (p3 + m3)) (p3 + m3) le_rfl (by omega), T.mul_def,
    T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _) (T.cupsG _ _ _),
    T.fsh_cupsG_slide e p1 (p3 + m3) (p3 + m3) le_rfl (by omega) hΔ', Nat.add_sub_cancel, T.comp_assoc,
    ← T.comp_assoc (T.f _ _) (T.fsh _ _ _), ← T.mul_def,
    (T.f_mul_fsh (e + 2 * (p3 + m3)) p1 (p3 + m3) (p1 + (p3 + m3)) le_rfl (by omega)
      (fun k hk => hΔ k (by omega))).1]
  rw [← T.comp_assoc (T.eqH _) (T.f _ _), T.eqH_f, T.comp_assoc, ← T.comp_assoc (T.capsG _ _ _) (T.f _ _),
    T.capsG_f _ _ _ _ (by omega) (by omega), T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _) (T.f _ _), ← T.mul_def,
    ← T.f_comm_fsh (p1 + (p3 + m3) + c) (p1 + (p3 + m3)) (p1 + (p3 + m3)) c le_rfl le_rfl,
    T.capsG_eqH (by omega : e + 2 * p3 = p1 + (p3 + m3) + c), T.comp_assoc (T.eqH _), T.comp_assoc (T.capsG _ _ _),
    ← T.comp_assoc (T.eqH _) (T.eqH _), T.eqH_comp_eqH, show p1 + (p3 + m3) + p3 = p1 + 2 * p3 + m3 by omega,
    ← T.comp_assoc (T.eqH _) (T.cupsG _ _ _), ← T.comp_assoc (T.capsG _ _ _), T.capsG_cupsG e p1 p3 m3 (by omega)]
  unfold PV
  rw [← T.comp_assoc (T.eqH _) (T.ff _ _ _), T.eqH_ff, T.comp_assoc]

/-- **The base** (two of `m1, n2 = a - p2, m3` vanish): `HX` is the vertex `V(b, c; e)`.

Compared with plan §4.3 this has the extra hypothesis `hd3 : m3 ≤ d` (S's colour `n3 = d - m3` is not negative).
Without it the statement is not provable: at `e = a = d = c = p1 = p2 = m1 = 0`, `b = f = m2 = 2`, `p3 = m3 = 1`,
`p4 = m4 = 1` every other hypothesis holds, and S's cap is `cap 2 3`, an index outside the range `i ≤ n` on which
the `TLCat` axioms say anything. -/
theorem HX_base (hδ : T.δ ≠ 0) (e p1 m1 a d p2 m2 b f p3 m3 c p4 m4 : ℕ)
    (h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)) (hbc : e + 2 * m4 = b + c)
    (hX : a = p1 + m1 ∧ a + d = e + 2 * m1) (hR : b = p2 + m2 ∧ b + f = a + 2 * m2)
    (hS : f = p3 + m3 ∧ f + d = c + 2 * m3) (hQ : b = p4 + m4 ∧ p4 + c = e + m4)
    (hz : m1 = 0 ∧ m3 = 0 ∨ a = p2 ∧ m3 = 0 ∨ m1 = 0 ∧ a = p2) (hd3 : m3 ≤ d)
    (hΔ : ∀ k, k ≤ e + 2 * m1 + 2 * m2 → Δ T.δ k ≠ 0) :
    T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h = T.comp (T.eqH hbc) (T.PV e p4 m4 b c e) := by
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact T.HX_base_13 hδ e p1 a d p2 m2 b f p3 c p4 m4 h hbc ⟨by omega, by omega⟩ hR ⟨by omega, by omega⟩ hQ
      (fun k hk => hΔ k (by omega))
  · exact T.HX_base_23 hδ e p1 m1 a d m2 b f p3 c p4 m4 h hbc hX ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hQ hΔ
  · exact T.HX_base_12 hδ e p1 a d m2 b f p3 m3 c p4 m4 h hbc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hS hQ hd3
      (fun k hk => hΔ k (by omega))

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's standard axioms (or a subset).
#print axioms JonesRec.TLC.TLCat.HX_eq_nf
#print axioms JonesRec.TLC.TLCat.HX_Rf
#print axioms JonesRec.TLC.TLCat.HX_Rf_X0
#print axioms JonesRec.TLC.TLCat.HX_Rf_R0
#print axioms JonesRec.TLC.TLCat.HX_Rf_S0
#print axioms JonesRec.TLC.TLCat.HX_Rf_X0R0
#print axioms JonesRec.TLC.TLCat.HX_Rf_X0S0
#print axioms JonesRec.TLC.TLCat.HX_Ra
#print axioms JonesRec.TLC.TLCat.HX_Ra_pX0
#print axioms JonesRec.TLC.TLCat.HX_Ra_pR0
#print axioms JonesRec.TLC.TLCat.HX_Rd
#print axioms JonesRec.TLC.TLCat.HX_Rd_X0
#print axioms JonesRec.TLC.TLCat.HX_Rd_S0
#print axioms JonesRec.TLC.TLCat.HX_base
