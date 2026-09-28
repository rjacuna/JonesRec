import JonesRec.TL.TetPlanar

/-!
# MV Lemma 2, the four `PV` forms (plan §4.2 forms (1), (3), (4), (5) and their zero variants)

A strand of a leg of the padded vertex is turned back against its neighbour; the result is a scalar
`lam i j = [i+1]/[i+j+1]` times a smaller vertex:

* (1) `cap_PV_bLast`: the last strand of the `b`-leg of `V(m+1, n+1, p)`;
* (3) `cap_PV_aLast`: the last strand of the `a`-leg of `V(m+1, n, p+1)`;
* (4) `PV_cup_cLast`: the last input strand of `V(m, n+1, p+1)`, turned back by a cup below the vertex;
* (5) `cap_PV_bFirst`: the first strand of the `b`-leg of `V(m+1, n+1, p)`;

and the zero variants (corner colour `0`: the left side vanishes). Every proof is MV's induction on the colour `j`
of the turned strand's corner: Wenzl's recursion on the box that misses the turned strand; the `f ⊗ 1` term dies
(a turnback into a box), the `f e f` term is split as `cup ∘ cap`, one half straightens by a zig/zag and the other
half is the induction hypothesis; `-rho (i + j + 1) * lam i j = lam i (j + 1)` (`lam_succ`).
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

open JW

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### Small helpers -/

/-- The Wenzl coefficient times `lam` is the next `lam`. -/
theorem lam_succ (δ : K) (i j : ℕ) (h : Δ δ (i + j) ≠ 0) :
    -rho δ (i + j + 1) * lam δ i j = lam δ i (j + 1) := by
  unfold lam
  rw [rho_succ, show i + (j + 1) = i + j + 1 by omega, pow_succ]
  field_simp

theorem lam_zero_right (δ : K) (i : ℕ) (h : Δ δ i ≠ 0) : lam δ i 0 = 1 := by
  unfold lam; simp [h]

/-- `δ ≠ 0` from the genericity hypothesis. -/
theorem L2_hδ {N : ℕ} (hN : 2 ≤ N) (hΔ : ∀ k, k < N → Δ T.δ k ≠ 0) : T.δ ≠ 0 := by
  have := hΔ 1 (by omega); simpa using this

/-- A cap to the RIGHT of a block passes it. -/
theorem L2_cap_fsh_R (N i k b : ℕ) (h : k + b ≤ i) (hi : i ≤ N) :
    T.comp (T.cap N i) (T.fsh (N + 2) k b) = T.comp (T.fsh N k b) (T.cap N i) := by
  refine T.cap_rel_f N i (T.tlShift (N + 2) k) (T.tlShift N k) rfl b fun j hj1 hj2 => ?_
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  have h' := T.cap_e_far_left N' (k + j') (i - (k + j') - 2) (by omega)
  rw [show k + j' + 2 + (i - (k + j') - 2) = i by omega] at h'
  exact h'

/-- A cup to the RIGHT of a block passes it. -/
theorem L2_fsh_cup_R (N i k b : ℕ) (h : k + b ≤ i) (hi : i ≤ N) :
    T.comp (T.fsh (N + 2) k b) (T.cup N i) = T.comp (T.cup N i) (T.fsh N k b) := by
  refine T.cup_rel_f N i (T.tlShift (N + 2) k) (T.tlShift N k) rfl b fun j hj1 hj2 => ?_
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  have h' := T.cup_e_far_left N' (k + j') (i - (k + j') - 2) (by omega)
  rw [show k + j' + 2 + (i - (k + j') - 2) = i by omega] at h'
  exact h'

/-- `x ∘ y ∘ x ∘ W = x ∘ y ∘ W` for commuting `x, y` with `x` idempotent. -/
theorem L2_absorb3 {n k : ℕ} (x y : T.End n) (hxy : y * x = x * y) (hxx : x * x = x) (W : T.Hom k n) :
    T.comp x (T.comp y (T.comp x W)) = T.comp x (T.comp y W) := by
  rw [← T.comp_assoc y, ← T.comp_assoc x, ← T.mul_def, ← T.mul_def, hxy, ← mul_assoc, hxx, T.mul_def,
    T.comp_assoc]

/-- A bigger input box after the vertex replaces its own. -/
theorem L2_PV_fbig (C q m a b c c' : ℕ) (hc : c ≤ c') (hc' : c' ≤ C) (hΔ : ∀ k, k < c' → Δ T.δ k ≠ 0) :
    T.comp (T.PV C q m a b c) (T.f C c') = T.PV C q m a b c' := by
  unfold PV
  rw [T.comp_assoc, T.comp_assoc, ← T.mul_def (T.f C c),
    (JW.absorb (T.tl C) (m := c) (n := c') hc (by show c' ≤ C; omega) hΔ).2]

/-- A bigger `b` box on top of the vertex replaces its own. -/
theorem L2_ffB_PV (C q m a b b' c : ℕ) (hb : b ≤ b') (hab : a + b' ≤ C + 2 * m)
    (hΔ : ∀ k, k < C + 2 * m → Δ T.δ k ≠ 0) :
    T.comp (T.f (C + 2 * m) a) (T.comp (T.fsh (C + 2 * m) a b') (T.PV C q m a b c)) = T.PV C q m a b' c := by
  unfold PV
  show T.comp (T.f _ a) (T.comp (T.fsh _ a b') (T.comp (T.f _ a * T.fsh _ a b) _)) =
    T.comp (T.f _ a * T.fsh _ a b') _
  rw [← T.comp_assoc (T.fsh _ _ _), ← T.comp_assoc (T.f _ _), ← T.mul_def, ← T.mul_def,
    show T.f (C + 2 * m) a * (T.fsh (C + 2 * m) a b' * (T.f (C + 2 * m) a * T.fsh (C + 2 * m) a b)) =
      (T.f (C + 2 * m) a * T.f (C + 2 * m) a) * (T.fsh (C + 2 * m) a b' * T.fsh (C + 2 * m) a b) by
      rw [← mul_assoc (T.fsh _ _ _), ← T.f_comm_fsh (C + 2 * m) a a b' le_rfl hab]; simp only [mul_assoc],
    JW.idem (T.tl (C + 2 * m)) a (by show a ≤ C + 2 * m; omega) (fun k hk => hΔ k (by omega)),
    (T.fsh_mul_fsh (C + 2 * m) a b' a b le_rfl (by omega) hab (fun k hk => hΔ k (by omega))).1]

/-- A cap on two input strands to the right of nested cups kills the input box. -/
theorem L2_cap_cupsG_f_zero (C q m i c : ℕ) (hδ : T.δ ≠ 0) (hq : q ≤ i) (hic : i + 2 ≤ c) (hc : c ≤ C)
    (hΔ : ∀ k, k < c → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (i + 2 * m + 2)) (T.comp (T.cupsG C q (m + 1)) (T.f C c)) = 0 := by
  induction m with
  | zero =>
    obtain ⟨C, rfl⟩ : ∃ C', C = C' + 2 := ⟨C - 2, by omega⟩
    show T.comp (T.cap (C + 2) (i + 2)) (T.comp (T.comp (T.cup (C + 2) q) (T.id (C + 2))) (T.f (C + 2) c)) = 0
    have hcc := T.cap_cup C q (i - q) (by omega)
    rw [show q + 2 + (i - q) = i + 2 by omega, show q + (i - q) = i by omega] at hcc
    rw [T.comp_id, ← T.comp_assoc, hcc, T.comp_assoc,
      T.cap_f_eq_zero C i c hδ hic hc (by omega) hΔ, T.comp_zero]
  | succ m ih =>
    show T.comp (T.cap (C + 2 * m + 2) (i + 2 * m + 4))
      (T.comp (T.comp (T.cup (C + 2 * m + 2) (q + m + 1)) (T.cupsG C q (m + 1))) (T.f C c)) = 0
    have hcc := T.cap_cup (C + 2 * m) (q + m + 1) (i + m + 1 - q) (by omega)
    rw [show q + m + 1 + 2 + (i + m + 1 - q) = i + 2 * m + 4 by omega,
      show q + m + 1 + (i + m + 1 - q) = i + 2 * m + 2 by omega] at hcc
    rw [T.comp_assoc, ← T.comp_assoc (T.cap _ _), hcc, T.comp_assoc, ih, T.comp_zero]


/-! ### Form (1): the last strand of the `b`-leg -/

/-- Form (1) with the sums in the order that makes `n = 0` and `n + 1` definitional. -/
theorem L2_bLast_aux (C p m n : ℕ) (hC : p + n + 1 ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + 2 * m + n + 1))
      (T.comp (T.f (C + 2 * m + 2) (p + m + 1) * T.fsh (C + 2 * m + 2) (p + m + 1) (m + n + 1))
        (T.comp (T.cupsG C p (m + 1)) (T.f C (p + n + 1)))) =
      lam T.δ m n • T.PV C (p + 1) m (p + m + 1) (m + n) (p + n + 1) := by
  have hδ : T.δ ≠ 0 := T.L2_hδ (N := C + 2 * m + 4) (by omega) hΔ
  induction n with
  | zero =>
    show T.comp (T.cap (C + 2 * m) (p + 2 * m + 1))
      (T.comp (T.f (C + 2 * m + 2) (p + m + 1) * T.fsh (C + 2 * m + 2) (p + m + 1) (m + 1))
        (T.comp (T.cupsG C p (m + 1)) (T.f C (p + 1)))) =
      lam T.δ m 0 • T.PV C (p + 1) m (p + m + 1) m (p + 1)
    have hz : T.comp (T.fsh (C + 2 * m + 2) (p + m + 1) (m + 1)) (T.cupsG C p (m + 1)) =
        T.comp (T.fsh (C + 2 * m + 2) p (m + 1)) (T.cupsG C p (m + 1)) := by
      have := T.fsh_cupsG_slide C p (m + 1) (m + 1) le_rfl (by omega) (fun i hi => hΔ i (by omega))
      rwa [show p + (m + 1) - (m + 1) = p by omega] at this
    rw [T.mul_def, T.comp_assoc, ← T.comp_assoc (T.fsh (C + 2 * m + 2) (p + m + 1) (m + 1)), hz, T.comp_assoc,
      ← T.comp_assoc (T.f _ _) (T.fsh _ _ _), ← T.mul_def,
      (T.f_mul_fsh (C + 2 * m + 2) p (m + 1) (p + m + 1) (by omega) (by omega)
        (fun i hi => hΔ i (by omega))).1,
      ← T.comp_assoc (T.cap _ _), T.cap_f (C + 2 * m) (p + 2 * m + 1) (p + m + 1) (by omega) (by omega),
      T.comp_assoc, ← T.comp_assoc (T.cap _ _), T.cap_cupsG_outer C p m (by omega),
      lam_zero_right _ _ (hΔ m (by omega)), one_smul, show p + m + 1 = p + 1 + m by omega,
      T.PV_n0 C (p + 1) m (by omega) (fun i hi => hΔ i (by omega)),
      ← T.f_cupsG C (p + 1) m (p + 1) le_rfl (by omega), ← T.comp_assoc, ← T.mul_def,
      (JW.absorb (T.tl (C + 2 * m)) (m := p + 1) (n := p + 1 + m) (by omega)
        (by show p + 1 + m ≤ C + 2 * m; omega) (fun i hi => hΔ i (by omega))).1]
  | succ n ih =>
    have ih' := congrArg (fun x => T.comp x (T.f C (p + n + 2))) (ih (by omega))
    simp only [T.mul_def, T.comp_assoc, T.comp_smul_left] at ih'
    show T.comp (T.cap (C + 2 * m) (p + 2 * m + n + 1 + 1))
      (T.comp (T.f (C + 2 * m + 2) (p + m + 1) * T.fsh (C + 2 * m + 2) (p + m + 1) (m + n + 1 + 1))
        (T.comp (T.cupsG C p (m + 1)) (T.f C (p + n + 2)))) =
      lam T.δ m (n + 1) • T.PV C (p + 1) m (p + m + 1) (m + n + 1) (p + n + 2)
    rw [T.fsh_succ_rho_last (C + 2 * m + 2) (p + m + 1) (m + n + 1), mul_sub, mul_smul_comm, T.comp_sub_left,
      T.comp_smul_left, T.comp_sub_right, T.comp_smul_right]
    have ht1 : T.comp (T.cap (C + 2 * m) (p + 2 * m + n + 1 + 1))
        (T.comp (T.f (C + 2 * m + 2) (p + m + 1) * T.fsh (C + 2 * m + 2) (p + m + 1) (m + n + 1))
          (T.comp (T.cupsG C p (m + 1)) (T.f C (p + n + 2)))) = 0 := by
      rw [T.mul_def, T.comp_assoc, ← T.comp_assoc (T.cap _ _),
        T.cap_f (C + 2 * m) _ (p + m + 1) (by omega) (by omega), T.comp_assoc,
        ← T.comp_assoc (T.cap _ _) (T.fsh _ _ _),
        T.L2_cap_fsh_R (C + 2 * m) _ (p + m + 1) (m + n + 1) (by omega) (by omega), T.comp_assoc,
        show p + 2 * m + n + 1 + 1 = (p + n) + 2 * m + 2 by omega,
        T.L2_cap_cupsG_f_zero C p m (p + n) (p + n + 2) hδ (by omega) (by omega) (by omega)
          (fun k hk => hΔ k (by omega)), T.comp_zero, T.comp_zero]
    have ht2 : T.comp (T.cap (C + 2 * m) (p + 2 * m + n + 1 + 1))
        (T.comp (T.f (C + 2 * m + 2) (p + m + 1) * (T.fsh (C + 2 * m + 2) (p + m + 1) (m + n + 1) *
          T.e (C + 2 * m + 2) (p + m + 1 + (m + n + 1)) * T.fsh (C + 2 * m + 2) (p + m + 1) (m + n + 1)))
          (T.comp (T.cupsG C p (m + 1)) (T.f C (p + n + 2)))) =
        lam T.δ m n • T.PV C (p + 1) m (p + m + 1) (m + n + 1) (p + n + 2) := by
      rw [show p + m + 1 + (m + n + 1) = p + 2 * m + n + 1 + 1 by omega,
        T.e_eq (C + 2 * m) (p + 2 * m + n + 1) (by omega)]
      simp only [T.mul_def, T.comp_assoc]
      rw [← T.comp_assoc (T.cap _ _) (T.f _ _), T.cap_f (C + 2 * m) _ (p + m + 1) (by omega) (by omega),
        T.comp_assoc, ← T.comp_assoc (T.cap _ _) (T.fsh _ _ _),
        T.L2_cap_fsh_R (C + 2 * m) _ (p + m + 1) (m + n + 1) (by omega) (by omega), T.comp_assoc,
        ← T.comp_assoc (T.cap _ _) (T.cup _ _), T.zag' (C + 2 * m) _ (by omega), T.id_comp,
        ← T.L2_absorb3 (T.f (C + 2 * m) (p + m + 1)) (T.fsh (C + 2 * m) (p + m + 1) (m + n + 1))
          (T.f_comm_fsh (C + 2 * m) (p + m + 1) (p + m + 1) (m + n + 1) le_rfl (by omega)).symm
          (JW.idem (T.tl (C + 2 * m)) (p + m + 1) (by show p + m + 1 ≤ C + 2 * m; omega)
            (fun k hk => hΔ k (by omega))),
        ← T.comp_assoc (T.f _ _) (T.cap _ _),
        ← T.cap_f (C + 2 * m) (p + 2 * m + n + 1) (p + m + 1) (by omega) (by omega), T.comp_assoc,
        show T.f C (p + n + 2) = T.comp (T.f C (p + n + 1)) (T.f C (p + n + 2)) from
          ((JW.absorb (T.tl C) (m := p + n + 1) (n := p + n + 2) (by omega) (by show p + n + 2 ≤ C; omega)
            (fun k hk => hΔ k (by omega))).2).symm,
        ih', T.comp_smul_right, T.comp_smul_right,
        T.L2_PV_fbig C (p + 1) m (p + m + 1) (m + n) (p + n + 1) (p + n + 2) (by omega) (by omega)
          (fun k hk => hΔ k (by omega)),
        T.L2_ffB_PV C (p + 1) m (p + m + 1) (m + n) (m + n + 1) (p + n + 2) (by omega) (by omega)
          (fun k hk => hΔ k (by omega))]
    rw [ht1, ht2, smul_smul, zero_sub, ← neg_smul, ← neg_mul, lam_succ _ m n (hΔ _ (by omega))]

/-- **MV Lemma 2, form (1)** (`R_f` at `R`): the last strand of the `b`-leg of `V(m+1, n+1, p)`, turned back. -/
theorem cap_PV_bLast (C p m n c : ℕ) (hc : c = n + 1 + p) (hC : c ≤ C)
    (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + m + 1 + n + m)) (T.comp (T.f (C + 2 * (m + 1)) (p + m + 1) *
        T.fsh (C + 2 * (m + 1)) (p + m + 1) (n + m + 1)) (T.comp (T.cupsG C p (m + 1)) (T.f C c))) =
      lam T.δ m n • T.PV C (p + 1) m (p + 1 + m) (n + m) c := by
  subst hc
  rw [show p + 1 + m = p + m + 1 by omega, show n + 1 + p = p + n + 1 by omega,
    show p + m + 1 + n + m = p + 2 * m + n + 1 by omega, show n + m + 1 = m + n + 1 by omega,
    show n + m = m + n by omega]
  exact T.L2_bLast_aux C p m n (by omega) hΔ

/-! ### Form (3): the last strand of the `a`-leg -/

/-- Form (3), the `f ⊗ 1` term: the cap reaches the two innermost left ends, straightens the innermost arc, and the
next arc turns back into the `b` box. `r = q + m` is the Wenzl index. -/
theorem L2_aLast_t1 (C q m n c r : ℕ) (hr : r = q + m) (hc : c = n + q) (hC : c ≤ C) (hδ : T.δ ≠ 0)
    (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m + 2) r)
      (T.comp (T.f (C + 2 * m + 4) r * T.fsh (C + 2 * m + 4) (r + 2) (n + m + 2))
        (T.comp (T.cupsG C q (m + 2)) (T.f C c))) = 0 := by
  subst hr hc
  have hcup : T.cupsG C q (m + 2) = T.comp (T.cup (C + 2 * m + 2) (q + m + 1)) (T.cupsG C q (m + 1)) := rfl
  rw [T.mul_def, T.comp_assoc, ← T.comp_assoc (T.cap _ _),
    T.cap_f (C + 2 * m + 2) (q + m) (q + m) le_rfl (by omega), T.comp_assoc,
    ← T.comp_assoc (T.cap _ _) (T.fsh _ _ _), T.cap_fsh (C + 2 * m + 2) (q + m) (q + m) (n + m + 2) le_rfl (by omega),
    T.comp_assoc, hcup, T.comp_assoc (T.cup _ _), ← T.comp_assoc (T.cap _ _) (T.cup _ _),
    T.zig' (C + 2 * m + 2) (q + m) (by omega), T.id_comp, T.cupsG_succ, T.comp_assoc (T.cup _ _),
    ← T.comp_assoc (T.fsh (C + 2 * m + 2) (q + m) (n + m + 2)),
    T.fsh_cup_eq_zero (C + 2 * m) (q + m) (q + m) (n + m + 2) hδ le_rfl (by omega) (by omega) (by omega)
      (fun k hk => hΔ k (by omega)), T.zero_comp, T.comp_zero]

/-- Form (3), the Wenzl step: the `f e f` term is the one-arc-smaller configuration under a cup and a box. -/
theorem L2_aLast_step (C q m n c k : ℕ) (hk : q + m = k + 1) (hc : c = n + q) (hC : c ≤ C)
    (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m + 2) (k + 1))
      (T.comp (T.f (C + 2 * m + 4) (k + 1 + 1) * T.fsh (C + 2 * m + 4) (k + 3) (n + m + 2))
        (T.comp (T.cupsG C q (m + 2)) (T.f C c))) =
      -rho T.δ (k + 1) • T.comp (T.f (C + 2 * m + 2) (k + 1)) (T.comp (T.fsh (C + 2 * m + 2) (k + 1) (n + m + 2))
        (T.comp (T.cup (C + 2 * m) k) (T.comp (T.cap (C + 2 * m) k)
          (T.comp (T.f (C + 2 * m + 2) (k + 1) * T.fsh (C + 2 * m + 2) (k + 2) (n + m + 1))
            (T.comp (T.cupsG C q (m + 1)) (T.f C c)))))) := by
  have hδ : T.δ ≠ 0 := T.L2_hδ (N := C + 2 * m + 4) (by omega) hΔ
  rw [T.f_succ_rho (C + 2 * m + 4) (k + 1), sub_mul, smul_mul_assoc, T.comp_sub_left, T.comp_smul_left,
    T.comp_sub_right, T.comp_smul_right,
    T.L2_aLast_t1 C q m n c (k + 1) (by omega) hc hC hδ hΔ, zero_sub, ← neg_smul]
  congr 1
  subst hc
  have hcup : T.cupsG C q (m + 2) = T.comp (T.cup (C + 2 * m + 2) (k + 2)) (T.cupsG C q (m + 1)) := by
    rw [show k + 2 = q + (m + 1) by omega]; rfl
  have hB : T.comp (T.fsh (C + 2 * m + 4) (k + 3) (n + m + 2)) (T.cup (C + 2 * m + 2) (k + 2)) =
      T.comp (T.fsh (C + 2 * m + 4) (k + 3) (n + m + 2))
        (T.comp (T.cup (C + 2 * m + 2) (k + 2)) (T.fsh (C + 2 * m + 2) (k + 2) (n + m + 1))) := by
    have h1 : T.comp (T.fsh (C + 2 * m + 4) (k + 4) (n + m + 1)) (T.cup (C + 2 * m + 2) (k + 2)) =
        T.comp (T.cup (C + 2 * m + 2) (k + 2)) (T.fsh (C + 2 * m + 2) (k + 2) (n + m + 1)) :=
      T.fsh_cup (C + 2 * m + 2) (k + 2) (k + 2) (n + m + 1) le_rfl (by omega)
    rw [← h1, ← T.comp_assoc, ← T.mul_def,
      (T.fsh_mul_fsh (C + 2 * m + 4) (k + 3) (n + m + 2) (k + 4) (n + m + 1) (by omega) (by omega) (by omega)
        (fun j hj => hΔ j (by omega))).1]
  have hfc : T.comp (T.f (C + 2 * m + 4) (k + 1)) (T.cup (C + 2 * m + 2) (k + 2)) =
      T.comp (T.cup (C + 2 * m + 2) (k + 2)) (T.f (C + 2 * m + 2) (k + 1)) :=
    T.f_cup (C + 2 * m + 2) (k + 2) (k + 1) (by omega) (by omega)
  have hcf : T.comp (T.cap (C + 2 * m + 2) k) (T.fsh (C + 2 * m + 4) (k + 3) (n + m + 2)) =
      T.comp (T.fsh (C + 2 * m + 2) (k + 1) (n + m + 2)) (T.cap (C + 2 * m + 2) k) :=
    T.cap_fsh (C + 2 * m + 2) k (k + 1) (n + m + 2) (by omega) (by omega)
  have hcc : T.comp (T.cap (C + 2 * m + 2) k) (T.cup (C + 2 * m + 2) (k + 2)) =
      T.comp (T.cup (C + 2 * m) k) (T.cap (C + 2 * m) k) := T.cup_cap (C + 2 * m) k 0 (by omega)
  have hcomm : T.f (C + 2 * m + 4) (k + 1) * T.fsh (C + 2 * m + 4) (k + 3) (n + m + 2) =
      T.fsh (C + 2 * m + 4) (k + 3) (n + m + 2) * T.f (C + 2 * m + 4) (k + 1) :=
    T.f_comm_fsh (C + 2 * m + 4) (k + 1) (k + 3) (n + m + 2) (by omega) (by omega)
  have he : T.e (C + 2 * m + 4) (k + 1) = T.comp (T.cup (C + 2 * m + 2) k) (T.cap (C + 2 * m + 2) k) :=
    T.e_eq (C + 2 * m + 2) k (by omega)
  rw [he, mul_assoc _ (T.f _ _) (T.fsh _ _ _), hcomm, hcup]
  simp only [T.mul_def, T.comp_assoc]
  conv_lhs =>
    rw [← T.comp_assoc (T.cap _ _) (T.f _ _), T.cap_f (C + 2 * m + 2) (k + 1) (k + 1) le_rfl (by omega),
      T.comp_assoc, ← T.comp_assoc (T.cap _ _) (T.cup _ _), T.zag' (C + 2 * m + 2) k (by omega), T.id_comp,
      ← T.comp_assoc (T.f (C + 2 * m + 4) (k + 1)) (T.cup _ _), hfc, T.comp_assoc,
      ← T.comp_assoc (T.fsh (C + 2 * m + 4) (k + 3) (n + m + 2)) (T.cup _ _), hB, T.comp_assoc, T.comp_assoc,
      ← T.comp_assoc (T.cap _ _) (T.fsh _ _ _), hcf, T.comp_assoc,
      ← T.comp_assoc (T.cap _ _) (T.cup _ _), hcc, T.comp_assoc,
      ← T.comp_assoc (T.fsh (C + 2 * m + 2) (k + 2) (n + m + 1)) (T.f _ _), ← T.mul_def,
      ← T.f_comm_fsh (C + 2 * m + 2) (k + 1) (k + 2) (n + m + 1) (by omega) (by omega), T.mul_def, T.comp_assoc]

/-- Form (3) in normalised indices. -/
theorem L2_aLast_aux (C p m n : ℕ) (hC : n + p + 1 ≤ C) (hΔ : ∀ k, k < C + 2 * m + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + m))
      (T.comp (T.f (C + 2 * m + 2) (p + m + 1) * T.fsh (C + 2 * m + 2) (p + m + 2) (n + m + 1))
        (T.comp (T.cupsG C (p + 1) (m + 1)) (T.f C (n + p + 1)))) =
      lam T.δ p m • T.PV C p m (p + m) (n + m + 1) (n + p + 1) := by
  induction m with
  | zero =>
    show T.comp (T.cap C p) (T.comp (T.f (C + 2) (p + 1) * T.fsh (C + 2) (p + 2) (n + 1))
        (T.comp (T.comp (T.cup C (p + 1)) (T.id C)) (T.f C (n + p + 1)))) =
      lam T.δ p 0 • T.PV C p 0 p (n + 1) (n + p + 1)
    rw [T.comp_id, T.f_comm_fsh (C + 2) (p + 1) (p + 2) (n + 1) (by omega) (by omega), T.mul_def, T.comp_assoc,
      ← T.comp_assoc (T.cap _ _) (T.fsh _ _ _), T.cap_fsh C p p (n + 1) le_rfl (by omega), T.comp_assoc,
      ← T.comp_assoc (T.f _ _) (T.cup _ _), T.f_cup C (p + 1) (p + 1) le_rfl (by omega), T.comp_assoc,
      ← T.comp_assoc (T.cap _ _) (T.cup _ _), T.zig' C p (by omega), T.id_comp, ← T.mul_def (T.f C (p + 1)),
      (JW.absorb (T.tl C) (m := p + 1) (n := n + p + 1) (by omega) (by show n + p + 1 ≤ C; omega)
        (fun k hk => hΔ k (by omega))).2, ← T.mul_def,
      (T.f_mul_fsh C p (n + 1) (n + p + 1) (by omega) hC (fun k hk => hΔ k (by omega))).2,
      lam_zero_right _ _ (hΔ p (by omega)), one_smul,
      T.PV_zero C p p (n + 1) (n + p + 1) (by omega) hC (fun k hk => hΔ k (by omega))]
  | succ m ih =>
    show T.comp (T.cap (C + 2 * m + 2) (p + m + 1))
        (T.comp (T.f (C + 2 * m + 4) (p + m + 1 + 1) * T.fsh (C + 2 * m + 4) (p + m + 3) (n + m + 2))
          (T.comp (T.cupsG C (p + 1) (m + 2)) (T.f C (n + p + 1)))) =
      lam T.δ p (m + 1) • T.PV C p (m + 1) (p + m + 1) (n + m + 2) (n + p + 1)
    have hS := T.PV_succ C p m (n + 1) (n + p + 1) (by omega) hC (fun k hk => hΔ k (by omega))
    rw [show n + 1 + m + 1 = n + m + 2 by omega, show n + 1 + m = n + m + 1 by omega] at hS
    rw [T.L2_aLast_step C (p + 1) m n (n + p + 1) (p + m) (by omega) (by omega) hC (fun k hk => hΔ k (by omega)),
      ih (fun k hk => hΔ k (by omega)), T.comp_smul_right, T.comp_smul_right, T.comp_smul_right, smul_smul,
      ← T.comp_assoc (T.f _ _) (T.fsh _ _ _), ← T.mul_def, ← hS, lam_succ _ p m (hΔ _ (by omega))]

/-- **MV Lemma 2, form (3)** (`R_a` at `X`): the last strand of the `a`-leg of `V(m+1, n, p+1)`, turned back. -/
theorem cap_PV_aLast (C p m n c : ℕ) (hc : c = n + p + 1) (hC : c ≤ C)
    (hΔ : ∀ k, k < C + 2 * m + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + m)) (T.comp (T.f (C + 2 * (m + 1)) (p + m + 1) *
        T.fsh (C + 2 * (m + 1)) (p + 1 + (m + 1)) (n + m + 1)) (T.comp (T.cupsG C (p + 1) (m + 1)) (T.f C c))) =
      lam T.δ p m • T.PV C p m (p + m) (n + 1 + m) c := by
  subst hc
  rw [show p + 1 + (m + 1) = p + m + 2 by omega, show n + 1 + m = n + m + 1 by omega]
  exact T.L2_aLast_aux C p m n hC hΔ

/-- **Form (3), zero variant** (`p`-corner colour `0`): the left side vanishes. -/
theorem cap_PV_aLast_p0 (C m n : ℕ) (hC : n ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * (m + 1)) m) (T.comp (T.f (C + 2 * (m + 2)) (m + 1) *
      T.fsh (C + 2 * (m + 2)) (m + 2) (n + m + 2)) (T.comp (T.cupsG C 0 (m + 2)) (T.f C n))) = 0 := by
  have hδ : T.δ ≠ 0 := T.L2_hδ (N := C + 2 * m + 4) (by omega) hΔ
  induction m with
  | zero => exact T.L2_aLast_t1 C 0 0 n n 0 rfl (by omega) hC hδ hΔ
  | succ m ih =>
    refine (T.L2_aLast_step C 0 (m + 1) n n m (by omega) (by omega) hC (fun k hk => hΔ k (by omega))).trans ?_
    erw [ih (fun k hk => hΔ k (by omega))]
    rw [T.comp_zero, T.comp_zero, T.comp_zero, smul_zero]

/-! ### Form (5): the first strand of the `b`-leg -/

/-- Form (5), the `f ⊗ 1` term: the cap straightens the innermost arc, and the next arc turns back into the `a` box. -/
theorem L2_bFirst_t1 (C p m b : ℕ) (hb : p + b ≤ C + m) (hδ : T.δ ≠ 0) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0)
    {k : ℕ} (Z : T.Hom k C) :
    T.comp (T.cap (C + 2 * m + 2) (p + m + 2))
      (T.comp (T.fsh (C + 2 * m + 4) (p + m + 3 + 1) b * T.f (C + 2 * m + 4) (p + m + 2))
        (T.comp (T.cupsG C p (m + 2)) Z)) = 0 := by
  have hcup : T.cupsG C p (m + 2) = T.comp (T.cup (C + 2 * m + 2) (p + m + 1)) (T.cupsG C p (m + 1)) := rfl
  rw [T.mul_def, T.comp_assoc, ← T.comp_assoc (T.cap _ _) (T.fsh _ _ _),
    T.cap_fsh (C + 2 * m + 2) (p + m + 2) (p + m + 2) b le_rfl (by omega), T.comp_assoc,
    ← T.comp_assoc (T.cap _ _) (T.f _ _), T.cap_f (C + 2 * m + 2) (p + m + 2) (p + m + 2) le_rfl (by omega),
    T.comp_assoc, hcup, T.comp_assoc (T.cup _ _), ← T.comp_assoc (T.cap _ _) (T.cup _ _),
    T.zag' (C + 2 * m + 2) (p + m + 1) (by omega), T.id_comp, T.cupsG_succ, T.comp_assoc (T.cup _ _),
    ← T.comp_assoc (T.f (C + 2 * m + 2) (p + m + 2)),
    T.f_cup_eq_zero (C + 2 * m) (p + m) (p + m + 2) hδ (by omega) (by omega) (by omega)
      (fun k hk => hΔ k (by omega)), T.zero_comp, T.comp_zero]

/-- Form (5), the Wenzl step (uniform in the size `b + 1` of the `b` box). -/
theorem L2_bFirst_step (C p m b c : ℕ) (hb : p + b ≤ C + m) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m + 2) (p + m + 2))
      (T.comp (T.fsh (C + 2 * m + 4) (p + m + 3) (b + 1) * T.f (C + 2 * m + 4) (p + m + 2))
        (T.comp (T.cupsG C p (m + 2)) (T.f C c))) =
      -rho T.δ b • T.comp (T.fsh (C + 2 * m + 2) (p + m + 2) b) (T.comp (T.f (C + 2 * m + 2) (p + m + 2))
        (T.comp (T.cup (C + 2 * m) (p + m + 1)) (T.comp (T.cap (C + 2 * m) (p + m + 1))
          (T.comp (T.fsh (C + 2 * m + 2) (p + m + 2) b * T.f (C + 2 * m + 2) (p + m + 1))
            (T.comp (T.cupsG C p (m + 1)) (T.f C c)))))) := by
  have hδ : T.δ ≠ 0 := T.L2_hδ (N := C + 2 * m + 4) (by omega) hΔ
  rw [T.fsh_succ_rho (C + 2 * m + 4) (p + m + 3) b (by omega) (fun k hk => hΔ k (by omega)), sub_mul,
    smul_mul_assoc, T.comp_sub_left, T.comp_smul_left, T.comp_sub_right, T.comp_smul_right,
    T.L2_bFirst_t1 C p m b hb hδ hΔ, zero_sub, ← neg_smul]
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [rho_zero, neg_zero, zero_smul, zero_smul]
  congr 1
  have hcup : T.cupsG C p (m + 2) = T.comp (T.cup (C + 2 * m + 2) (p + m + 1)) (T.cupsG C p (m + 1)) := rfl
  have he : T.e (C + 2 * m + 4) (p + m + 3 + 1) =
      T.comp (T.cup (C + 2 * m + 2) (p + m + 3)) (T.cap (C + 2 * m + 2) (p + m + 3)) :=
    T.e_eq (C + 2 * m + 2) (p + m + 3) (by omega)
  have hcf : T.comp (T.cap (C + 2 * m + 2) (p + m + 2)) (T.fsh (C + 2 * m + 4) (p + m + 3 + 1) b) =
      T.comp (T.fsh (C + 2 * m + 2) (p + m + 2) b) (T.cap (C + 2 * m + 2) (p + m + 2)) :=
    T.cap_fsh (C + 2 * m + 2) (p + m + 2) (p + m + 2) b le_rfl (by omega)
  have hA : T.comp (T.f (C + 2 * m + 4) (p + m + 2)) (T.cup (C + 2 * m + 2) (p + m + 1)) =
      T.comp (T.f (C + 2 * m + 4) (p + m + 2))
        (T.comp (T.cup (C + 2 * m + 2) (p + m + 1)) (T.f (C + 2 * m + 2) (p + m + 1))) := by
    rw [← T.f_cup (C + 2 * m + 2) (p + m + 1) (p + m + 1) le_rfl (by omega), ← T.comp_assoc, ← T.mul_def,
      (JW.absorb (T.tl (C + 2 * m + 4)) (m := p + m + 1) (n := p + m + 2) (by omega)
        (by show p + m + 2 ≤ C + 2 * m + 4; omega) (fun k hk => hΔ k (by omega))).1]
  have hcomm : T.f (C + 2 * m + 4) (p + m + 2) * T.fsh (C + 2 * m + 4) (p + m + 3 + 1) b =
      T.fsh (C + 2 * m + 4) (p + m + 3 + 1) b * T.f (C + 2 * m + 4) (p + m + 2) :=
    T.f_comm_fsh (C + 2 * m + 4) (p + m + 2) (p + m + 3 + 1) b (by omega) (by omega)
  have hfc : T.comp (T.fsh (C + 2 * m + 4) (p + m + 3 + 1) b) (T.cup (C + 2 * m + 2) (p + m + 1)) =
      T.comp (T.cup (C + 2 * m + 2) (p + m + 1)) (T.fsh (C + 2 * m + 2) (p + m + 2) b) :=
    T.fsh_cup (C + 2 * m + 2) (p + m + 1) (p + m + 2) b (by omega) (by omega)
  have hcc : T.comp (T.cap (C + 2 * m + 2) (p + m + 3)) (T.cup (C + 2 * m + 2) (p + m + 1)) =
      T.comp (T.cup (C + 2 * m) (p + m + 1)) (T.cap (C + 2 * m) (p + m + 1)) :=
    T.cap_cup (C + 2 * m) (p + m + 1) 0 (by omega)
  rw [he, mul_assoc _ (T.fsh _ _ _) (T.f _ _), hcup]
  simp only [T.mul_def, T.comp_assoc]
  conv_lhs =>
    rw [← T.comp_assoc (T.cap _ _) (T.fsh _ _ _), hcf, T.comp_assoc, ← T.comp_assoc (T.cap _ _) (T.cup _ _),
      T.zig' (C + 2 * m + 2) (p + m + 2) (by omega), T.id_comp,
      ← T.comp_assoc (T.f (C + 2 * m + 4) (p + m + 2)) (T.cup _ _), hA, T.comp_assoc,
      ← T.comp_assoc (T.fsh (C + 2 * m + 4) (p + m + 3 + 1) b) (T.f _ _), ← T.mul_def, ← hcomm, T.mul_def,
      T.comp_assoc (T.f (C + 2 * m + 4) (p + m + 2)), T.comp_assoc (T.cup (C + 2 * m + 2) (p + m + 1)),
      ← T.comp_assoc (T.fsh (C + 2 * m + 4) (p + m + 3 + 1) b) (T.cup _ _), hfc, T.comp_assoc,
      ← T.comp_assoc (T.cap _ _) (T.f _ _), T.cap_f (C + 2 * m + 2) (p + m + 3) (p + m + 2) (by omega) (by omega),
      T.comp_assoc, ← T.comp_assoc (T.cap _ _) (T.cup _ _), hcc, T.comp_assoc]

/-- Form (5) in normalised indices. -/
theorem L2_bFirst_aux (C p m n c : ℕ) (hc : c = n + 1 + p) (hC : c ≤ C)
    (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + m + 1))
      (T.comp (T.fsh (C + 2 * m + 2) (p + m + 2) (n + m + 1) * T.f (C + 2 * m + 2) (p + m + 1))
        (T.comp (T.cupsG C p (m + 1)) (T.f C c))) =
      lam T.δ n m • T.PV C (p + 1) m (p + m + 1) (n + m) c := by
  induction m with
  | zero =>
    show T.comp (T.cap C (p + 1)) (T.comp (T.fsh (C + 2) (p + 2) (n + 1) * T.f (C + 2) (p + 1))
        (T.comp (T.comp (T.cup C p) (T.id C)) (T.f C c))) = lam T.δ n 0 • T.PV C (p + 1) 0 (p + 1) n c
    rw [T.comp_id, ← T.f_comm_fsh (C + 2) (p + 1) (p + 2) (n + 1) (by omega) (by omega), T.mul_def, T.comp_assoc,
      ← T.comp_assoc (T.fsh _ _ _) (T.cup _ _), T.fsh_cup C p p (n + 1) le_rfl (by omega), T.comp_assoc,
      ← T.mul_def (T.fsh C p (n + 1)), (T.f_mul_fsh C p (n + 1) c (by omega) hC (fun k hk => hΔ k (by omega))).2,
      ← T.comp_assoc (T.cap _ _) (T.f _ _), T.cap_f C (p + 1) (p + 1) le_rfl (by omega), T.comp_assoc,
      ← T.comp_assoc (T.cap _ _) (T.cup _ _), T.zag' C p (by omega), T.id_comp, ← T.mul_def,
      (JW.absorb (T.tl C) (m := p + 1) (n := c) (by omega) (by show c ≤ C; omega) (fun k hk => hΔ k (by omega))).2,
      lam_zero_right _ _ (hΔ n (by omega)), one_smul,
      T.PV_zero C (p + 1) (p + 1) n c (by omega) hC (fun k hk => hΔ k (by omega))]
  | succ m ih =>
    show T.comp (T.cap (C + 2 * m + 2) (p + m + 2))
        (T.comp (T.fsh (C + 2 * m + 4) (p + m + 3) (n + m + 1 + 1) * T.f (C + 2 * m + 4) (p + m + 2))
          (T.comp (T.cupsG C p (m + 2)) (T.f C c))) =
      lam T.δ n (m + 1) • T.PV C (p + 1) (m + 1) (p + m + 2) (n + m + 1) c
    have hS := T.PV_succ C (p + 1) m n c (by omega) hC (fun k hk => hΔ k (by omega))
    rw [show p + 1 + m + 1 = p + m + 2 by omega, show p + 1 + m = p + m + 1 by omega] at hS
    rw [T.L2_bFirst_step C p m (n + m + 1) c (by omega) (fun k hk => hΔ k (by omega)),
      ih (fun k hk => hΔ k (by omega)), T.comp_smul_right, T.comp_smul_right, T.comp_smul_right, smul_smul,
      ← T.comp_assoc (T.fsh _ _ _) (T.f _ _), ← T.mul_def,
      ← T.f_comm_fsh (C + 2 * m + 2) (p + m + 2) (p + m + 2) (n + m + 1) le_rfl (by omega), ← hS,
      show n + m + 1 = n + m + 1 from rfl, lam_succ _ n m (hΔ _ (by omega))]

/-- **MV Lemma 2, form (5)** (`R_d` at `X`): the first strand of the `b`-leg of `V(m+1, n+1, p)`, turned back. -/
theorem cap_PV_bFirst (C p m n c : ℕ) (hc : c = n + 1 + p) (hC : c ≤ C)
    (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + m + 1)) (T.comp (T.fsh (C + 2 * (m + 1)) (p + m + 2) (n + m + 1) *
        T.f (C + 2 * (m + 1)) (p + m + 1)) (T.comp (T.cupsG C p (m + 1)) (T.f C c))) =
      lam T.δ n m • T.PV C (p + 1) m (p + 1 + m) (n + m) c := by
  rw [show p + 1 + m = p + m + 1 by omega]
  exact T.L2_bFirst_aux C p m n c hc hC hΔ

/-- **Form (5), zero variant** (`n`-corner colour `0`): the left side vanishes. -/
theorem cap_PV_bFirst_n0 (C p m : ℕ) (hC : p ≤ C) (hΔ : ∀ k, k < C + 2 * m + 4 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * (m + 1)) (p + m + 2)) (T.comp (T.fsh (C + 2 * (m + 2)) (p + m + 3) (m + 1) *
      T.f (C + 2 * (m + 2)) (p + m + 2)) (T.comp (T.cupsG C p (m + 2)) (T.f C p))) = 0 := by
  induction m with
  | zero =>
    refine (T.L2_bFirst_step C p 0 0 p (by omega) hΔ).trans ?_
    rw [rho_zero, neg_zero, zero_smul]
  | succ m ih =>
    refine (T.L2_bFirst_step C p (m + 1) (m + 1) p (by omega) hΔ).trans ?_
    erw [ih (fun k hk => hΔ k (by omega))]
    rw [T.comp_zero, T.comp_zero, T.comp_zero, smul_zero]

/-! ### Form (4): the last input strand, turned back by a cup below the vertex -/

theorem L2_ff_mul_f (N a b a' : ℕ) (ha' : a' ≤ a) (hab : a + b ≤ N) (hΔ : ∀ k, k < N → Δ T.δ k ≠ 0) :
    T.ff N a b * T.f N a' = T.ff N a b := by
  rw [ff, mul_assoc, ← T.f_comm_fsh N a' a b ha' hab, ← mul_assoc,
    (JW.absorb (T.tl N) (m := a') (n := a) ha' (by show a ≤ N; omega) (fun k hk => hΔ k (by omega))).1]

theorem L2_ff_mul_ff (N a b b' : ℕ) (hb : b' ≤ b) (hab : a + b ≤ N) (hΔ : ∀ k, k < N → Δ T.δ k ≠ 0) :
    T.ff N a b * T.ff N a b' = T.ff N a b := by
  rw [ff, ff, mul_assoc, ← mul_assoc (T.fsh N a b), ← T.f_comm_fsh N a a b le_rfl hab]
  simp only [← mul_assoc]
  rw [JW.idem (T.tl N) a (by show a ≤ N; omega) (fun k hk => hΔ k (by omega)), mul_assoc,
    (T.fsh_mul_fsh N a b a b' le_rfl (by omega) hab (fun k hk => hΔ k (by omega))).1]

/-- A cup on the left of nested cups at `q + 1` is the outermost of `m + 1` nested cups at `q`. -/
theorem L2_cupsG_outer (C q m : ℕ) :
    T.comp (T.cupsG (C + 2) (q + 1) m) (T.cup C q) =
      T.comp (T.eqH (by omega : C + 2 * (m + 1) = C + 2 + 2 * m)) (T.cupsG C q (m + 1)) := by
  induction m with
  | zero =>
    show T.comp (T.id (C + 2)) (T.cup C q) = T.comp (T.eqH (rfl : C + 2 = C + 2)) (T.comp (T.cup C q) (T.id C))
    rw [T.eqH_self, T.id_comp, T.id_comp, T.comp_id]
  | succ m ih =>
    show T.comp (T.comp (T.cup (C + 2 + 2 * m) (q + 1 + m)) (T.cupsG (C + 2) (q + 1) m)) (T.cup C q) =
      T.comp (T.eqH (by omega : C + 2 * (m + 1) + 2 = C + 2 + 2 * m + 2))
        (T.comp (T.cup (C + 2 * (m + 1)) (q + (m + 1))) (T.cupsG C q (m + 1)))
    rw [T.comp_assoc, ih, ← T.comp_assoc, T.cup_eqH, T.comp_assoc, show q + 1 + m = q + (m + 1) by omega]

/-- Form (4), the `f ⊗ 1` term: the cup rises past the arcs and turns back into the `b` box. -/
theorem L2_cLast_t1 (C' q m a B s : ℕ) (ha : a = q + m) (hB : s + m + 2 = q + B) (hq : q ≤ s) (hC : s ≤ C')
    (hδ : T.δ ≠ 0) (hΔ : ∀ k, k < C' + 2 * m + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.ff (C' + 2 + 2 * m) a B)
      (T.comp (T.cupsG (C' + 2) q m) (T.comp (T.f (C' + 2) s) (T.cup C' s))) = 0 := by
  subst ha
  rw [T.f_cup C' s s le_rfl hC, ← T.comp_assoc (T.cupsG _ _ _) (T.cup _ _), T.cupsG_cupR C' q m s hq hC,
    T.comp_assoc, ← T.comp_assoc (T.ff _ _ _) (T.eqH _), ← T.eqH_ff, T.comp_assoc, ff,
    T.f_comm_fsh (C' + 2 * m + 2) (q + m) (q + m) B le_rfl (by omega), T.mul_def, T.comp_assoc,
    T.comp_assoc (T.cup (C' + 2 * m) (s + 2 * m)),
    ← T.comp_assoc (T.f _ _) (T.cup _ _), T.f_cup (C' + 2 * m) (s + 2 * m) (q + m) (by omega) (by omega),
    T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _) (T.cup _ _),
    T.fsh_cup_eq_zero (C' + 2 * m) (s + 2 * m) (q + m) B hδ (by omega) (by omega) (by omega) (by omega)
      (fun k hk => hΔ k (by omega)), T.zero_comp, T.comp_zero]

/-- Form (4), the Wenzl step on the input box. -/
theorem L2_cLast_step (C' q m a B B' r : ℕ) (ha : a = q + m) (hB : r + m + 3 = q + B) (hB' : B = B' + 1)
    (hq : q ≤ r + 1) (hC : r + 1 ≤ C') (hΔ : ∀ k, k < C' + 2 * m + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.ff (C' + 2 + 2 * m) a B)
      (T.comp (T.cupsG (C' + 2) q m) (T.comp (T.f (C' + 2) (r + 1 + 1)) (T.cup C' (r + 1)))) =
      -rho T.δ (r + 1) • T.comp (T.ff (C' + 2 + 2 * m) a B)
        (T.comp (T.comp (T.ff (C' + 2 + 2 * m) a B')
          (T.comp (T.cupsG (C' + 2) q m) (T.comp (T.f (C' + 2) (r + 1)) (T.cup C' r)))) (T.f C' (r + 1))) := by
  have hδ : T.δ ≠ 0 := T.L2_hδ (N := C' + 2 * m + 2) (by omega) hΔ
  rw [T.f_succ_rho (C' + 2) (r + 1), T.comp_sub_left, T.comp_smul_left, T.comp_sub_right, T.comp_smul_right,
    T.comp_sub_right, T.comp_smul_right, T.L2_cLast_t1 C' q m a B (r + 1) ha (by omega) hq hC hδ hΔ, zero_sub,
    ← neg_smul]
  congr 1
  have hin : T.comp (T.f (C' + 2) (r + 1) * T.e (C' + 2) (r + 1) * T.f (C' + 2) (r + 1)) (T.cup C' (r + 1)) =
      T.comp (T.f (C' + 2) (r + 1)) (T.comp (T.cup C' r) (T.f C' (r + 1))) := by
    rw [T.e_eq C' r (by omega)]
    simp only [T.mul_def, T.comp_assoc]
    rw [T.f_cup C' (r + 1) (r + 1) le_rfl hC, ← T.comp_assoc (T.cap C' r), T.zig' C' r (by omega), T.id_comp]
  subst hB'
  rw [hin]
  conv_rhs =>
    rw [T.comp_assoc (T.ff (C' + 2 + 2 * m) a B'), T.comp_assoc (T.cupsG (C' + 2) q m),
      T.comp_assoc (T.f (C' + 2) (r + 1)) (T.cup C' r), ← T.comp_assoc (T.ff (C' + 2 + 2 * m) a (B' + 1)),
      ← T.mul_def, T.L2_ff_mul_ff (C' + 2 + 2 * m) a (B' + 1) B' (by omega) (by omega) (fun k hk => hΔ k (by omega))]

/-- Form (4) in normalised indices. -/
theorem L2_cLast_aux (C' p m n : ℕ) (hC : p + n ≤ C') (hΔ : ∀ k, k < C' + 2 * m + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.ff (C' + 2 + 2 * m) (p + m + 1) (m + n + 1))
      (T.comp (T.cupsG (C' + 2) (p + 1) m) (T.comp (T.f (C' + 2) (p + n + 1)) (T.cup C' (p + n)))) =
      lam T.δ p n • T.comp (T.eqH (by omega : C' + 2 * (m + 1) = C' + 2 + 2 * m))
        (T.PV C' p (m + 1) (p + m + 1) (m + n + 1) (p + n)) := by
  induction n with
  | zero =>
    show T.comp (T.ff (C' + 2 + 2 * m) (p + m + 1) (m + 1))
        (T.comp (T.cupsG (C' + 2) (p + 1) m) (T.comp (T.f (C' + 2) (p + 1)) (T.cup C' p))) =
      lam T.δ p 0 • T.comp (T.eqH (by omega : C' + 2 * (m + 1) = C' + 2 + 2 * m))
        (T.PV C' p (m + 1) (p + m + 1) (m + 1) p)
    rw [← T.comp_assoc (T.cupsG _ _ _) (T.f _ _), ← T.f_cupsG (C' + 2) (p + 1) m (p + 1) le_rfl (by omega),
      T.comp_assoc, ← T.comp_assoc (T.ff _ _ _) (T.f _ _), ← T.mul_def,
      T.L2_ff_mul_f (C' + 2 + 2 * m) (p + m + 1) (m + 1) (p + 1) (by omega) (by omega)
        (fun k hk => hΔ k (by omega)), T.L2_cupsG_outer C' p m, lam_zero_right _ _ (hΔ p (by omega)), one_smul]
    unfold PV
    rw [← T.f_cupsG C' p (m + 1) p le_rfl (by omega), ← T.comp_assoc (T.ff _ _ _) (T.f _ _), ← T.mul_def,
      T.L2_ff_mul_f (C' + 2 * (m + 1)) (p + m + 1) (m + 1) p (by omega) (by omega) (fun k hk => hΔ k (by omega)),
      ← T.comp_assoc (T.eqH _) (T.ff _ _ _), T.eqH_ff, T.comp_assoc]
  | succ n ih =>
    show T.comp (T.ff (C' + 2 + 2 * m) (p + m + 1) (m + n + 1 + 1))
        (T.comp (T.cupsG (C' + 2) (p + 1) m) (T.comp (T.f (C' + 2) (p + n + 1 + 1)) (T.cup C' (p + n + 1)))) =
      lam T.δ p (n + 1) • T.comp (T.eqH (by omega : C' + 2 * (m + 1) = C' + 2 + 2 * m))
        (T.PV C' p (m + 1) (p + m + 1) (m + n + 1 + 1) (p + n + 1))
    rw [T.L2_cLast_step C' (p + 1) m (p + m + 1) (m + n + 1 + 1) (m + n + 1) (p + n) (by omega) (by omega) rfl
        (by omega) (by omega) hΔ, ih (by omega), T.comp_smul_left, T.comp_smul_right, smul_smul,
      T.comp_assoc (T.eqH _),
      T.L2_PV_fbig C' p (m + 1) (p + m + 1) (m + n + 1) (p + n) (p + n + 1) (by omega) (by omega)
        (fun k hk => hΔ k (by omega)),
      ← T.comp_assoc (T.ff _ _ _) (T.eqH _), ← T.eqH_ff, T.comp_assoc, ff, T.mul_def, T.comp_assoc,
      T.L2_ffB_PV C' p (m + 1) (p + m + 1) (m + n + 1) (m + n + 1 + 1) (p + n + 1) (by omega) (by omega)
        (fun k hk => hΔ k (by omega)), lam_succ _ p n (hΔ _ (by omega))]

/-- **MV Lemma 2, form (4)** (`R_a` at `R`): the last input strand of `V(m, n+1, p+1)`, turned back by a cup below
the vertex, is `lam p n` times the vertex `V(m+1, n, p)`. -/
theorem PV_cup_cLast (C' p m n : ℕ) (hC : n + p ≤ C') (hΔ : ∀ k, k < C' + 2 * m + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.ff (C' + 2 + 2 * m) (p + 1 + m) (n + 1 + m))
      (T.comp (T.cupsG (C' + 2) (p + 1) m) (T.comp (T.f (C' + 2) (n + p + 1)) (T.cup C' (n + p)))) =
      lam T.δ p n • T.comp (T.eqH (by omega)) (T.PV C' p (m + 1) (p + m + 1) (n + m + 1) (n + p)) := by
  rw [show p + 1 + m = p + m + 1 by omega, show n + 1 + m = m + n + 1 by omega,
    show n + p + 1 = p + n + 1 by omega, show n + p = p + n by omega, show n + m + 1 = m + n + 1 by omega]
  exact T.L2_cLast_aux C' p m n (by omega) hΔ

/-- **Form (4), zero variant** (`p`-corner colour `0`): the left side vanishes. -/
theorem PV_cup_cLast_p0 (C' m n : ℕ) (hC : n ≤ C') (hΔ : ∀ k, k < C' + 2 * m + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.ff (C' + 2 + 2 * m) m (n + 2 + m))
      (T.comp (T.cupsG (C' + 2) 0 m) (T.comp (T.f (C' + 2) (n + 1)) (T.cup C' n))) = 0 := by
  have hδ : T.δ ≠ 0 := T.L2_hδ (N := C' + 2 * m + 2) (by omega) hΔ
  induction n with
  | zero => exact T.L2_cLast_t1 C' 0 m m (0 + 2 + m) 0 (by omega) (by omega) le_rfl (by omega) hδ hΔ
  | succ n ih =>
    refine (T.L2_cLast_step C' 0 m m (n + 1 + 2 + m) (n + 2 + m) n (by omega) (by omega) (by omega) (by omega)
      (by omega) hΔ).trans ?_
    rw [ih (by omega), T.zero_comp, T.comp_zero, smul_zero]

/-- **Form (1), zero variant** (`m`-corner colour `0`): the reduced `a ⊗ b` box is absorbed into the input box,
into which the cap turns back. -/
theorem cap_PV_bLast_m0 (C p n : ℕ) (hC : p + n + 2 ≤ C + 2) (hΔ : ∀ k, k < C + 2 → Δ T.δ k ≠ 0) :
    T.comp (T.cap C (p + n)) (T.comp (T.f (C + 2) p * T.fsh (C + 2) p (n + 1)) (T.f (C + 2) (p + n + 2))) = 0 := by
  have hδ : T.δ ≠ 0 := T.L2_hδ (N := C + 2) (by omega) hΔ
  rw [T.mul_def, T.comp_assoc, ← T.mul_def (T.fsh _ _ _),
    (T.f_mul_fsh (C + 2) p (n + 1) (p + n + 2) (by omega) hC (fun k hk => hΔ k (by omega))).2, ← T.mul_def,
    (JW.absorb (T.tl (C + 2)) (m := p) (n := p + n + 2) (by omega) (by show p + n + 2 ≤ C + 2; omega)
      (fun k hk => hΔ k (by omega))).2,
    T.cap_f_eq_zero C (p + n) (p + n + 2) hδ le_rfl hC (by omega) (fun k hk => hΔ k (by omega))]

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's standard axioms (or a subset).
#print axioms JonesRec.TLC.TLCat.cap_PV_bLast
#print axioms JonesRec.TLC.TLCat.cap_PV_aLast
#print axioms JonesRec.TLC.TLCat.PV_cup_cLast
#print axioms JonesRec.TLC.TLCat.cap_PV_bFirst
#print axioms JonesRec.TLC.TLCat.cap_PV_bLast_m0
#print axioms JonesRec.TLC.TLCat.cap_PV_aLast_p0
#print axioms JonesRec.TLC.TLCat.PV_cup_cLast_p0
#print axioms JonesRec.TLC.TLCat.cap_PV_bFirst_n0
