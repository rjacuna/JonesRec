import JonesRec.TL.TetNet

/-!
# Planar lemmas for the tetrahedral net (plan §4.1)

* `fsh_succ_rho_last`: Wenzl's recursion on the LAST strand of a block, uniformly (`rho 0 = 0`);
* `e_mirror_cupsG`: a cap–cup on the right ends of two adjacent nested arcs equals the one on their left ends;
* `fsh_cupsG_slide` (Z1): a block on the right ends of the innermost `k` arcs slides to their left ends;
* `PV_n0`: the vertex with no `n`-arcs is `f (a + m) ∘ cupsG`;
* `capsG_cupsG` (Z2): `m` caps straighten the outermost `m` of `p + m` nested arcs against the input strands;
* `cap_PV_cup_n0`: the partial closure of an `n = 0` vertex round its right side vanishes.

(`fsh_comm_fsh` of the plan is already in `TetNet.lean`.)
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

open JW

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### Wenzl on the last strand of a block -/

/-- Wenzl's recursion on the last strand of the block after strand `k`, uniformly in `a`. -/
theorem fsh_succ_rho_last (N k a : ℕ) :
    T.fsh N k (a + 1) = T.fsh N k a - rho T.δ a • (T.fsh N k a * T.e N (k + a) * T.fsh N k a) := by
  match a with
  | 0 => simp [rho]
  | a + 1 => exact JW.f_add_two (T.tlShift N k) a

/-- A block commutes with a cap–cup to its right. -/
theorem fsh_comm_e (N k b i : ℕ) (hi : k + b + 1 ≤ i) (hiN : i < N) :
    T.fsh N k b * T.e N i = T.e N i * T.fsh N k b := by
  have h := JW.f_comm (T.tlShift N k) b (i - k) (by omega) (by show i - k < N - k; omega)
  rw [tlShift_e, show k + (i - k) = i by omega] at h
  exact h

/-! ### Far commutation of a cap–cup with a cup, with no side conditions on the object -/

theorem e_cup_farR (M i r : ℕ) (h : i + 3 ≤ r) :
    T.comp (T.e (M + 2) r) (T.cup M i) = T.comp (T.cup M i) (T.e M (r - 2)) := by
  by_cases hr : r ≤ M + 1
  · obtain ⟨N, rfl⟩ : ∃ N, M = N + 2 := ⟨M - 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, r = i + 3 + k := ⟨r - (i + 3), by omega⟩
    rw [show i + 3 + k - 2 = i + 1 + k by omega]
    exact T.cup_e_far_right N i k (by omega)
  · rw [T.e_of_ge (M + 2) r (by omega), T.e_of_ge M (r - 2) (by omega), T.zero_comp, T.comp_zero]

theorem e_cup_farL (M a c : ℕ) (hc : a + 2 ≤ c) (hcM : c ≤ M) :
    T.comp (T.e (M + 2) (a + 1)) (T.cup M c) = T.comp (T.cup M c) (T.e M (a + 1)) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 2 := ⟨M - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, c = a + 2 + k := ⟨c - (a + 2), by omega⟩
  exact T.cup_e_far_left N a k (by omega)

/-! ### The mirror of a cap–cup on nested arcs -/

/-- The innermost two arcs: the cap–cup on their right ends equals the one on their left ends. -/
theorem e_mirror_base (N q : ℕ) (hq : q ≤ N) :
    T.comp (T.e (N + 4) (q + 3)) (T.comp (T.cup (N + 2) (q + 1)) (T.cup N q)) =
      T.comp (T.e (N + 4) (q + 1)) (T.comp (T.cup (N + 2) (q + 1)) (T.cup N q)) := by
  have hr : T.e (N + 4) (q + 3) = T.comp (T.cup (N + 2) (q + 2)) (T.cap (N + 2) (q + 2)) :=
    T.e_eq (N + 2) (q + 2) (by omega)
  have hl : T.e (N + 4) (q + 1) = T.comp (T.cup (N + 2) q) (T.cap (N + 2) q) := T.e_eq (N + 2) q (by omega)
  have hzag : T.comp (T.cap (N + 2) (q + 2)) (T.cup (N + 2) (q + 1)) = T.id (N + 2) := T.zag (N + 1) (q + 1) (by omega)
  have hzig : T.comp (T.cap (N + 2) q) (T.cup (N + 2) (q + 1)) = T.id (N + 2) := T.zig (N + 1) q (by omega)
  have hcc : T.comp (T.cup (N + 2) (q + 2)) (T.cup N q) = T.comp (T.cup (N + 2) q) (T.cup N q) :=
    T.cup_cup N q 0 (by omega)
  rw [hr, hl, T.comp_assoc, ← T.comp_assoc (T.cap _ _), hzag, T.id_comp, hcc, T.comp_assoc,
    ← T.comp_assoc (T.cap _ _), hzig, T.id_comp]

/-- **The mirror**: on `m` nested arcs at `q`, the cap–cup on the right ends of arcs `m - j - 1, m - j` equals the
one on their left ends. -/
theorem e_mirror_cupsG (C q m j : ℕ) (hj1 : 1 ≤ j) (hj : j < m) (hC : q ≤ C) :
    T.comp (T.e (C + 2 * m) (q + m + j)) (T.cupsG C q m) =
      T.comp (T.e (C + 2 * m) (q + m - j)) (T.cupsG C q m) := by
  induction j generalizing m with
  | zero => omega
  | succ j ih =>
    rcases j with _ | j
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      rw [show q + (m + 2) + (0 + 1) = q + m + 3 by omega, show q + (m + 2) - (0 + 1) = q + m + 1 by omega]
      show T.comp (T.e (C + 2 * m + 4) (q + m + 3))
          (T.comp (T.cup (C + 2 * m + 2) (q + m + 1)) (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m))) =
        T.comp (T.e (C + 2 * m + 4) (q + m + 1))
          (T.comp (T.cup (C + 2 * m + 2) (q + m + 1)) (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)))
      rw [← T.comp_assoc (T.cup _ (q + m + 1)), ← T.comp_assoc, ← T.comp_assoc (T.e _ (q + m + 1)),
        T.e_mirror_base (C + 2 * m) (q + m) (by omega)]
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [show q + (m + 1) - (j + 1 + 1) = (q + m - j - 2) + 1 by omega]
      show T.comp (T.e (C + 2 * m + 2) (q + (m + 1) + (j + 1 + 1)))
          (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) =
        T.comp (T.e (C + 2 * m + 2) (q + m - j - 2 + 1)) (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m))
      rw [← T.comp_assoc, ← T.comp_assoc, T.e_cup_farR (C + 2 * m) (q + m) _ (by omega),
        T.e_cup_farL (C + 2 * m) (q + m - j - 2) (q + m) (by omega) (by omega),
        show q + (m + 1) + (j + 1 + 1) - 2 = q + m + (j + 1) by omega,
        show q + m - j - 2 + 1 = q + m - (j + 1) by omega, T.comp_assoc, T.comp_assoc,
        ih m (by omega) (by omega)]

/-! ### Z1: a block slides from the right ends of the innermost arcs to their left ends -/

/-- **Z1.** The block on the right ends of the innermost `k` arcs equals the block on their left ends. -/
theorem fsh_cupsG_slide (C q m k : ℕ) (hk : k ≤ m) (hC : q ≤ C) (hΔ : ∀ i, i < C + 2 * m → Δ T.δ i ≠ 0) :
    T.comp (T.fsh (C + 2 * m) (q + m) k) (T.cupsG C q m) =
      T.comp (T.fsh (C + 2 * m) (q + m - k) k) (T.cupsG C q m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | k
    · rfl
    · have ih' := ih (by omega)
      rw [T.fsh_succ_rho_last (C + 2 * m) (q + m) (k + 1),
        T.fsh_succ_rho (C + 2 * m) (q + m - (k + 1 + 1)) (k + 1) (by omega) (fun i hi => hΔ i (by omega)),
        show q + m - (k + 1 + 1) + 1 = q + m - (k + 1) by omega,
        T.comp_sub_left, T.comp_sub_left, T.comp_smul_left, T.comp_smul_left, ih']
      congr 2
      have hRL : ∀ x : T.End (C + 2 * m), T.comp (x * T.fsh (C + 2 * m) (q + m) (k + 1)) (T.cupsG C q m) =
          T.comp (x * T.fsh (C + 2 * m) (q + m - (k + 1)) (k + 1)) (T.cupsG C q m) := by
        intro x; rw [T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc, ih']
      have hE : ∀ x : T.End (C + 2 * m), T.comp (x * T.e (C + 2 * m) (q + m + (k + 1))) (T.cupsG C q m) =
          T.comp (x * T.e (C + 2 * m) (q + m - (k + 1))) (T.cupsG C q m) := by
        intro x
        rw [T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc,
          T.e_mirror_cupsG C q m (k + 1) (by omega) (by omega) hC]
      have c1 : T.e (C + 2 * m) (q + m + (k + 1)) * T.fsh (C + 2 * m) (q + m - (k + 1)) (k + 1) =
          T.fsh (C + 2 * m) (q + m - (k + 1)) (k + 1) * T.e (C + 2 * m) (q + m + (k + 1)) :=
        (T.fsh_comm_e (C + 2 * m) (q + m - (k + 1)) (k + 1) (q + m + (k + 1)) (by omega) (by omega)).symm
      have c2 : T.fsh (C + 2 * m) (q + m) (k + 1) * T.fsh (C + 2 * m) (q + m - (k + 1)) (k + 1) =
          T.fsh (C + 2 * m) (q + m - (k + 1)) (k + 1) * T.fsh (C + 2 * m) (q + m) (k + 1) :=
        (T.fsh_comm_fsh (C + 2 * m) (q + m - (k + 1)) (k + 1) (q + m) (k + 1) (by omega) (by omega)).symm
      have c3 : T.e (C + 2 * m) (q + m - (k + 1)) * T.fsh (C + 2 * m) (q + m) (k + 1) =
          T.fsh (C + 2 * m) (q + m) (k + 1) * T.e (C + 2 * m) (q + m - (k + 1)) :=
        T.e_comm_fsh (C + 2 * m) (q + m - (k + 1)) (q + m) (k + 1) (by omega) (by omega)
      rw [hRL, mul_assoc, c1, ← mul_assoc, hE, c2, mul_assoc _ (T.fsh _ (q + m) _), ← c3, ← mul_assoc, hRL]

/-! ### The vertex with no `n`-arcs -/

/-- A box on the first strands passes nested cups to its right. -/
theorem f_cupsG (C q m a : ℕ) (ha : a ≤ q) (hq : q ≤ C) :
    T.comp (T.f (C + 2 * m) a) (T.cupsG C q m) = T.comp (T.cupsG C q m) (T.f C a) := by
  induction m with
  | zero => show T.comp (T.f C a) (T.id C) = T.comp (T.id C) (T.f C a); rw [T.comp_id, T.id_comp]
  | succ m ih =>
    show T.comp (T.f (C + 2 * m + 2) a) (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) =
      T.comp (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) (T.f C a)
    rw [← T.comp_assoc, T.f_cup (C + 2 * m) (q + m) a (by omega) (by omega), T.comp_assoc, ih, T.comp_assoc]

/-- **`V_n0`**: the vertex with no `n`-arcs is the `a + m` box on the nested cups. -/
theorem PV_n0 (C a m : ℕ) (ha : a ≤ C) (hΔ : ∀ i, i < C + 2 * m → Δ T.δ i ≠ 0) :
    T.PV C a m (a + m) m a = T.comp (T.f (C + 2 * m) (a + m)) (T.cupsG C a m) := by
  unfold PV
  rw [← T.f_cupsG C a m a le_rfl ha, ← T.comp_assoc, ← T.mul_def, ff, mul_assoc,
    ← T.f_comm_fsh (C + 2 * m) a (a + m) m (by omega) (by omega), ← mul_assoc,
    (JW.absorb (T.tl (C + 2 * m)) (m := a) (n := a + m) (by omega) (by show a + m ≤ C + 2 * m; omega)
      (fun i hi => hΔ i (by omega))).1,
    T.mul_def, T.comp_assoc, T.fsh_cupsG_slide C a m m le_rfl ha hΔ, Nat.add_sub_cancel, ← T.comp_assoc,
    ← T.mul_def, (T.f_mul_fsh (C + 2 * m) a m (a + m) le_rfl (by omega) (fun i hi => hΔ i (by omega))).1]

/-! ### Z2: caps straighten the outermost arcs against the input strands -/

/-- One cap on the right end of the outermost arc and the next input strand straightens that arc. -/
theorem cap_cupsG_outer (C a n : ℕ) (ha : a + 1 ≤ C) :
    T.comp (T.cap (C + 2 * n) (a + 2 * n + 1)) (T.cupsG C a (n + 1)) = T.cupsG C (a + 1) n := by
  induction n with
  | zero =>
    obtain ⟨C, rfl⟩ : ∃ C', C = C' + 1 := ⟨C - 1, by omega⟩
    show T.comp (T.cap (C + 1) (a + 1)) (T.comp (T.cup (C + 1) a) (T.id (C + 1))) = T.id (C + 1)
    rw [T.comp_id]; exact T.zag C a (by omega)
  | succ n ih =>
    show T.comp (T.cap (C + 2 * n + 2) (a + 2 * (n + 1) + 1))
        (T.comp (T.cup (C + 2 * n + 2) (a + (n + 1))) (T.cupsG C a (n + 1))) =
      T.comp (T.cup (C + 2 * n) (a + 1 + n)) (T.cupsG C (a + 1) n)
    have hcc := T.cap_cup (C + 2 * n) (a + (n + 1)) n (by omega)
    rw [show a + (n + 1) + 2 + n = a + 2 * (n + 1) + 1 by omega,
      show a + (n + 1) + n = a + 2 * n + 1 by omega] at hcc
    rw [← T.comp_assoc, hcc, T.comp_assoc, ih, show a + (n + 1) = a + 1 + n by omega]

/-- **Z2.** `m` nested caps on the right ends of the outermost `m` of `p + m` nested arcs and the next `m` input
strands straighten those arcs, leaving `p` arcs at `a + m`. -/
theorem capsG_cupsG (C a p m : ℕ) (h : a + m ≤ C) :
    T.comp (T.capsG (C + 2 * p) (a + 2 * p + m) m)
        (T.comp (T.eqH (by omega : C + 2 * (p + m) = C + 2 * p + 2 * m)) (T.cupsG C a (p + m))) =
      T.cupsG C (a + m) p := by
  induction m generalizing a with
  | zero =>
    show T.comp (T.id (C + 2 * p)) (T.comp (T.eqH (rfl : C + 2 * p = C + 2 * p)) (T.cupsG C a p)) = T.cupsG C a p
    rw [T.eqH_self, T.id_comp, T.id_comp]
  | succ m ih =>
    show T.comp (T.comp (T.capsG (C + 2 * p) (a + 2 * p + (m + 1)) m)
          (T.cap (C + 2 * p + 2 * m) (a + 2 * p + (m + 1) + m)))
        (T.comp (T.eqH (by omega : C + 2 * (p + m) + 2 = C + 2 * p + 2 * m + 2))
          (T.cupsG C a (p + m + 1) : T.Hom C (C + 2 * (p + m) + 2))) =
      T.cupsG C (a + (m + 1)) p
    rw [T.comp_assoc, ← T.comp_assoc (T.cap _ _) (T.eqH _), T.cap_eqH, T.comp_assoc,
      show a + 2 * p + (m + 1) + m = a + 2 * (p + m) + 1 by omega, T.cap_cupsG_outer C a (p + m) (by omega),
      show a + 2 * p + (m + 1) = a + 1 + 2 * p + m by omega, ih (a + 1) (by omega),
      show a + 1 + m = a + (m + 1) by omega]

/-! ### The partial closure of an `n = 0` vertex round its right side -/

/-- **`cap_PV_cup_n0`.** A cup on input strands `a, a + 1` of the `n = 0` vertex, closed by a cap on the right end
of its outermost arc, vanishes (the strand turns back into the `a + m` box). -/
theorem cap_PV_cup_n0 (D a m : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ m) (hD : a ≤ D + 1) (hδ : T.δ ≠ 0)
    (hΔ : ∀ i, i < D + 2 * m + 2 → Δ T.δ i ≠ 0) :
    T.comp (T.cap (D + 2 * m) (a + 2 * m - 1))
      (T.comp (T.eqH (by omega : D + 2 + 2 * m = D + 2 * m + 2))
        (T.comp (T.PV (D + 2) a m (a + m) m a) (T.cup D (a - 1)))) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [T.PV_n0 (D + 2) (a + 1) (m + 1) (by omega) (fun i hi => hΔ i (by omega)),
    show a + 1 + 2 * (m + 1) - 1 = a + 2 * m + 2 by omega, show a + 1 + (m + 1) = a + m + 2 by omega,
    show a + 1 - 1 = a by omega]
  show T.comp (T.cap (D + 2 * m + 2) (a + 2 * m + 2))
      (T.comp (T.eqH (by omega : D + 2 + 2 * m + 2 = D + 2 * m + 2 + 2))
        (T.comp (T.comp (T.f (D + 2 + 2 * m + 2) (a + m + 2)) (T.cupsG (D + 2) (a + 1) (m + 1))) (T.cup D a))) = 0
  have hco := T.cap_cupsG_outer (D + 2) (a + 1) m (by omega)
  rw [show a + 1 + 2 * m + 1 = a + 2 * m + 2 by omega, show a + 1 + 1 = a + 2 by omega] at hco
  rw [T.comp_assoc (T.f _ _), ← T.comp_assoc (T.eqH _), T.eqH_f, T.comp_assoc,
    ← T.comp_assoc (T.cap _ _) (T.f _ _), T.cap_f (D + 2 * m + 2) (a + 2 * m + 2) (a + m + 2) (by omega) (by omega),
    T.comp_assoc, ← T.comp_assoc (T.cap _ _) (T.eqH _), T.cap_eqH, T.comp_assoc, ← T.comp_assoc (T.cap _ _),
    hco, T.cupsG_cupL D a m a le_rfl (by omega), ← T.comp_assoc (T.eqH _) (T.eqH _), T.eqH_comp_eqH, T.eqH_self,
    T.id_comp, ← T.comp_assoc,
    T.f_cup_eq_zero (D + 2 * m) a (a + m + 2) hδ (by omega) (by omega) (by omega) (fun i hi => hΔ i (by omega)),
    T.zero_comp]

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's standard axioms (or a subset).
#print axioms JonesRec.TLC.TLCat.e_mirror_cupsG
#print axioms JonesRec.TLC.TLCat.fsh_cupsG_slide
#print axioms JonesRec.TLC.TLCat.PV_n0
#print axioms JonesRec.TLC.TLCat.capsG_cupsG
#print axioms JonesRec.TLC.TLCat.cap_PV_cup_n0
#print axioms JonesRec.TLC.TLCat.fsh_succ_rho_last
