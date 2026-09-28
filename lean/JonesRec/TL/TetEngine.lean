import JonesRec.TL.Theta
import JonesRec.Engine.SixJTable
import JonesRec.TL.TetCert

/-!
# The engine's tetrahedron as a clean `rf`-sum; its base case and the Lemma-2 coefficient dictionary

Engine side of the tetrahedral-net programme (plan §5, items E1, E2, E6, E7).

* `QSeries.tetK`, `QSeries.tetP`, `QSeries.tetZ` (defined in `TetCert.lean`, reused here): Kauffman–Lins'
  tetrahedron written over the reciprocal factorials `rf` of `QSeries.Basic`
  (`rf m = 0` for `m < 0`), summed over `k ∈ [0, b1 + b2 + b3]` with no bounds to track: the vanishing of `rf` does
  the bookkeeping. The six edges are the `rf`-slots `a_i + a_j - b_k`, where `b_k` is the `b` paired with the pair
  `{i, j}`: `{12, 34} ↔ b1`, `{13, 24} ↔ b2`, `{23, 14} ↔ b3`.
* `tet_eq_tetZ` (E1): `Engine.tet A a b e c d f = tetZ (A²) P Q R S B2 B0 B1` with the engine's
  `ai = [P, Q, R, S]`, `bj = [B0, B1, B2]`. **Note the order of the `b`'s**: `B2 = (a+b+c+d)/2` is the `b` paired
  with `{P, Q}` (common edge `e`) and `{R, S}` (common edge `f`), so it goes first.
* `tetZ_swap_a12`, `tetZ_swap_a23`, `tetZ_swap_a34` (E2): transpositions of the `a`'s, which act on the pairing and
  hence permute the `b`'s. They generate the full `S₄` symmetry of the formula.
* `engine_base` (E6): at two vanishing colours of the inner face the tetrahedron is a theta net.
* `lam2_engine` (E7): `-rho (x+1) λ(i,j) λ(i',j') = [i+1][i'+1] / ([x+2][x+1])`, with
  `λ(i, j) = (-1)^j Δ i / Δ (i + j)` written out (so no name is shared with `TetNet.lam`).
-/

namespace JonesRec
namespace TLC

open QSeries

variable {K : Type*} [Field K]

/-! ### E2: the manifest symmetry -/

theorem tetZ_swap_a12 (v : K) (a1 a2 a3 a4 b1 b2 b3 : ℤ) :
    tetZ v a2 a1 a3 a4 b1 b3 b2 = tetZ v a1 a2 a3 a4 b1 b2 b3 := by
  unfold tetZ
  congr 1
  · unfold tetP; ring_nf
  · rw [show b1 + b3 + b2 = b1 + b2 + b3 by ring]
    exact Finset.sum_congr rfl fun k _ => by unfold tetK; ring

theorem tetZ_swap_a23 (v : K) (a1 a2 a3 a4 b1 b2 b3 : ℤ) :
    tetZ v a1 a3 a2 a4 b2 b1 b3 = tetZ v a1 a2 a3 a4 b1 b2 b3 := by
  unfold tetZ
  congr 1
  · unfold tetP; ring_nf
  · rw [show b2 + b1 + b3 = b1 + b2 + b3 by ring]
    exact Finset.sum_congr rfl fun k _ => by unfold tetK; ring

theorem tetZ_swap_a34 (v : K) (a1 a2 a3 a4 b1 b2 b3 : ℤ) :
    tetZ v a1 a2 a4 a3 b1 b3 b2 = tetZ v a1 a2 a3 a4 b1 b2 b3 := by
  unfold tetZ
  congr 1
  · unfold tetP; ring_nf
  · rw [show b1 + b3 + b2 = b1 + b2 + b3 by ring]
    exact Finset.sum_congr rfl fun k _ => by unfold tetK; ring

/-- The double transposition `(13)(24)` fixes every pairing, hence every `b`. -/
theorem tetZ_swap_pairs (v : K) (a1 a2 a3 a4 b1 b2 b3 : ℤ) :
    tetZ v a3 a4 a1 a2 b1 b2 b3 = tetZ v a1 a2 a3 a4 b1 b2 b3 := by
  unfold tetZ
  congr 1
  · unfold tetP; ring_nf
  · exact Finset.sum_congr rfl fun k _ => by unfold tetK; ring
/-! ### E7: the Lemma-2 coefficient in the engine's variable -/

/-- **The coefficient dictionary**: `-rho (x + 1) λ(i, j) λ(i', j') = [i+1][i'+1] / ([x+2][x+1])` for
`i + j = i' + j' = x`, with `λ(i, j) = (-1)^j Δ i / Δ (i + j)` (definitionally `TetNet.lam`). -/
theorem lam2_engine (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {δ : K}
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (x i j i' j' : ℕ) (hij : i + j = x) (hij' : i' + j' = x)
    (hΔ : ∀ k, k ≤ x + 1 → JW.Δ δ k ≠ 0) :
    -rho δ (x + 1) * ((-1) ^ j * JW.Δ δ i / JW.Δ δ (i + j)) * ((-1) ^ j' * JW.Δ δ i' / JW.Δ δ (i' + j')) =
      Engine.qint A (i + 1) * Engine.qint A (i' + 1) / (Engine.qint A (x + 2) * Engine.qint A (x + 1)) := by
  have h1 := hΔ x (by omega)
  have h2 := hΔ (x + 1) le_rfl
  rw [rho_succ, hij, hij']
  simp only [Δ_eq_loop' A hA h4 hδ, Engine.loop] at h1 h2 ⊢
  have q1 : Engine.qint A (x + 1) ≠ 0 := fun h0 => h1 (by rw [h0, mul_zero])
  have q2 : Engine.qint A (x + 2) ≠ 0 := fun h0 => h2 (by rw [h0, mul_zero])
  have hs : ∀ n : ℕ, ((-1 : K) ^ n) ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  have e1 : (-1 : K) ^ (x + 1) = -(-1) ^ x := by rw [pow_succ]; ring
  have e2 : ((-1 : K) ^ j * (-1) ^ i) * ((-1) ^ j' * (-1) ^ i') = (-1) ^ x * (-1) ^ x := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, show j + i + (j' + i') = x + x by omega]
  rw [show x + 1 + 1 = x + 2 by omega, e1]
  field_simp
  linear_combination (Engine.qint A (i + 1) * Engine.qint A (i' + 1)) * e2
/-! ### E1: the engine's tetrahedron is `tetZ` -/

theorem tetK_eq_zero (v : K) {a1 a2 a3 a4 b1 b2 b3 k : ℤ}
    (h : k < a1 ∨ k < a2 ∨ k < a3 ∨ k < a4 ∨ b1 < k ∨ b2 < k ∨ b3 < k) : tetK v a1 a2 a3 a4 b1 b2 b3 k = 0 := by
  unfold tetK
  rcases h with h | h | h | h | h | h | h
  · rw [rf_of_neg v (show k - a1 < 0 by omega)]; ring
  · rw [rf_of_neg v (show k - a2 < 0 by omega)]; ring
  · rw [rf_of_neg v (show k - a3 < 0 by omega)]; ring
  · rw [rf_of_neg v (show k - a4 < 0 by omega)]; ring
  · rw [rf_of_neg v (show b1 - k < 0 by omega)]; ring
  · rw [rf_of_neg v (show b2 - k < 0 by omega)]; ring
  · rw [rf_of_neg v (show b3 - k < 0 by omega)]; ring

theorem tet_qfac_sub_nat (A : K) {x y : ℕ} (h : y ≤ x) :
    qfac (A ^ 2) ((x : ℤ) - (y : ℤ)).toNat = Engine.qfact A (x - y) := by
  rw [show ((x : ℤ) - (y : ℤ)).toNat = x - y by omega, Table.engine_qfact_eq_sq]

theorem tet_rf_sub_nat (A : K) {x y : ℕ} (h : y ≤ x) :
    rf (A ^ 2) ((x : ℤ) - (y : ℤ)) = (Engine.qfact A (x - y))⁻¹ :=
  Table.rf_sub_nat A h

theorem tet_rf_eq_nat (A : K) {z : ℤ} {n : ℕ} (h : z = n) : rf (A ^ 2) z = (Engine.qfact A n)⁻¹ := by
  rw [h, rf_of_nonneg _ (by omega), Int.toNat_natCast, Table.engine_qfact_eq_sq]

set_option maxHeartbeats 2000000 in
/-- **E1**: the engine's tetrahedron as the clean `rf`-sum. The engine's `ai = [P, Q, R, S]` go in order; its
`bj = [B0, B1, B2]` go in the order `(B2, B0, B1)` dictated by the pairing of `tetP`. -/
theorem tet_eq_tetZ (A : K) (a b e c d f : ℕ) (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true)
    (h3 : Engine.adm a b f = true) (h4 : Engine.adm c d f = true) :
    Engine.tet A a b e c d f = tetZ (A ^ 2) (((a + d + e) / 2 : ℕ) : ℤ) (((b + c + e) / 2 : ℕ) : ℤ)
      (((a + b + f) / 2 : ℕ) : ℤ) (((c + d + f) / 2 : ℕ) : ℤ) (((a + b + c + d) / 2 : ℕ) : ℤ)
      (((b + d + e + f) / 2 : ℕ) : ℤ) (((a + c + e + f) / 2 : ℕ) : ℤ) := by
  rw [Engine.adm_iff] at h1 h2 h3 h4
  simp only [Engine.tet, List.map, List.prod_cons, List.prod_nil, List.foldl]
  generalize hP : (a + d + e) / 2 = P
  generalize hQ : (b + c + e) / 2 = Q
  generalize hR : (a + b + f) / 2 = R
  generalize hS : (c + d + f) / 2 = S
  generalize hB0 : (b + d + e + f) / 2 = B0
  generalize hB1 : (a + c + e + f) / 2 = B1
  generalize hB2 : (a + b + c + d) / 2 = B2
  have eP : 2 * P = a + d + e := by omega
  have eQ : 2 * Q = b + c + e := by omega
  have eR : 2 * R = a + b + f := by omega
  have eS : 2 * S = c + d + f := by omega
  have eB0 : 2 * B0 = b + d + e + f := by omega
  have eB1 : 2 * B1 = a + c + e + f := by omega
  have eB2 : 2 * B2 = a + b + c + d := by omega
  clear hP hQ hR hS hB0 hB1 hB2
  set mI := max (max (max (max 0 P) Q) R) S with hmI
  set MI := min (min (min B2 B0) B1) B2 with hMI
  clear_value mI MI
  have hm1 : P ≤ mI := by omega
  have hm2 : Q ≤ mI := by omega
  have hm3 : R ≤ mI := by omega
  have hm4 : S ≤ mI := by omega
  have hmOr : mI = P ∨ mI = Q ∨ mI = R ∨ mI = S := by omega
  have hM1 : MI ≤ B0 := by omega
  have hM2 : MI ≤ B1 := by omega
  have hM3 : MI ≤ B2 := by omega
  have hMOr : MI = B0 ∨ MI = B1 ∨ MI = B2 := by omega
  clear hmI hMI
  have hsum : ∑ k ∈ Finset.range (((B2 : ℤ) + B0 + B1).toNat + 1),
      tetK (A ^ 2) (P : ℤ) Q R S B2 B0 B1 (k : ℤ) =
      ∑ t ∈ Finset.range (MI + 1 - mI), tetK (A ^ 2) (P : ℤ) Q R S B2 B0 B1 ((mI + t : ℕ) : ℤ) := by
    rw [← Finset.sum_Ico_eq_sum_range (fun k : ℕ => tetK (A ^ 2) (P : ℤ) Q R S B2 B0 B1 (k : ℤ))]
    symm
    apply Finset.sum_subset
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k _ hk
      rw [Finset.mem_Ico] at hk
      apply tetK_eq_zero; omega
  have hL : ∀ (g : ℕ → K) (N : ℕ), ((List.range N).map g).sum = ∑ t ∈ Finset.range N, g t := fun _ _ => rfl
  unfold tetZ
  rw [hsum, hL]
  congr 1
  · unfold tetP
    simp (disch := omega) only [tet_qfac_sub_nat A]
    rw [tet_rf_eq_nat A (show (P : ℤ) + Q - B2 = (e : ℕ) by omega),
      tet_rf_eq_nat A (show (R : ℤ) + S - B2 = (f : ℕ) by omega),
      tet_rf_eq_nat A (show (P : ℤ) + R - B0 = (a : ℕ) by omega),
      tet_rf_eq_nat A (show (Q : ℤ) + S - B0 = (c : ℕ) by omega),
      tet_rf_eq_nat A (show (Q : ℤ) + R - B1 = (b : ℕ) by omega),
      tet_rf_eq_nat A (show (P : ℤ) + S - B1 = (d : ℕ) by omega)]
    ring
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    unfold tetK
    rw [zpow_natCast, show (((mI + t : ℕ) : ℤ) + 1).toNat = mI + t + 1 by omega, Table.engine_qfact_eq_sq]
    simp (disch := omega) only [tet_rf_sub_nat A]
    ring
/-! ### E6: the base of the recursion -/

private theorem half_eq {x P : ℕ} (h : x % 2 = 0) (hP : x / 2 = P) : 2 * P = x := by omega

private theorem half_eq2 {x y s t P : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 0) (hs : s + 2 * t = x + y) (hP : s / 2 = P) :
    2 * P = s := by omega

private theorem half_sub_eq {x y P : ℕ} (h : (x + y) % 2 = 0) (hy : y ≤ x) (hP : (x - y) / 2 = P) : 2 * P + y = x := by
  omega

private theorem qfact_zero' (A : K) : Engine.qfact A 0 = 1 := rfl

set_option maxHeartbeats 2000000 in
/-- **A tetrahedron with two vanishing corner colours on the face `(a, d, f)` is a theta net.** The corner colours
are `m1 = (a + d - e)/2`, `n2 = (a + f - b)/2`, `m3 = (d + f - c)/2`; when two vanish, the Kauffman–Lins sum has the
single term `k = (b + c + e)/2`. -/
theorem tet_base_core (A : K) (a b e c d f L : ℕ) (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true)
    (h3 : Engine.adm a b f = true) (h4 : Engine.adm c d f = true)
    (hz : (a + d = e ∧ d + f = c) ∨ (a + f = b ∧ d + f = c) ∨ (a + d = e ∧ a + f = b))
    (hq : ∀ j, 1 ≤ j → j ≤ L → Engine.qint A j ≠ 0)
    (hL : a ≤ L ∧ b ≤ L ∧ c ≤ L ∧ d ≤ L ∧ e ≤ L ∧ f ≤ L) :
    Engine.tet A a b e c d f = Engine.theta A b c e := by
  have hF : ∀ k, k ≤ L → Engine.qfact A k ≠ 0 := qfact_ne_zero_of A hq
  rw [Engine.adm_iff] at h1 h2 h3 h4
  simp only [Engine.tet, Engine.theta, List.map, List.prod_cons, List.prod_nil, List.foldl]
  generalize hP : (a + d + e) / 2 = P
  generalize hQ : (b + c + e) / 2 = Q
  generalize hR : (a + b + f) / 2 = R
  generalize hS : (c + d + f) / 2 = S
  generalize hB0 : (b + d + e + f) / 2 = B0
  generalize hB1 : (a + c + e + f) / 2 = B1
  generalize hB2 : (a + b + c + d) / 2 = B2
  generalize hmm : (b + c - e) / 2 = mm
  generalize hnn : (c + e - b) / 2 = nn
  generalize hqq : (b + e - c) / 2 = qq
  obtain ⟨p1, t1, t2, t3⟩ := h1
  obtain ⟨p2, t4, t5, t6⟩ := h2
  obtain ⟨p3, t7, t8, t9⟩ := h3
  obtain ⟨p4, t10, t11, t12⟩ := h4
  have eP : 2 * P = a + d + e := half_eq p1 hP
  have eQ : 2 * Q = b + c + e := half_eq p2 hQ
  have eR : 2 * R = a + b + f := half_eq p3 hR
  have eS : 2 * S = c + d + f := half_eq p4 hS
  have eB0 : 2 * B0 = b + d + e + f := half_eq2 p2 p4 (t := c) (by ring) hB0
  have eB1 : 2 * B1 = a + c + e + f := half_eq2 p1 p4 (t := d) (by ring) hB1
  have eB2 : 2 * B2 = a + b + c + d := half_eq2 p1 p2 (t := e) (by ring) hB2
  have emm : 2 * mm + e = b + c := half_sub_eq p2 t6 hmm
  have enn : 2 * nn + b = c + e := half_sub_eq (by rw [show c + e + b = b + c + e by ring]; exact p2) t4 hnn
  have eqq : 2 * qq + c = b + e := half_sub_eq (by rw [show b + e + c = b + c + e by ring]; exact p2) t5 hqq
  clear hP hQ hR hS hB0 hB1 hB2 hmm hnn hqq p1 p2 p3 p4
  set mI := max (max (max (max 0 P) Q) R) S with hmI
  set MI := min (min (min B2 B0) B1) B2 with hMI
  clear_value mI MI
  have hm1 : P ≤ mI := by omega
  have hm2 : Q ≤ mI := by omega
  have hm3 : R ≤ mI := by omega
  have hm4 : S ≤ mI := by omega
  have hmOr : mI = P ∨ mI = Q ∨ mI = R ∨ mI = S := by omega
  have hM1 : MI ≤ B0 := by omega
  have hM2 : MI ≤ B1 := by omega
  have hM3 : MI ≤ B2 := by omega
  have hMOr : MI = B0 ∨ MI = B1 ∨ MI = B2 := by omega
  clear hmI hMI
  have hmQ : mI = Q := by
    clear hF hq hL
    rcases hz with ⟨z1, z2⟩ | ⟨z1, z2⟩ | ⟨z1, z2⟩
    · omega
    · omega
    · omega
  have hMQ : MI = Q := by
    clear hF hq hL
    rcases hz with ⟨z1, z2⟩ | ⟨z1, z2⟩ | ⟨z1, z2⟩
    · omega
    · omega
    · omega
  rw [hmQ, hMQ, show Q + 1 - Q = 1 by omega]
  simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show mm + nn + qq = Q by omega, show mm + nn = c by omega, show nn + qq = e by omega,
    show mm + qq = b by omega]
  have Fa := hF a hL.1
  have Fb := hF b hL.2.1
  have Fc := hF c hL.2.2.1
  have Fd := hF d hL.2.2.2.1
  have Fe := hF e hL.2.2.2.2.1
  have Ff := hF f hL.2.2.2.2.2
  have Fm := hF mm (by omega)
  have Fn := hF nn (by omega)
  have Fq := hF qq (by omega)
  rcases hz with ⟨z1, z2⟩ | ⟨z1, z2⟩ | ⟨z1, z2⟩
  · rw [show B0 = Q by omega, show B2 = Q by omega, Nat.sub_self, qfact_zero',
      show Q - P = mm by omega, show Q - R = d by omega, show Q - S = qq by omega,
      show B1 - P = f by omega, show B1 - R = nn by omega, show B1 - S = a by omega]
    have FB := hF (B1 - Q) (by omega)
    field_simp
  · rw [show B0 = Q by omega, show B1 = Q by omega, Nat.sub_self, qfact_zero',
      show Q - P = f by omega, show Q - R = nn by omega, show Q - S = qq by omega,
      show B2 - P = mm by omega, show B2 - R = d by omega, show B2 - S = a by omega]
    have FB := hF (B2 - Q) (by omega)
    field_simp
  · rw [show B2 = Q by omega, show B1 = Q by omega, Nat.sub_self, qfact_zero',
      show Q - P = mm by omega, show Q - R = nn by omega, show Q - S = a by omega,
      show B0 - P = f by omega, show B0 - R = d by omega, show B0 - S = qq by omega]
    have FB := hF (B0 - Q) (by omega)
    field_simp

/-- **E6, the base of the recursion** in the colours of the net: when two of the inner-face colours `m1, n2, m3`
vanish, `Tet = θ(b, c, e)`. The nonvanishing needed is `[j] ≠ 0` up to the largest edge. -/
theorem engine_base (A : K) (m1 n1 p1 m2 n2 p2 m3 n3 p3 m4 n4 p4 : ℕ)
    (ha : p1 + m1 = n2 + p2) (hd : n1 + m1 = n3 + m3) (he : n1 + p1 = n4 + p4)
    (hb : p2 + m2 = p4 + m4) (hc : n3 + p3 = n4 + m4) (hf : n2 + m2 = p3 + m3)
    (hz : m1 = 0 ∧ m3 = 0 ∨ n2 = 0 ∧ m3 = 0 ∨ m1 = 0 ∧ n2 = 0)
    (hq : ∀ j, 1 ≤ j → j ≤ max (max (max (p1 + m1) (n1 + m1)) (max (p2 + m2) (n3 + p3)))
      (max (n2 + m2) (n4 + p4)) → Engine.qint A j ≠ 0) :
    Engine.tet A (p1 + m1) (p2 + m2) (n4 + p4) (n3 + p3) (n1 + m1) (n2 + m2) =
      Engine.theta A (m4 + p4) (m4 + n4) (n4 + p4) := by
  rw [tet_base_core A _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ hq ?_]
  · rw [show p2 + m2 = m4 + p4 by omega, show n3 + p3 = m4 + n4 by omega]
  all_goals first
    | (simp only [Engine.adm_iff]; omega)
    | omega

end TLC
end JonesRec

#print axioms JonesRec.TLC.tet_eq_tetZ
#print axioms JonesRec.TLC.tetZ_swap_a12
#print axioms JonesRec.TLC.tetZ_swap_a23
#print axioms JonesRec.TLC.tetZ_swap_a34
#print axioms JonesRec.TLC.tetZ_swap_pairs
#print axioms JonesRec.TLC.tet_base_core
#print axioms JonesRec.TLC.engine_base
#print axioms JonesRec.TLC.lam2_engine
