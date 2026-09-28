import JonesRec.QSeries.Racah
import JonesRec.Engine.Algorithm

/-!
# The engine's 6j table as Racah's sum

`Engine.sixjDirect A n j` is the table `U[c, e] = recouple A n n c n j e` over the channels `c, e ∈ channels n j`.
This file connects it to the q-series of `QSeries/Racah.lean`:

* `channels_eq`: the channels are `2 (amin + r)`, `r < dimc`, with `amin = |n - p|`, `p = (n + j) / 2`;
* `tet_eq`, `recouple_eq`: the engine's tetrahedron is `h(a) h(b) · Ez · S(a, b)` (its bounded sum over
  `qfact⁻¹` is Racah's sum in reciprocal-factorial form), and the table entry is that times `Δ_e / (θ θ)`;
* `entry_eq`: so `U[i, k] = fA(aᵢ) · gB(bₖ) · S(aᵢ, bₖ)` with the two prefactors separated;
* the closed forms of `θ(n, n, 2b)`, `θ(n, j, 2b)`, and the Casimir eigenvalue as `racX`.

Everything here is bookkeeping between two presentations of the same numbers; the mathematics is in `Racah.lean`.
-/

namespace JonesRec

namespace Engine

/-- `p = (n + j) / 2`. -/
def pOf (n j : ℕ) : ℕ := (n + j) / 2

/-- The first admissible `a`: `|n - p|`. -/
def amin (n j : ℕ) : ℕ := max (n - pOf n j) (pOf n j - n)

/-- The number of channels: `min n p + 1 - |n - p|`. -/
def dimc (n j : ℕ) : ℕ := min n (pOf n j) + 1 - amin n j

theorem adm_iff (c n j : ℕ) :
    adm c n j = true ↔ (c + n + j) % 2 = 0 ∧ c ≤ n + j ∧ n ≤ c + j ∧ j ≤ c + n := by
  simp [adm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- **The channels are `2 (amin + r)` for `r < dimc`**, when `n + j` is even. -/
theorem channels_eq (n j : ℕ) (hj : (n + j) % 2 = 0) :
    channels n j = (List.range (dimc n j)).map (fun r => 2 * (amin n j + r)) := by
  have hp : 2 * pOf n j = n + j := by unfold pOf; omega
  apply List.Subset.antisymm_of_sortedLT
  · intro c hc
    simp only [channels, List.mem_filter, List.mem_map, List.mem_range] at hc
    obtain ⟨⟨a, ha, rfl⟩, hadm⟩ := hc
    rw [adm_iff] at hadm
    simp only [List.mem_map, List.mem_range]
    refine ⟨a - amin n j, ?_, ?_⟩ <;> unfold dimc amin pOf at * <;> omega
  · intro c hc
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨r, hr, rfl⟩ := hc
    simp only [channels, List.mem_filter, List.mem_map, List.mem_range]
    refine ⟨⟨amin n j + r, ?_, rfl⟩, ?_⟩
    · unfold dimc amin pOf at *; omega
    · rw [adm_iff]; unfold dimc amin pOf at *; omega
  · unfold channels
    refine List.Pairwise.sortedLT ?_
    refine List.Pairwise.sublist List.filter_sublist ?_
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp (fun h => by omega)
  · refine List.Pairwise.sortedLT ?_
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp (fun h => by omega)

theorem dim_eq (n j : ℕ) (hj : (n + j) % 2 = 0) : dim n j = dimc n j := by
  unfold dim; rw [channels_eq n j hj, List.length_map, List.length_range]

theorem channels_get (n j : ℕ) (hj : (n + j) % 2 = 0) (i : Fin (dim n j)) :
    (channels n j).get i = 2 * (amin n j + i.val) := by
  have h := channels_eq n j hj
  rw [List.get_eq_getElem]
  simp only [h, List.getElem_map, List.getElem_range]


end Engine

namespace Table

open QSeries

variable {K : Type*} [Field K]

/-- `θ(n, n, 2b) = (-1)^{n+b} [n+b+1]! [n-b]! [b]!² / ([n]!² [2b]!)`. -/
theorem theta_nn (A : K) {n b : ℕ} (hb : b ≤ n) :
    Engine.theta A n n (2 * b) = (-1) ^ (n + b) * Engine.qfact A (n + b + 1) * Engine.qfact A (n - b)
      * Engine.qfact A b * Engine.qfact A b / (Engine.qfact A n * Engine.qfact A (2 * b) * Engine.qfact A n) := by
  simp only [Engine.theta, show (n + n - 2 * b) / 2 = n - b by omega, show (n + 2 * b - n) / 2 = b by omega,
    show n - b + b = n by omega, show b + b = 2 * b by ring]

/-- `θ(n, j, 2b) = (-1)^{p+b} [p+b+1]! [p-b]! [p+b-n]! [n+b-p]! / ([j]! [2b]! [n]!)` with `n + j = 2p`. -/
theorem theta_nj (A : K) {n j p b : ℕ} (hp : n + j = 2 * p) (hb1 : n ≤ p + b) (hb2 : p ≤ n + b) (hb3 : b ≤ p) :
    Engine.theta A n j (2 * b) = (-1) ^ (p + b) * Engine.qfact A (p + b + 1) * Engine.qfact A (p - b)
      * Engine.qfact A (p + b - n) * Engine.qfact A (n + b - p)
      / (Engine.qfact A j * Engine.qfact A (2 * b) * Engine.qfact A n) := by
  simp only [Engine.theta, show (n + j - 2 * b) / 2 = p - b by omega, show (j + 2 * b - n) / 2 = p + b - n by omega,
    show (n + 2 * b - j) / 2 = n + b - p by omega, show p - b + (p + b - n) = j by omega,
    show j + (n + b - p) = p + b by omega, show p + b - n + (n + b - p) = 2 * b by omega,
    show p - b + (n + b - p) = n by omega]


theorem engine_qint_eq' (A : K) (m : ℕ) : Engine.qint A m = qn (A ^ 2) m := by
  unfold Engine.qint qn
  simp only [zpow_neg, zpow_natCast, zpow_ofNat]
  rw [← pow_mul]

theorem engine_qfact_eq_sq (A : K) (m : ℕ) : Engine.qfact A m = qfac (A ^ 2) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Engine.qfact, qfac_succ, ih, engine_qint_eq']; push_cast; rfl

theorem engine_loop_eq (A : K) (m : ℕ) : Engine.loop A m = (-1) ^ m * qn (A ^ 2) (m + 1) := by
  unfold Engine.loop; rw [engine_qint_eq']; push_cast; rfl

/-- The Casimir eigenvalue of channel `2b` is `racX v (v^b)` with `v = A²`. -/
theorem engine_casimir_eq (A : K) (b : ℕ) :
    Engine.casimir A (2 * b) = A ^ 2 * ((A ^ 2) ^ b) ^ 2 + (A ^ 2 * ((A ^ 2) ^ b) ^ 2)⁻¹ := by
  unfold Engine.casimir
  rw [zpow_neg, zpow_natCast]
  congr 1 <;> ring


theorem rf_sub_nat (A : K) {k u : ℕ} (h : u ≤ k) : rf (A ^ 2) ((k : ℤ) - u) = (Engine.qfact A (k - u))⁻¹ := by
  rw [rf_of_nonneg _ (by omega), show ((k : ℤ) - u).toNat = k - u by omega, engine_qfact_eq_sq]

theorem rf_sub_nat' (A : K) {k w : ℕ} (h : k ≤ w) : rf (A ^ 2) ((w : ℤ) - k) = (Engine.qfact A (w - k))⁻¹ := by
  rw [rf_of_nonneg _ (by omega), show ((w : ℤ) - k).toNat = w - k by omega, engine_qfact_eq_sq]

/-- The prefactor `I = h(a) h(b)` with `h(x) = [x]!² [p+x-n]! [n+x-p]! [p-x]! [n-x]!` (truncated subtractions,
exact for admissible labels). -/
noncomputable def hpref (A : K) (n p x : ℕ) : K :=
  Engine.qfact A x * Engine.qfact A x * Engine.qfact A (p + x - n) * Engine.qfact A (n + x - p)
    * Engine.qfact A (p - x) * Engine.qfact A (n - x)

/-- `Ez = 1 / ([n]!³ [j]! [2a]! [2b]!)`. -/
noncomputable def ezpref (A : K) (n j a b : ℕ) : K :=
  (Engine.qfact A n)⁻¹ * (Engine.qfact A j)⁻¹ * (Engine.qfact A n)⁻¹ * (Engine.qfact A n)⁻¹
    * (Engine.qfact A (2 * a))⁻¹ * (Engine.qfact A (2 * b))⁻¹

/-- Racah's summand at an index inside the support is the engine's term. -/
theorem racF_eq_engine (A : K) {n p a b k : ℕ} (hk1 : n + a ≤ k) (hk2 : p + a ≤ k) (hk3 : p + b ≤ k) (hk4 : n + b ≤ k)
    (hk5 : k ≤ p + a + b) (hk6 : k ≤ n + a + b) (hk7 : k ≤ n + p) :
    racF (A ^ 2) n p a b k = (-1) ^ k * Engine.qfact A (k + 1) * (Engine.qfact A (k - (n + a)))⁻¹
      * (Engine.qfact A (k - (p + a)))⁻¹ * (Engine.qfact A (k - (p + b)))⁻¹ * (Engine.qfact A (k - (n + b)))⁻¹
      * (Engine.qfact A (p + a + b - k))⁻¹ * (Engine.qfact A (n + a + b - k))⁻¹ * (Engine.qfact A (n + p - k))⁻¹ := by
  unfold racF
  rw [engine_qfact_eq_sq,
    show (k : ℤ) - (n + a) = (k : ℤ) - ((n + a : ℕ) : ℤ) by push_cast; ring, rf_sub_nat A hk1,
    show (k : ℤ) - (p + a) = (k : ℤ) - ((p + a : ℕ) : ℤ) by push_cast; ring, rf_sub_nat A hk2,
    show (k : ℤ) - (p + b) = (k : ℤ) - ((p + b : ℕ) : ℤ) by push_cast; ring, rf_sub_nat A hk3,
    show (k : ℤ) - (n + b) = (k : ℤ) - ((n + b : ℕ) : ℤ) by push_cast; ring, rf_sub_nat A hk4,
    show (p : ℤ) + a + b - k = ((p + a + b : ℕ) : ℤ) - k by push_cast; ring, rf_sub_nat' A hk5,
    show (n : ℤ) + a + b - k = ((n + a + b : ℕ) : ℤ) - k by push_cast; ring, rf_sub_nat' A hk6,
    show (n : ℤ) + p - k = ((n + p : ℕ) : ℤ) - k by push_cast; ring, rf_sub_nat' A hk7]

/-- Outside the support Racah's summand vanishes. -/
theorem racF_eq_zero_of_lt (v : K) {n p a b k : ℕ}
    (h : k < n + a ∨ k < p + a ∨ k < p + b ∨ k < n + b ∨ p + a + b < k ∨ n + a + b < k ∨ n + p < k) :
    racF v n p a b k = 0 := by
  unfold racF
  rcases h with h | h | h | h | h | h | h
  · rw [rf_of_neg v (show (k : ℤ) - (n + a) < 0 by omega)]; ring
  · rw [rf_of_neg v (show (k : ℤ) - (p + a) < 0 by omega)]; ring
  · rw [rf_of_neg v (show (k : ℤ) - (p + b) < 0 by omega)]; ring
  · rw [rf_of_neg v (show (k : ℤ) - (n + b) < 0 by omega)]; ring
  · rw [rf_of_neg v (show (p : ℤ) + a + b - k < 0 by omega)]; ring
  · rw [rf_of_neg v (show (n : ℤ) + a + b - k < 0 by omega)]; ring
  · rw [rf_of_neg v (show (n : ℤ) + p - k < 0 by omega)]; ring

set_option maxHeartbeats 2000000 in
/-- **The engine's tetrahedron is Racah's sum times its prefactors**: for the table's labels and `n + j = 2p`,
`tet A n j (2a) n n (2b) = h(a) h(b) · Ez · S(a, b)`. -/
theorem tet_eq (A : K) {n j p a b : ℕ} (hp : n + j = 2 * p) :
    Engine.tet A n j (2 * a) n n (2 * b) = hpref A n p a * hpref A n p b * ezpref A n j a b * racS (A ^ 2) n p a b := by
  have e1 : (n + n + 2 * a) / 2 = n + a := by omega
  have e2 : (j + n + 2 * a) / 2 = p + a := by omega
  have e3 : (n + j + 2 * b) / 2 = p + b := by omega
  have e4 : (n + n + 2 * b) / 2 = n + b := by omega
  have e5 : (j + n + 2 * a + 2 * b) / 2 = p + a + b := by omega
  have e6 : (n + n + 2 * a + 2 * b) / 2 = n + a + b := by omega
  have e7 : (n + j + n + n) / 2 = n + p := by omega
  simp only [Engine.tet, e1, e2, e3, e4, e5, e6, e7, List.map, List.prod_cons, List.prod_nil, List.foldl]
  rw [show p + a + b - (n + a) = p + b - n by omega, show p + a + b - (p + a) = b by omega,
    show p + a + b - (p + b) = a by omega, show p + a + b - (n + b) = p + a - n by omega,
    show n + a + b - (n + a) = b by omega, show n + a + b - (p + a) = n + b - p by omega,
    show n + a + b - (p + b) = n + a - p by omega, show n + a + b - (n + b) = a by omega,
    show n + p - (n + a) = p - a by omega, show n + p - (p + a) = n - a by omega,
    show n + p - (p + b) = n - b by omega, show n + p - (n + b) = p - b by omega]
  set mI := max (max (max (max 0 (n + a)) (p + a)) (p + b)) (n + b) with hmI
  set MI := min (min (min (n + p) (p + a + b)) (n + a + b)) (n + p) with hMI
  clear_value mI MI
  -- the bounds the support needs, once, without unfolding the `max`/`min`
  have hm1 : n + a ≤ mI := hmI ▸ le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  have hm2 : p + a ≤ mI := hmI ▸ le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hm3 : p + b ≤ mI := hmI ▸ le_max_of_le_left (le_max_right _ _)
  have hm4 : n + b ≤ mI := hmI ▸ le_max_right _ _
  have hmOr : mI = n + a ∨ mI = p + a ∨ mI = p + b ∨ mI = n + b := by
    rw [hmI]
    rcases max_choice (max (max (max 0 (n + a)) (p + a)) (p + b)) (n + b) with h | h <;> rw [h]
    · rcases max_choice (max (max 0 (n + a)) (p + a)) (p + b) with h | h <;> rw [h]
      · rcases max_choice (max 0 (n + a)) (p + a) with h | h <;> rw [h]
        · rw [max_eq_right (Nat.zero_le _)]; exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hM1 : MI ≤ n + p := hMI ▸ min_le_right _ _
  have hM2 : MI ≤ n + a + b := hMI ▸ le_trans (min_le_left _ _) (min_le_right _ _)
  have hM3 : MI ≤ p + a + b := hMI ▸ le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hMOr : MI = n + p ∨ MI = p + a + b ∨ MI = n + a + b := by
    rw [hMI]
    rcases min_choice (min (min (n + p) (p + a + b)) (n + a + b)) (n + p) with h | h <;> rw [h]
    · rcases min_choice (min (n + p) (p + a + b)) (n + a + b) with h | h <;> rw [h]
      · rcases min_choice (n + p) (p + a + b) with h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  clear hmI hMI
  -- Racah's sum restricted to its support and reindexed from the lower end
  have hS : racS (A ^ 2) n p a b = ∑ t ∈ Finset.range (MI + 1 - mI), racF (A ^ 2) n p a b (mI + t) := by
    rw [← Finset.sum_Ico_eq_sum_range]
    unfold racS
    symm
    apply Finset.sum_subset
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro k _ hk
      rw [Finset.mem_Ico] at hk
      apply racF_eq_zero_of_lt; omega
  have hL : ∀ (f : ℕ → K) (N : ℕ), ((List.range N).map f).sum = ∑ t ∈ Finset.range N, f t := fun _ _ => rfl
  rw [hS, hL]
  congr 1
  · unfold hpref ezpref; ring
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [racF_eq_engine A (n := n) (p := p) (a := a) (b := b) (k := mI + t) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    ring

/-- The table entry `{n n 2a; n j 2b}` as the engine computes it, for admissible labels. -/
theorem recouple_eq (A : K) {n j p a b : ℕ} (hp : n + j = 2 * p)
    (ha1 : n ≤ p + a) (ha2 : p ≤ n + a) (ha3 : a ≤ p) (ha4 : a ≤ n)
    (hb1 : n ≤ p + b) (hb2 : p ≤ n + b) (hb3 : b ≤ p) (hb4 : b ≤ n) :
    Engine.recouple A n n (2 * a) n j (2 * b)
      = Engine.tet A n j (2 * a) n n (2 * b) * Engine.loop A (2 * b)
        / (Engine.theta A n j (2 * b) * Engine.theta A n n (2 * b)) := by
  unfold Engine.recouple
  rw [if_pos]
  simp only [Bool.and_eq_true, Engine.adm_iff]
  omega


/-- The row prefactor `fA(a) = h(a) / [2a]!`. -/
noncomputable def fA (A : K) (n p a : ℕ) : K := hpref A n p a * (Engine.qfact A (2 * a))⁻¹

/-- The column prefactor `gB(b) = h(b) / ([2b]! [n]!³ [j]!) · Δ_{2b} / (θ(n,j,2b) θ(n,n,2b))`. -/
noncomputable def gB (A : K) (n j p b : ℕ) : K :=
  hpref A n p b * (Engine.qfact A (2 * b))⁻¹ * (Engine.qfact A n)⁻¹ * (Engine.qfact A n)⁻¹ * (Engine.qfact A n)⁻¹
    * (Engine.qfact A j)⁻¹ * Engine.loop A (2 * b) / (Engine.theta A n j (2 * b) * Engine.theta A n n (2 * b))

/-- **The table entry with its prefactors separated**: `{n n 2a; n j 2b} = fA(a) gB(b) S(a, b)`. -/
theorem entry_eq (A : K) {n j p a b : ℕ} (hp : n + j = 2 * p)
    (ha1 : n ≤ p + a) (ha2 : p ≤ n + a) (ha3 : a ≤ p) (ha4 : a ≤ n)
    (hb1 : n ≤ p + b) (hb2 : p ≤ n + b) (hb3 : b ≤ p) (hb4 : b ≤ n) :
    Engine.recouple A n n (2 * a) n j (2 * b) = fA A n p a * gB A n j p b * racS (A ^ 2) n p a b := by
  rw [recouple_eq A hp ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4, tet_eq A hp]
  unfold fA gB ezpref
  ring

/-- The engine's Casimir eigenvalue on channel `2b` is `racX v (v^b)` with `v = A²`. -/
theorem casimir_eq_racX (A : K) (b : ℕ) : Engine.casimir A (2 * b) = racX (A ^ 2) ((A ^ 2) ^ b) := by
  rw [engine_casimir_eq]; rfl

end Table
end JonesRec

#print axioms JonesRec.Engine.channels_eq
#print axioms JonesRec.Table.tet_eq
#print axioms JonesRec.Table.entry_eq
