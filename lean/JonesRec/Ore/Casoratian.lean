import JonesRec.Ore.Germ

/-!
# The Casoratian of a family of sequences

For `u : Fin s → ℕ → K`, the Casoratian is `cas u N = det (u i (N + j))_{i, j < s}`, the discrete Wronskian.  This
file proves the three facts about it that the exterior-power argument (`JonesRec/Ore/ExtPow.lean`, (M6)) needs, for
the germ module of `QWeyl K q` (`JonesRec/Ore/Germ.lean`).

* **The first-order law.**  `cas_succ`: if each `u i` satisfies `∑_{k ≤ n+1} c k * u i (N + k) = 0` at `N`, then
  `c (n+1) * cas u (N + 1) = (-1)^(n+1) * c 0 * cas u N`.  The last column of the matrix at `N + 1` is a combination
  of the columns at `N`; only the column `u i N` survives, and moving it to the front is the cyclic permutation
  `finRotate`.  `cas_law`: if `G` has exact order `s` and kills every `u i`, then `(E - casCoeff G s) • cas u = 0`
  on germs, where `casCoeff G s = (-1)^s * G.coeff 0 / G.coeff s` (GK Lemma 4.7).
* **A fundamental system past `N₀`.**  `exists_fundamentalSystem`: if `G` has exact order `s ≥ 1` and a nonzero
  coefficient at `E⁰`, there are `s` sequences killed by `G` whose Casoratian is nonzero at every `N ≥ N₀`; so its
  germ is nonzero (`exists_fundamentalSystem_germ`).  `N₀` lies beyond the zeros of the leading and trailing
  coefficients at `qᴺ`; the sequences start with the unit vectors at `N₀` and follow the recurrence from there.
* **Cauchy–Binet.**  `det_mul_eq_sum_incr`: for `A : s × r` and `B : r × s`,
  `det (A * B) = ∑_I det A_{·,I} * det B_{I,·}` over the strictly increasing `I : Fin s → Fin r` (`Incr s r`, the
  `s`-subsets of `Fin r`).  Mathlib has only the square case `Matrix.det_mul`.
* **The expansion of the shifted Casoratian** (`cas_expansion`).  Let `P` have exact order `r ≥ s`, and let every
  `u i` be a germ solution of `P`.  With `M` the `s × r` matrix `(Eʲ u i)` of germs and `Pl_J = det M_{·,J}` its
  Plücker coordinates, `Eᵗ cas u = ∑_J V_t(J) * Pl_J`.  Here `V_0 = e_{[0,s)}` and
  `V_{t+1} = Λˢ(C) * σ(V_t)`, where `C = companion P r` and `Λˢ(C)_{I,J} = det C_{I,J}` (`wedgeMat`).  The proof is
  `E M = M * C` (the recurrence) and Cauchy–Binet.  The vectors `V_t` have entries in `K(x)`; a linear relation
  among them is the certificate of (H∧) in `ExtPow.lean`.
-/

namespace JonesRec.Ore

open Filter Multiplicative Matrix Finset

/-! ## Cauchy–Binet -/

section CauchyBinet

variable {R : Type*} [CommRing R]

/-- The `s`-element subsets of `Fin r`, as strictly increasing maps `Fin s → Fin r`. -/
abbrev Incr (s r : ℕ) := {μ : Fin s → Fin r // StrictMono μ}

/-- The multilinear expansion: `det (A * B) = ∑_κ (∏_i B (κ i) i) * det A_{·,κ}` over all maps `κ`. -/
theorem det_mul_eq_sum_fun {s r : ℕ} (A : Matrix (Fin s) (Fin r) R) (B : Matrix (Fin r) (Fin s) R) :
    (A * B).det = ∑ κ : Fin s → Fin r, (∏ i, B (κ i) i) * (A.submatrix id κ).det := by
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun κ _ => sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib]; ring

/-- A minor with a repeated column vanishes. -/
lemma det_submatrix_eq_zero_of_not_injective {s r : ℕ} (A : Matrix (Fin s) (Fin r) R) {κ : Fin s → Fin r}
    (h : ¬ Function.Injective κ) : (A.submatrix id κ).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  exact det_zero_of_column_eq hne fun k => by simp [hij]

/-- Sorting an injective tuple `I ∘ σ` with `I` increasing gives back `σ⁻¹`. -/
lemma sort_comp_perm {s r : ℕ} (I : Incr s r) (σ : Equiv.Perm (Fin s)) : Tuple.sort (I.1 ∘ σ) = σ⁻¹ := by
  refine (Tuple.eq_sort_iff.2 ⟨?_, fun i j hij heq => ?_⟩).symm
  · have : I.1 ∘ σ ∘ ⇑σ⁻¹ = I.1 := funext fun x => by simp
    rw [Function.comp_assoc, this]; exact I.2.monotone
  · have h' : I.1 i = I.1 j := by simpa using heq
    exact absurd (I.2.injective h') hij.ne

/-- **Cauchy–Binet.**  For `A : s × r` and `B : r × s`, `det (A * B) = ∑_I det A_{·,I} * det B_{I,·}`, the sum over
the `s`-subsets `I` of `Fin r`. -/
theorem det_mul_eq_sum_incr {s r : ℕ} (A : Matrix (Fin s) (Fin r) R) (B : Matrix (Fin r) (Fin s) R) :
    (A * B).det = ∑ I : Incr s r, (A.submatrix id I.1).det * (B.submatrix I.1 id).det := by
  classical
  rw [det_mul_eq_sum_fun, ← sum_filter_of_ne (p := Function.Injective) fun κ _ h => by
    by_contra hk; exact h (by rw [det_submatrix_eq_zero_of_not_injective A hk, mul_zero])]
  have hR : ∀ I : Incr s r, (A.submatrix id I.1).det * (B.submatrix I.1 id).det =
      ∑ σ : Equiv.Perm (Fin s), (∏ i, B ((I.1 ∘ σ) i) i) * (A.submatrix id (I.1 ∘ σ)).det := by
    intro I
    rw [det_apply' (B.submatrix I.1 id), mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hA : A.submatrix id (I.1 ∘ σ) = (A.submatrix id I.1).submatrix id σ := rfl
    rw [hA, det_permute']
    simp only [submatrix_apply, id, Function.comp_apply]
    ring
  simp_rw [hR]
  rw [← Fintype.sum_prod_type']
  refine sum_bij' (fun κ hκ => (⟨κ ∘ Tuple.sort κ, (Tuple.monotone_sort κ).strictMono_of_injective
      ((mem_filter.1 hκ).2.comp (Tuple.sort κ).injective)⟩, (Tuple.sort κ)⁻¹))
    (fun p _ => p.1.1 ∘ p.2) (fun _ _ => mem_univ _)
    (fun p _ => mem_filter.2 ⟨mem_univ _, p.1.2.injective.comp p.2.injective⟩) ?_ ?_ ?_
  · intro κ _
    funext x; simp
  · intro p _
    have h := sort_comp_perm p.1 p.2
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [h]; funext x; simp
    · simp only [h, inv_inv]
  · intro κ _
    have hκ : (κ ∘ ⇑(Tuple.sort κ)) ∘ ⇑(Tuple.sort κ)⁻¹ = κ := funext fun x => by simp
    simp only [hκ]

end CauchyBinet

/-! ## The Casoratian and its first-order law -/

section Law

variable {R : Type*} [CommRing R]

/-- The Casoratian `N ↦ det (u i (N + j))_{i, j < s}`. -/
def cas {s : ℕ} (u : Fin s → ℕ → R) : ℕ → R := fun N => (Matrix.of fun i j : Fin s => u i (N + j)).det

/-- The determinant is linear in a column, over a finite sum. -/
lemma det_updateCol_sum' {n : ℕ} {ι : Type*} (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (S : Finset ι)
    (a : ι → R) (v : ι → Fin n → R) :
    (M.updateCol j fun i => ∑ k ∈ S, a k * v k i).det = ∑ k ∈ S, a k * (M.updateCol j (v k)).det := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : (fun i : Fin n => ∑ k ∈ (∅ : Finset ι), a k * v k i) = (0 : R) • fun _ => (0 : R) := by
      funext i; simp
    rw [this, det_updateCol_smul, zero_mul, sum_empty]
  | insert k S hk ih =>
    have : (fun i => ∑ k' ∈ insert k S, a k' * v k' i) =
        a k • v k + fun i => ∑ k' ∈ S, a k' * v k' i := by
      funext i; simp [sum_insert hk]
    rw [this, det_updateCol_add, det_updateCol_smul, ih, sum_insert hk]

/-- **The first-order law of the Casoratian**, pointwise.  If every `u i` satisfies the recurrence
`∑_{k ≤ n+1} c k * u i (N + k) = 0` at `N`, then `c (n+1) * cas u (N+1) = (-1)^(n+1) * c 0 * cas u N`. -/
theorem cas_succ {n : ℕ} (u : Fin (n + 1) → ℕ → R) (c : ℕ → R) (N : ℕ)
    (hrec : ∀ i, ∑ k ∈ range (n + 2), c k * u i (N + k) = 0) :
    c (n + 1) * cas u (N + 1) = (-1) ^ (n + 1) * c 0 * cas u N := by
  set A' : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => u i (N + 1 + j) with hA'
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => u i (N + j) with hA
  have hcasA' : cas u (N + 1) = A'.det := rfl
  have hcasA : cas u N = A.det := rfl
  set L := Fin.last n
  -- scale the last column by `c (n+1)`, then use the recurrence
  have h1 : c (n + 1) * A'.det =
      (A'.updateCol L fun i => ∑ k ∈ range (n + 1), (-c k) * u i (N + k)).det := by
    have hcol : (fun i => ∑ k ∈ range (n + 1), (-c k) * u i (N + k)) =
        c (n + 1) • fun i => A' i L := by
      funext i
      have := hrec i
      rw [sum_range_succ] at this
      simp only [Pi.smul_apply, smul_eq_mul, hA', Matrix.of_apply, L, Fin.val_last, neg_mul, sum_neg_distrib]
      rw [show N + 1 + n = N + (n + 1) by omega]
      linear_combination -this
    rw [hcol, det_updateCol_smul, updateCol_eq_self]
  -- only the column `u i N` survives
  have h2 : (A'.updateCol L fun i => ∑ k ∈ range (n + 1), (-c k) * u i (N + k)).det =
      (-c 0) * (A'.updateCol L fun i => u i N).det := by
    rw [det_updateCol_sum' A' L (range (n + 1)) (fun k => -c k) (fun k i => u i (N + k)), sum_range_succ']
    rw [sum_eq_zero, zero_add]
    · simp
    intro k hk
    have hk' : k < n := mem_range.1 hk
    have : (A'.updateCol L fun i => u i (N + (k + 1))).det = 0 := by
      have := det_updateCol_eq_zero (M := A') (i := (⟨k, by omega⟩ : Fin (n + 1))) (j := L)
        (fun h => by simp [L, Fin.ext_iff] at h; omega)
      convert this using 3
      funext i
      simp only [hA', Matrix.of_apply]
      congr 1; omega
    rw [this, mul_zero]
  -- the remaining matrix is `A` with its columns rotated
  have h3 : (A'.updateCol L fun i => u i N) = A.submatrix id (finRotate (n + 1)) := by
    ext i j
    simp only [updateCol_apply, submatrix_apply, id, hA', hA, Matrix.of_apply]
    by_cases hj : j = L
    · rw [if_pos hj, hj, finRotate_last]; simp
    · rw [if_neg hj, coe_finRotate_of_ne_last hj]; congr 1; omega
  rw [hcasA', hcasA, h1, h2, h3, det_permute', sign_finRotate]
  simp only [Nat.add_sub_cancel, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  ring

end Law

/-! ## The law on germs, and a fundamental system -/

section GermLaw

variable {K : Type*} [Field K] (q : K) [QGeneric q]

/-- The coefficient of the first-order law, `(-1)^s * G.coeff 0 / G.coeff s`. -/
noncomputable def casCoeff (G : QWeyl K q) (s : ℕ) : QRat K q := (-1) ^ s * G.coeff 0 / G.coeff s

/-- A germ solution satisfies its recurrence pointwise, eventually. -/
lemma eventually_rec_of_smul (G : QWeyl K q) (m : ℕ) (hG : OrdLT G m) (u : ℕ → K)
    (hu : G • (u : Gm K) = 0) : ∀ᶠ N in atTop, ∑ k ∈ range m, coeffAt q G k N * u (N + k) = 0 := by
  rw [smul_germ_apply q G m hG u] at hu
  exact (germ_eq_zero_iff _).1 hu

/-- **The first-order law of the Casoratian**, on germs (GK Lemma 4.7).  If `G` has exact order `s` and kills
every `u i`, then `(E - casCoeff G s) • cas u = 0`. -/
theorem cas_law (G : QWeyl K q) (s : ℕ) (hG : ExactOrd G s) (u : Fin s → ℕ → K)
    (hu : ∀ i, G • (u i : Gm K) = 0) :
    (SkewPolynomial.monomial 1 1 - SkewPolynomial.C (casCoeff q G s) : QWeyl K q) • (cas u : Gm K) = 0 := by
  have hlc : (QRat.ofRat q).symm (G.coeff s) ≠ 0 := (QRat.ofRat q).symm.map_ne_zero_iff.2 hG.2
  apply ev_mul_eq_zero q hlc
  rw [sub_smul, E_smul, C_smul, mul_sub]
  change evQ q (G.coeff s) * _ - evQ q (G.coeff s) * _ = 0
  have ha : G.coeff s * casCoeff q G s = (-1) ^ s * G.coeff 0 := by
    unfold casCoeff; field_simp [hG.2]
  rw [← mul_assoc, ← map_mul, ha, sub_eq_zero]
  cases s with
  | zero =>
    have h1 : cas u = 1 := funext fun N => det_isEmpty
    rw [h1, Germ.coe_one, map_one, pow_zero, one_mul]
  | succ n =>
    have hev : ∀ᶠ N in atTop, ∀ i, ∑ k ∈ range (n + 2), coeffAt q G k N * u i (N + k) = 0 :=
      eventually_all.2 fun i => eventually_rec_of_smul q G (n + 2) hG.1 (u i) (hu i)
    have hL : evQ q (G.coeff (n + 1)) * shiftG (cas u : Gm K) =
        ((fun N => coeffAt q G (n + 1) N * cas u (N + 1) : ℕ → K) : Gm K) := by
      rw [shiftG_coe]; rfl
    have hR : evQ q ((-1) ^ (n + 1) * G.coeff 0) * (cas u : Gm K) =
        ((fun N => (-1) ^ (n + 1) * coeffAt q G 0 N * cas u N : ℕ → K) : Gm K) := by
      have : (fun N => (-1) ^ (n + 1) * coeffAt q G 0 N * cas u N : ℕ → K) =
          (-1) ^ (n + 1) * (fun N => coeffAt q G 0 N) * cas u := by
        funext N; simp
      rw [this, ← Germ.coe_coeRingHom, map_mul, map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_neg,
        map_one]
      rfl
    rw [hL, hR, Germ.coe_eq]
    filter_upwards [hev] with N hN
    exact cas_succ u (fun k => coeffAt q G k N) N hN

/-- The state of the fundamental system at `N₀ + n`: `fundState c s N₀ i n j` is the value at `N₀ + n + j` of the
solution of `∑_{k ≤ s} c k N * u (N + k) = 0` (`N ≥ N₀`) with initial values `u (N₀ + j) = δ_{ij}` (`j < s`). -/
noncomputable def fundState (c : ℕ → ℕ → K) (s N₀ i : ℕ) : ℕ → ℕ → K
  | 0, j => if j = i then 1 else 0
  | n + 1, j => if j + 1 < s then fundState c s N₀ i n (j + 1)
      else -(c s (N₀ + n))⁻¹ * ∑ k ∈ range s, c k (N₀ + n) * fundState c s N₀ i n k

/-- The sequence of the fundamental system: `N ↦ fundState c s N₀ i (N - N₀) 0` (only its values for `N ≥ N₀`
matter). -/
noncomputable def fundSeq (c : ℕ → ℕ → K) (s N₀ i : ℕ) (N : ℕ) : K := fundState c s N₀ i (N - N₀) 0

omit [QGeneric q] in
lemma fundState_shift (c : ℕ → ℕ → K) (s N₀ i : ℕ) :
    ∀ j, j < s → ∀ n, fundState c s N₀ i (n + j) 0 = fundState c s N₀ i n j
  | 0, _, _ => rfl
  | j + 1, hj, n => by
    rw [show n + (j + 1) = (n + 1) + j by omega, fundState_shift c s N₀ i j (by omega) (n + 1)]
    simp only [fundState, if_pos hj]

omit [QGeneric q] in
/-- The recurrence holds at every `N₀ + n` where the leading coefficient is nonzero. -/
lemma fundSeq_rec (c : ℕ → ℕ → K) (s N₀ i n : ℕ) (hs : 1 ≤ s) (hc : c s (N₀ + n) ≠ 0) :
    ∑ k ∈ range (s + 1), c k (N₀ + n) * fundSeq c s N₀ i (N₀ + n + k) = 0 := by
  have hsub : ∀ k, N₀ + n + k - N₀ = n + k := fun k => by omega
  simp only [fundSeq, hsub]
  rw [sum_range_succ, sum_congr rfl fun k hk => by rw [fundState_shift c s N₀ i k (mem_range.1 hk) n]]
  have h2 : fundState c s N₀ i (n + s) 0 =
      -(c s (N₀ + n))⁻¹ * ∑ k ∈ range s, c k (N₀ + n) * fundState c s N₀ i n k := by
    rw [show n + s = (n + 1) + (s - 1) by omega, fundState_shift c s N₀ i (s - 1) (by omega) (n + 1)]
    simp only [fundState]
    rw [if_neg (by omega)]
  rw [h2, ← mul_assoc, mul_neg, mul_inv_cancel₀ hc]
  ring

/-- **A fundamental system past `N₀`.**  If `G` has exact order `s ≥ 1` and `G.coeff 0 ≠ 0`, there are `s`
sequences killed by `G` whose Casoratian is nonzero at every `N ≥ N₀`. -/
theorem exists_fundamentalSystem (G : QWeyl K q) (s : ℕ) (hs : 1 ≤ s) (hG : ExactOrd G s)
    (htc : G.coeff 0 ≠ 0) :
    ∃ u : Fin s → ℕ → K, (∀ i, G • (u i : Gm K) = 0) ∧ ∃ N₀, ∀ N, N₀ ≤ N → cas u N ≠ 0 := by
  have hne : ∀ {x : QRat K q}, x ≠ 0 → ∀ᶠ N in atTop, evq q N ((QRat.ofRat q).symm x) ≠ 0 :=
    fun hx => eventually_evq_ne_zero q ((QRat.ofRat q).symm.map_ne_zero_iff.2 hx)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hne hG.2).and (hne htc))
  set c : ℕ → ℕ → K := fun k N => coeffAt q G k N with hc
  set u : Fin s → ℕ → K := fun i => fundSeq c s N₀ i with hu
  have hrec : ∀ i n, ∑ k ∈ range (s + 1), c k (N₀ + n) * u i (N₀ + n + k) = 0 :=
    fun i n => fundSeq_rec c s N₀ i n hs (hN₀ _ (by omega)).1
  refine ⟨u, fun i => ?_, N₀, ?_⟩
  · rw [smul_germ_apply q G (s + 1) hG.1, germ_eq_zero_iff, eventually_atTop]
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact hrec i n
  · obtain ⟨n', rfl⟩ : ∃ n', s = n' + 1 := ⟨s - 1, by omega⟩
    intro N hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction n with
    | zero =>
      have h1 : (Matrix.of fun i j : Fin (n' + 1) => u i (N₀ + 0 + j)) = 1 := by
        ext i j
        have h := fundState_shift c (n' + 1) N₀ i j j.2 0
        rw [zero_add] at h
        simp only [Matrix.of_apply, hu, fundSeq, show N₀ + 0 + (j : ℕ) - N₀ = j by omega, h, fundState,
          Matrix.one_apply, Fin.val_inj, eq_comm]
      rw [cas, h1, det_one]
      exact one_ne_zero
    | succ n ih =>
      have h := cas_succ u (fun k => c k (N₀ + n)) (N₀ + n) fun i => hrec i n
      intro h0
      rw [show N₀ + (n + 1) = N₀ + n + 1 by omega] at h0
      rw [h0, mul_zero] at h
      have hN := hN₀ (N₀ + n) (by omega)
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hN.2) (ih (by omega)) h.symm

/-- A fundamental system has a nonzero Casoratian germ. -/
theorem exists_fundamentalSystem_germ (G : QWeyl K q) (s : ℕ) (hs : 1 ≤ s) (hG : ExactOrd G s)
    (htc : G.coeff 0 ≠ 0) :
    ∃ u : Fin s → ℕ → K, (∀ i, G • (u i : Gm K) = 0) ∧ (cas u : Gm K) ≠ 0 := by
  obtain ⟨u, hu, N₀, hN₀⟩ := exists_fundamentalSystem q G s hs hG htc
  refine ⟨u, hu, fun h => ?_⟩
  obtain ⟨N, h1, h2⟩ := (((germ_eq_zero_iff _).1 h).and (eventually_ge_atTop N₀)).exists
  exact hN₀ N h2 h1

end GermLaw

/-! ## The expansion of the shifted Casoratian in Plücker coordinates -/

section Expansion

variable {K : Type*} [Field K] (q : K) [QGeneric q]

/-- The companion matrix of `P` at order `r`: column `j < r - 1` is the unit vector `e_{j+1}`, and the last column is
`(-P.coeff k / P.coeff r)_k`.  For the `s × r` matrix `M = (Eʲ u i)` of solutions of `P`, `E M = M * C`
(`shift_casMat`). -/
noncomputable def companion (P : QWeyl K q) (r : ℕ) : Matrix (Fin r) (Fin r) (QRat K q) :=
  Matrix.of fun k j => if (j : ℕ) + 1 < r then (if (k : ℕ) = j + 1 then 1 else 0) else -(P.coeff k / P.coeff r)

/-- `Λˢ(C)`: the matrix of `s × s` minors, `Λˢ(C)_{I,J} = det C_{I,J}`. -/
def wedgeMat {R : Type*} [CommRing R] {r : ℕ} (C : Matrix (Fin r) (Fin r) R) (s : ℕ) :
    Matrix (Incr s r) (Incr s r) R :=
  Matrix.of fun I J => (C.submatrix I.1 J.1).det

/-- The coordinate vectors of `Eᵗ cas u` (`cas_expansion`): `V_0 = e_{[0,s)}`, `V_{t+1} = Λˢ(C) * σ(V_t)`. -/
noncomputable def casVec (P : QWeyl K q) (r s : ℕ) : ℕ → Incr s r → QRat K q
  | 0, J => if ∀ j : Fin s, (J.1 j : ℕ) = j then 1 else 0
  | t + 1, I => ∑ J, wedgeMat (companion q P r) s I J * (ofAdd 1 • casVec P r s t J)

omit [QGeneric q] in
lemma casVec_succ (P : QWeyl K q) (r s t : ℕ) (I : Incr s r) :
    casVec q P r s (t + 1) I = ∑ J, wedgeMat (companion q P r) s I J * (ofAdd 1 • casVec q P r s t J) := rfl

variable {s : ℕ}

/-- The `s × r` matrix of germs `(Eʲ u i)`. -/
noncomputable def casMat (u : Fin s → ℕ → K) (r : ℕ) : Matrix (Fin s) (Fin r) (Gm K) :=
  Matrix.of fun i j => shiftG^[j] (u i : Gm K)

/-- The Plücker coordinate `Pl_J = det (Eʲ u i)_{i < s, j ∈ J}`. -/
noncomputable def plucker (u : Fin s → ℕ → K) (r : ℕ) (J : Incr s r) : Gm K :=
  ((casMat u r).submatrix id J.1).det

/-- The recurrence as a matrix identity: `E M = M * C`. -/
theorem shift_casMat (P : QWeyl K q) (r : ℕ) (hP : ExactOrd P r) (u : Fin s → ℕ → K)
    (hu : ∀ i, P • (u i : Gm K) = 0) :
    (casMat u r).map shiftG = casMat u r * (companion q P r).map (evQ q) := by
  ext i j
  simp only [Matrix.map_apply, casMat, Matrix.of_apply, mul_apply, companion]
  rw [← Function.iterate_succ_apply' shiftG]
  by_cases hj : (j : ℕ) + 1 < r
  · simp only [if_pos hj]
    rw [sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp
    · intro k _ hk
      rw [if_neg (fun h => hk (Fin.ext h)), map_zero, mul_zero]
    · simp
  · simp only [if_neg hj]
    have hjr : (j : ℕ) + 1 = r := by omega
    rw [Nat.succ_eq_add_one, hjr]
    -- `P • u i = 0`, solved for the top term
    have h := hu i
    rw [smul_eq_sum q P (r + 1) hP.1, sum_range_succ] at h
    have hinv : evQ q (P.coeff r)⁻¹ * evQ q (P.coeff r) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hP.2, map_one]
    have hsum : ∑ k : Fin r, shiftG^[(k : ℕ)] (u i : Gm K) * evQ q (-(P.coeff k / P.coeff r)) =
        -evQ q (P.coeff r)⁻¹ * ∑ k ∈ range r, evQ q (P.coeff k) * shiftG^[k] (u i : Gm K) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => shiftG^[k] (u i : Gm K) * evQ q (-(P.coeff k / P.coeff r))),
        mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [map_neg, div_eq_mul_inv, map_mul]; ring
    rw [hsum, eq_neg_of_add_eq_zero_left h]
    rw [neg_mul_neg, ← mul_assoc, hinv, one_mul]

/-- The Casoratian germ is the Plücker coordinate at `[0, s)`. -/
lemma cas_germ_eq_det (u : Fin s → ℕ → K) :
    (cas u : Gm K) = (Matrix.of fun i j : Fin s => shiftG^[j] (u i : Gm K)).det := by
  set M : Matrix (Fin s) (Fin s) (ℕ → K) := Matrix.of fun i j => fun N => u i (N + j)
  have h1 : cas u = M.det := funext fun N => (RingHom.map_det (Pi.evalRingHom (fun _ : ℕ => K) N) M).symm
  rw [h1, ← Germ.coe_coeRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, Germ.coe_coeRingHom,
    shiftG_iterate_coe]

/-- **The expansion of the shifted Casoratian.**  If `P` has exact order `r ≥ s` and every `u i` is a germ solution
of `P`, then `Eᵗ cas u = ∑_J V_t(J) * Pl_J` for every `t`, with `V_t = casVec q P r s t`. -/
theorem cas_expansion (P : QWeyl K q) (r : ℕ) (hP : ExactOrd P r) (hsr : s ≤ r) (u : Fin s → ℕ → K)
    (hu : ∀ i, P • (u i : Gm K) = 0) (t : ℕ) :
    shiftG^[t] (cas u : Gm K) = ∑ J, evQ q (casVec q P r s t J) * plucker u r J := by
  induction t with
  | zero =>
    set J₀ : Incr s r := ⟨fun j => ⟨j, by omega⟩, fun _ _ h => h⟩
    rw [Function.iterate_zero_apply, sum_eq_single J₀]
    · simp only [casVec, J₀, implies_true, if_true, map_one, one_mul, plucker, cas_germ_eq_det]
      rfl
    · intro J _ hJ
      have : ¬ ∀ j : Fin s, (J.1 j : ℕ) = j := fun h => hJ (Subtype.ext (funext fun j => Fin.ext (h j)))
      simp only [casVec, if_neg this, map_zero, zero_mul]
    · simp
  | succ t ih =>
    have hPl : ∀ J : Incr s r, shiftG (plucker u r J) =
        ∑ I, plucker u r I * evQ q (wedgeMat (companion q P r) s I J) := by
      intro J
      rw [plucker, RingHom.map_det]
      have hm : (shiftG : Gm K →+* Gm K).mapMatrix ((casMat u r).submatrix id J.1) =
          casMat u r * ((companion q P r).map (evQ q)).submatrix id J.1 := by
        have : (shiftG : Gm K →+* Gm K).mapMatrix ((casMat u r).submatrix id J.1) =
            ((casMat u r).map shiftG).submatrix id J.1 := rfl
        rw [this, shift_casMat q P r hP u hu]
        ext i j
        simp [mul_apply]
      rw [hm, det_mul_eq_sum_incr]
      refine sum_congr rfl fun I _ => ?_
      rw [wedgeMat, Matrix.of_apply, RingHom.map_det]
      rfl
    have hev : ∀ x, shiftG (evQ q x) = evQ q (ofAdd 1 • x) := fun x => shiftG_iterate_evQ q 1 x
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_mul, hev, hPl, casVec_succ, map_sum, map_mul, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring

end Expansion

end JonesRec.Ore
