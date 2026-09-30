import JonesRec.Ore.Sys.OrbitLA

/-!
# The system route: pole bounds and growth along one q-orbit (S7′, part 2)

From window unimodularity and crude Cauchy–Binet.

Unit C's Lemmas 3 and 4 (C.md §3.2–3.3) in the form E.md §6.6 recommends: **no Smith theory**.  Everything is
stated for an abstract **orbit family** of valuations `v : ℤ → Valuation F Γ₀` with `v j ∘ σ = v (j + 1)`
(for `ℚ(x)`, `σ(x) = g x`: `v j` = the valuation at the points `β gʲ` of one q-orbit, `Sys/ValQ.lean`),
and for a solution `u` of the `s`-th exterior power of the companion system of `P` (`IsSol`, the row form of
`pl_hyper`) with ratio `c`.

* `step_fwd`, `step_bwd`: one step along the orbit, from the crude Cauchy–Binet bounds of `Sys/OrbitLA.lean`:
  `v j c · ‖u‖_{j+1} ≤ ‖u‖_j / v j (pₙ)` and `‖u‖_j ≤ v j c · ‖u‖_{j+1} / v j (p₀)`,
  where `‖u‖_j = max_I v j (u I)` (`nv`).
* `nv_eq_one_left`, `nv_eq_one_right`: outside the window `[a, b]` (where `p₀`, `pₙ`, `c` are units) the norm is
  constant, and it is `1` far away (finitely many poles and zeros), so `‖u‖_a = ‖u‖_{b+1} = 1` for `u ≠ 0`.
* **Pole bounds** (`pole_left`, `pole_right`):
  `(∏_{a ≤ i < j} v i c) · ‖u‖_j ≤ ∏_{a ≤ i < j} v i (pₙ)⁻¹` and `‖u‖_j ≤ ∏_{j ≤ i ≤ b} v i c · v i (p₀)⁻¹`.
  With `c` a unit on the orbit (the class ratio `c''` of Theorem 7 at growth `0`) these are exactly the certificate's
  crude divisors: `ord_j u ≥ max (dL[j], dR[j])`, `dL[j] = -∑_{a ≤ i < j} ord_pn(i)`, `dR[j] = -∑_{j ≤ i ≤ b} ord_p0(i)`
  (`aj/mincert_check.py`, `pole_bounds`, `P_j = max(0, -max(dL[j] - g_O, dR[j]))` at `g_O = 0`).
* **Growth** (`growth_eq_one`): if the transfer `dmat P n w = C σ(C) ⋯ σ^{w-1}(C)` over a range `[a, a + w)` that
  contains the window is **unimodular** at `v a` (`Unimod`: integral entries, unit determinant), then
  `∏_{a ≤ i < a + w} v i c = 1`: the ratio has growth `0` on the orbit (C's Lemma 3 at `d_k(T) = 0`).
  `unimod_of_cert` derives `Unimod` from the certificate's integrality check (`Δ · dmat` has entries divisible by
  `Δ`, and `∑ ord p₀ = ∑ ord pₙ` over the window); `unimod_dmat_regular` and `unimod_dmat_add` extend it across
  regular points, so the range can be enlarged to contain the support of any given `c` (e.g. `c_G`).

**Headlines** (namespace `JonesRec.Ore.Sys`): `IsSol`, `isSol_pl`, `nv`, `OrbitData`, `isSol_back`, **`step_fwd`**,
**`step_bwd`**, `nv_eq_one_left`, `nv_eq_one_right`, **`nv_eq_one_of_le`**, **`nv_eq_one_of_ge`** (regular at every
orbit point outside `(a, b]`), **`pole_left`**, **`pole_right`**, `isSol_iter`, `Unimod`, `growth_eq_one`,
**`growth_eq_one_range`**, `growth_le`, `growth_ge`, **`unimod_of_cert`**, `unimod_comp`, `unimod_dmat_regular`,
`dmat_add`, `unimod_dmat_add`, `unimod_extend`.

Landed from the L7 pilot S6 (`Orbit.lean`, renamed `OrbitVal` to free the name for `Sys/OrbitEval.lean`, the
evaluation side of the orbit argument) without change of statement.
-/

namespace JonesRec.Ore.Sys

open SkewPolynomial Multiplicative JonesRec.Ore JonesRec.Ore.DCurv Finset

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-! ## The system and its backward form -/

/-- `u` solves the `s`-th exterior power of the companion system of `P` with ratio `c` (row form, as `pl_hyper`):
`∑_I u I · Λˢ(comp P n)_{I,J} = c · σ(u J)`. -/
def IsSol (P : SkewPolynomial F) (n s : ℕ) (c : F) (u : Incr s n → F) : Prop :=
  ∀ J, ∑ I, u I * wedgeMat (comp P n) s I J = c * σF (u J)

/-- The Plücker vector of a right factor solves the system with ratio `det (comp G s)` (`pl_hyper`). -/
theorem isSol_pl {P G Y : SkewPolynomial F} {n s : ℕ} (hP : ExactOrd P n) (hG : ExactOrd G s)
    (hfac : P = Y * G) : IsSol P n s (comp G s).det (pl G s n) :=
  fun J => pl_hyper hP hG hfac J

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- `u = u · Λ(M) · Λ(M')` when `M M' = 1`. -/
lemma sum_wedge_inv {n s : ℕ} (M M' : Matrix (Fin n) (Fin n) F) (hM : M * M' = 1) (u : Incr s n → F)
    (I' : Incr s n) : u I' = ∑ J, (∑ I, u I * wedgeMat M s I J) * wedgeMat M' s J I' := by
  classical
  have hW : wedgeMat M s * wedgeMat M' s = 1 := by rw [← wedgeMat_mul, hM, wedgeMat_one]
  calc u I' = ∑ I, u I * (1 : Matrix (Incr s n) (Incr s n) F) I I' := by
        simp [Matrix.one_apply]
    _ = ∑ I, u I * ∑ J, wedgeMat M s I J * wedgeMat M' s J I' := by
        rw [← hW]; rfl
    _ = ∑ J, (∑ I, u I * wedgeMat M s I J) * wedgeMat M' s J I' := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun J _ => sum_congr rfl fun I _ => by ring

/-- **The backward form** `u = c · σ(u) · Λˢ(compInv P n)`. -/
theorem isSol_back {P : SkewPolynomial F} {m s : ℕ} {c : F} {u : Incr s (m + 1) → F}
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0) (hsol : IsSol P (m + 1) s c u) (I' : Incr s (m + 1)) :
    u I' = c * ∑ J, σF (u J) * wedgeMat (compInv P (m + 1)) s J I' := by
  rw [sum_wedge_inv _ _ (comp_mul_compInv P m h0 hn) u I', mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [hsol J, mul_assoc]

/-! ## The norm `‖u‖ = max_I v (u I)` -/

/-- `‖u‖_v = max_I v (u I)`. -/
def nv (v : Valuation F Γ₀) {ι : Type*} [Fintype ι] (u : ι → F) : Γ₀ := Finset.univ.sup fun I => v (u I)

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma le_nv (v : Valuation F Γ₀) {ι : Type*} [Fintype ι] (u : ι → F) (I : ι) : v (u I) ≤ nv v u :=
  Finset.le_sup (f := fun I => v (u I)) (mem_univ I)

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma nv_le (v : Valuation F Γ₀) {ι : Type*} [Fintype ι] (u : ι → F) {γ : Γ₀} (h : ∀ I, v (u I) ≤ γ) :
    nv v u ≤ γ :=
  Finset.sup_le fun I _ => h I

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- `a · ‖u‖ ≤ b` from the entrywise bounds. -/
lemma mul_nv_le (v : Valuation F Γ₀) {ι : Type*} [Fintype ι] (u : ι → F) {a b : Γ₀}
    (h : ∀ I, a * v (u I) ≤ b) : a * nv v u ≤ b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul]; exact zero_le
  · have hb : nv v u ≤ b * a⁻¹ := nv_le v u fun I =>
      (le_mul_inv_iff₀ (zero_lt_iff.2 ha)).2 (by rw [mul_comm]; exact h I)
    calc a * nv v u ≤ a * (b * a⁻¹) := mul_le_mul_right hb a
      _ = b := by rw [mul_comm b, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- The valuation of a sum `∑_I u I · M I J` is at most `‖u‖ · λ` when every `v (M I J) ≤ λ`. -/
lemma val_sum_le (v : Valuation F Γ₀) {ι : Type*} [Fintype ι] (u : ι → F) (x : ι → F) {lam : Γ₀}
    (hx : ∀ I, v (x I) ≤ lam) : v (∑ I, u I * x I) ≤ nv v u * lam :=
  Valuation.map_sum_le v fun I _ => by
    rw [Valuation.map_mul]; exact mul_le_mul' (le_nv v u I) (hx I)

/-! ## One step along the orbit -/

/-- **Forward step**: `v c · ‖u‖' ≤ ‖u‖ · v (pₙ)⁻¹`, where `v' = v ∘ σ`. -/
theorem step_fwd (v v' : Valuation F Γ₀) (hsh : ∀ x, v (σF x) = v' x) {P : SkewPolynomial F} {n s : ℕ}
    (hint : ∀ i, v (P.coeff i) ≤ 1) (hpn : P.coeff n ≠ 0) {c : F} {u : Incr s n → F}
    (hsol : IsSol P n s c u) : v c * nv v' u ≤ nv v u * (v (P.coeff n))⁻¹ :=
  mul_nv_le v' u fun J => by
    rw [← hsh, ← Valuation.map_mul, ← hsol J]
    exact val_sum_le v u _ fun I => val_wedge_comp_le v P n s hint hpn I J

/-- **Backward step**: `‖u‖ ≤ v c · ‖u‖' · v (p₀)⁻¹`, where `v' = v ∘ σ`. -/
theorem step_bwd (v v' : Valuation F Γ₀) (hsh : ∀ x, v (σF x) = v' x) {P : SkewPolynomial F} {m s : ℕ}
    (hint : ∀ i, v (P.coeff i) ≤ 1) (h0 : P.coeff 0 ≠ 0) (hpn : P.coeff (m + 1) ≠ 0) {c : F}
    {u : Incr s (m + 1) → F} (hsol : IsSol P (m + 1) s c u) :
    nv v u ≤ v c * nv v' u * (v (P.coeff 0))⁻¹ :=
  nv_le v u fun I => by
    rw [isSol_back h0 hpn hsol I, Valuation.map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have h := val_sum_le v (fun J => σF (u J)) _ fun J => val_wedge_compInv_le v P (m + 1) s hint h0 J I
    have hn : nv v (fun J => σF (u J)) = nv v' u := by simp only [nv, hsh]
    rwa [hn] at h

/-! ## Along the orbit -/

/-- The data of one orbit: the family `v`, and a window `[a, b]` outside which `p₀`, `pₙ` and `c` are units.
(The coefficients are integral everywhere on the orbit: `P` has polynomial coefficients.) -/
structure OrbitData (v : ℤ → Valuation F Γ₀) (P : SkewPolynomial F) (m : ℕ) (a b : ℤ) (c : F) : Prop where
  shift : ∀ j x, v j (σF x) = v (j + 1) x
  int : ∀ j i, v j (P.coeff i) ≤ 1
  p0 : P.coeff 0 ≠ 0
  pn : P.coeff (m + 1) ≠ 0
  c0 : c ≠ 0
  out : ∀ j, (j < a ∨ b < j) → v j (P.coeff 0) = 1 ∧ v j (P.coeff (m + 1)) = 1 ∧ v j c = 1

variable {v : ℤ → Valuation F Γ₀} {P : SkewPolynomial F} {m s : ℕ} {a b : ℤ} {c : F}
  {u : Incr s (m + 1) → F}

/-- Outside the window the norm does not change. -/
lemma nv_succ_eq (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (j : ℤ) (hj : j < a ∨ b < j) :
    nv (v (j + 1)) u = nv (v j) u := by
  obtain ⟨h0, hn, hc⟩ := hd.out j hj
  have f := step_fwd (v j) (v (j + 1)) (hd.shift j) (hd.int j) hd.pn hsol
  have bk := step_bwd (v j) (v (j + 1)) (hd.shift j) (hd.int j) hd.p0 hd.pn hsol
  rw [hc, hn, one_mul, inv_one, mul_one] at f
  rw [hc, h0, one_mul, inv_one, mul_one] at bk
  exact le_antisymm f bk

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- Far away from `0` (finitely many poles and zeros) the norm of a nonzero `u` is `1`. -/
lemma nv_far (hu : ∃ I, u I ≠ 0) {M : ℕ} (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1)
    (j : ℤ) (hj : (M : ℤ) ≤ |j|) : nv (v j) u = 1 := by
  refine le_antisymm (nv_le _ u fun I => ?_) ?_
  · by_cases h : u I = 0
    · rw [h, Valuation.map_zero]; exact zero_le
    · exact (hfin I h j hj).le
  · obtain ⟨I, hI⟩ := hu
    rw [← hfin I hI j hj]; exact le_nv _ u I

/-- **`‖u‖_a = 1`** at the left end of the window. -/
theorem nv_eq_one_left (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) {M : ℕ}
    (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1) : nv (v a) u = 1 := by
  have key : ∀ t : ℕ, nv (v (a - t)) u = nv (v a) u := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih, show a - (t : ℤ) = (a - ((t + 1 : ℕ) : ℤ)) + 1 by push_cast; ring]
      exact (nv_succ_eq hd hsol _ (Or.inl (by push_cast; omega))).symm
  have h1 := le_abs_self a
  rw [← key (M + a.natAbs)]
  exact nv_far hu hfin _ (by rw [abs_of_nonpos (by push_cast; omega)]; push_cast; omega)

/-- **`‖u‖_{b+1} = 1`** past the right end of the window. -/
theorem nv_eq_one_right (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) {M : ℕ}
    (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1) : nv (v (b + 1)) u = 1 := by
  have key : ∀ t : ℕ, nv (v (b + 1 + t)) u = nv (v (b + 1)) u := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih, show b + 1 + ((t + 1 : ℕ) : ℤ) = (b + 1 + t) + 1 by push_cast; ring]
      exact nv_succ_eq hd hsol _ (Or.inr (by omega))
  have h1 := neg_abs_le b
  rw [← key (M + b.natAbs)]
  exact nv_far hu hfin _ (by rw [abs_of_nonneg (by push_cast; omega)]; push_cast; omega)

/-- **Pole bound from the left**: `(∏_{i < t} v (a+i) c) · ‖u‖_{a+t} ≤ ∏_{i < t} v (a+i) (pₙ)⁻¹`, i.e.
`ord_{a+t} u ≥ -∑_{i<t} ord_{a+i} pₙ + ∑_{i<t} ord_{a+i} c` (the certificate's `dL`, shifted by the growth). -/
theorem pole_left (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (ha : nv (v a) u = 1) (t : ℕ) :
    (∏ i ∈ range t, v (a + i) c) * nv (v (a + t)) u ≤ ∏ i ∈ range t, (v (a + i) (P.coeff (m + 1)))⁻¹ := by
  induction t with
  | zero => simp [ha]
  | succ t ih =>
    have f := step_fwd (v (a + t)) (v (a + t + 1)) (hd.shift (a + t)) (hd.int (a + t)) hd.pn hsol
    rw [prod_range_succ, prod_range_succ, show a + ((t + 1 : ℕ) : ℤ) = a + t + 1 by push_cast; ring,
      mul_assoc]
    calc (∏ i ∈ range t, v (a + i) c) * (v (a + t) c * nv (v (a + t + 1)) u)
        ≤ (∏ i ∈ range t, v (a + i) c) * (nv (v (a + t)) u * (v (a + t) (P.coeff (m + 1)))⁻¹) :=
          mul_le_mul_right f _
      _ = ((∏ i ∈ range t, v (a + i) c) * nv (v (a + t)) u) * (v (a + t) (P.coeff (m + 1)))⁻¹ :=
          (mul_assoc _ _ _).symm
      _ ≤ (∏ i ∈ range t, (v (a + i) (P.coeff (m + 1)))⁻¹) * (v (a + t) (P.coeff (m + 1)))⁻¹ :=
          mul_le_mul_left ih _

/-- **Pole bound from the right**: `‖u‖_{b+1-t} ≤ ∏_{i < t} v (b-i) c · v (b-i) (p₀)⁻¹`, i.e.
`ord_{b+1-t} u ≥ -∑_{i<t} ord_{b-i} p₀ + ∑_{i<t} ord_{b-i} c` (the certificate's `dR`). -/
theorem pole_right (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (hb : nv (v (b + 1)) u = 1)
    (t : ℕ) : nv (v (b + 1 - t)) u ≤ ∏ i ∈ range t, (v (b - i) c * (v (b - i) (P.coeff 0))⁻¹) := by
  induction t with
  | zero => simp [hb]
  | succ t ih =>
    have bk := step_bwd (v (b - t)) (v (b - t + 1)) (hd.shift (b - t)) (hd.int (b - t)) hd.p0 hd.pn hsol
    rw [prod_range_succ, show b + 1 - ((t + 1 : ℕ) : ℤ) = b - t by push_cast; ring]
    rw [show b - (t : ℤ) + 1 = b + 1 - t by ring] at bk
    calc nv (v (b - t)) u ≤ v (b - t) c * nv (v (b + 1 - t)) u * (v (b - t) (P.coeff 0))⁻¹ := bk
      _ = nv (v (b + 1 - t)) u * (v (b - t) c * (v (b - t) (P.coeff 0))⁻¹) := by
          rw [mul_comm (v (b - t) c), mul_assoc]
      _ ≤ (∏ i ∈ range t, (v (b - i) c * (v (b - i) (P.coeff 0))⁻¹)) *
            (v (b - t) c * (v (b - t) (P.coeff 0))⁻¹) := mul_le_mul_left ih _

/-! ## Growth: the iterated system and unimodular transfers -/

/-- `c_m = c · σ(c) ⋯ σ^{m-1}(c)`. -/
noncomputable def cprod (c : F) : ℕ → F
  | 0 => 1
  | m + 1 => c * σF (cprod c m)

/-- **The iterated system**: `c_m · σᵐ(u J) = ∑_I u I · Λˢ(Φ_m)_{I,J}` with `Φ_m = dmat P n m`. -/
theorem isSol_iter {n : ℕ} {u : Incr s n → F} (hsol : IsSol P n s c u) (k : ℕ) (J : Incr s n) :
    cprod c k * (σF^[k] (u J)) = ∑ I, u I * wedgeMat (dmat P n k) s I J := by
  classical
  induction k generalizing J with
  | zero =>
    simp only [cprod, Function.iterate_zero, id, one_mul, dmat, wedgeMat_one, Matrix.one_apply]
    simp
  | succ k ih =>
    rw [dmat, wedgeMat_mul, ← wedgeMat_map]
    simp only [Matrix.mul_apply, Matrix.map_apply, mul_sum]
    rw [sum_comm]
    have : ∀ K, ∑ I, u I * (wedgeMat (comp P n) s I K * σF (wedgeMat (dmat P n k) s K J)) =
        c * σF (u K) * σF (wedgeMat (dmat P n k) s K J) := fun K => by
      rw [← hsol K, sum_mul]; exact sum_congr rfl fun I _ => by ring
    simp_rw [this]
    rw [cprod, Function.iterate_succ_apply']
    calc c * σF (cprod c k) * σF (σF^[k] (u J)) = c * σF (cprod c k * σF^[k] (u J)) := by
          rw [map_mul, mul_assoc]
      _ = c * σF (∑ I, u I * wedgeMat (dmat P n k) s I J) := by rw [ih J]
      _ = ∑ K, c * σF (u K) * σF (wedgeMat (dmat P n k) s K J) := by
          rw [map_sum, mul_sum]
          exact sum_congr rfl fun K _ => by rw [map_mul, mul_assoc]

/-- `v j (σᵏ x) = v (j + k) x`. -/
lemma val_iterate (hsh : ∀ j x, v j (σF x) = v (j + 1) x) (k : ℕ) (j : ℤ) (x : F) :
    v j (σF^[k] x) = v (j + k) x := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hsh, ih, show j + 1 + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) by push_cast; ring]

/-- `v j (c_k) = ∏_{i<k} v (j+i) c`. -/
lemma val_cprod (hsh : ∀ j x, v j (σF x) = v (j + 1) x) (k : ℕ) (j : ℤ) :
    v j (cprod c k) = ∏ i ∈ range k, v (j + i) c := by
  induction k generalizing j with
  | zero => simp [cprod]
  | succ k ih =>
    rw [cprod, Valuation.map_mul, hsh, ih, prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
    rw [mul_comm]
    congr 1
    exact prod_congr rfl fun i _ => by rw [show j + 1 + (i : ℤ) = j + ((i : ℤ) + 1) by ring]

/-- A transfer matrix is **unimodular** at `v`: integral entries and unit determinant. -/
def Unimod (w : Valuation F Γ₀) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j, w (M i j) ≤ 1) ∧ w M.det = 1

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- Minors of an integral matrix are integral. -/
lemma val_wedge_le_one (w : Valuation F Γ₀) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (h : ∀ i j, w (M i j) ≤ 1)
    (s : ℕ) (I J : Incr s n) : w (wedgeMat M s I J) ≤ 1 := by
  classical
  have := val_det_le_prod w (M.submatrix I.1 J.1) (fun _ => 1) fun a t => h _ _
  rw [prod_const_one] at this
  exact this

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- The inverse of a unimodular matrix is integral. -/
lemma val_inv_le_one (w : Valuation F Γ₀) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (hM : Unimod w M) (i j : Fin n) :
    w (M⁻¹ i j) ≤ 1 := by
  classical
  have hdet : M.det ≠ 0 := fun h => by have := hM.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Valuation.map_mul, map_inv₀, hM.2,
    inv_one, one_mul, Matrix.adjugate_apply]
  refine le_trans (val_det_le_prod w _ (fun _ => 1) fun a t => ?_) (by simp)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hM.1 a t

/-- **Growth `0` from a unimodular transfer.**  If the transfer over `[a, a + w)` (a range containing the window)
is unimodular at `v a`, a nonzero solution with finitely many poles and zeros on the orbit forces
`∏_{i < w} v (a + i) c = 1`. -/
theorem growth_eq_one (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) {M : ℕ}
    (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1) (w : ℕ) (hw : b + 1 ≤ a + w)
    (hU : Unimod (v a) (dmat P (m + 1) w)) : ∏ i ∈ range w, v (a + i) c = 1 := by
  classical
  have ha := nv_eq_one_left hd hsol hu hfin
  -- `nv (v (a + w)) u = 1`: `a + w` is at or past `b + 1`
  have haw : nv (v (a + w)) u = 1 := by
    have key : ∀ t : ℕ, nv (v (b + 1 + t)) u = nv (v (b + 1)) u := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [← ih, show b + 1 + ((t + 1 : ℕ) : ℤ) = (b + 1 + t) + 1 by push_cast; ring]
        exact nv_succ_eq hd hsol _ (Or.inr (by omega))
    rw [show a + (w : ℤ) = b + 1 + ((a + w - (b + 1)).toNat : ℕ) by rw [Int.toNat_of_nonneg (by omega)]; omega,
      key, nv_eq_one_right hd hsol hu hfin]
  have hΦ := hU
  set Φ := dmat P (m + 1) w
  have hc : v a (cprod c w) = ∏ i ∈ range w, v (a + i) c := val_cprod hd.shift w a
  refine le_antisymm ?_ ?_
  · -- forward: `v a (c_w) · ‖u‖_{a+w} ≤ ‖u‖_a`
    have : v a (cprod c w) * nv (v (a + w)) u ≤ nv (v a) u * 1 := mul_nv_le _ u fun J => by
      rw [← val_iterate hd.shift, ← Valuation.map_mul, isSol_iter hsol w J]
      exact val_sum_le (v a) u _ fun I => val_wedge_le_one (v a) Φ hΦ.1 s I J
    rwa [haw, ha, mul_one, mul_one, hc] at this
  · -- backward: `‖u‖_a ≤ v a (c_w) · ‖u‖_{a+w}`
    have hdet : IsUnit Φ.det := by
      refine isUnit_iff_ne_zero.2 fun h => ?_
      have := hΦ.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
    have hinv := Matrix.mul_nonsing_inv Φ hdet
    have e : ∀ J, ∑ I, u I * wedgeMat Φ s I J = cprod c w * σF^[w] (u J) := fun J =>
      (isSol_iter hsol w J).symm
    have : nv (v a) u ≤ v a (cprod c w) * (nv (v (a + w)) u * 1) := nv_le _ u fun I' => by
      rw [sum_wedge_inv Φ Φ⁻¹ hinv u I']
      simp_rw [e, mul_assoc, ← mul_sum]
      rw [Valuation.map_mul]
      refine mul_le_mul_right ?_ _
      have h := val_sum_le (v a) (fun J => σF^[w] (u J)) _ fun J =>
        val_wedge_le_one (v a) Φ⁻¹ (val_inv_le_one (v a) Φ hΦ) s J I'
      have hn : nv (v a) (fun J => σF^[w] (u J)) = nv (v (a + w)) u := by
        simp only [nv, val_iterate hd.shift]
      rwa [hn] at h
    rwa [ha, haw, mul_one, mul_one, hc] at this

/-! ## Unimodular transfers: the certificate check, regular points, composition -/

/-- `det Φ_{k+1} = det C · σ(det Φ_k)`. -/
lemma det_dmat_succ (P : SkewPolynomial F) (n k : ℕ) :
    (dmat P n (k + 1)).det = (comp P n).det * σF (dmat P n k).det := by
  rw [dmat, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- `v (det C) = v p₀ / v pₙ`. -/
lemma val_det_comp (w : Valuation F Γ₀) (P : SkewPolynomial F) (m : ℕ) :
    w (comp P (m + 1)).det = w (P.coeff 0) / w (P.coeff (m + 1)) := by
  rw [det_comp, Valuation.map_mul, map_pow, Valuation.map_neg, Valuation.map_one, one_pow, one_mul, map_div₀]

/-- `v j (det Φ_k) · ∏_{i<k} v (j+i) pₙ = ∏_{i<k} v (j+i) p₀`. -/
lemma val_det_dmat (hsh : ∀ j x, v j (σF x) = v (j + 1) x) (hpn : P.coeff (m + 1) ≠ 0) (k : ℕ) (j : ℤ) :
    v j (dmat P (m + 1) k).det * ∏ i ∈ range k, v (j + i) (P.coeff (m + 1)) =
      ∏ i ∈ range k, v (j + i) (P.coeff 0) := by
  induction k generalizing j with
  | zero => simp [dmat]
  | succ k ih =>
    have hn : v j (P.coeff (m + 1)) ≠ 0 := (Valuation.ne_zero_iff _).2 hpn
    rw [det_dmat_succ, Valuation.map_mul, hsh, val_det_comp, prod_range_succ', prod_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
    have e : ∀ f : ℤ → Γ₀, ∏ i ∈ range k, f (j + (i + 1 : ℤ)) = ∏ i ∈ range k, f (j + 1 + i) :=
      fun f => prod_congr rfl fun i _ => by rw [show j + ((i : ℤ) + 1) = j + 1 + i by ring]
    rw [e (fun t => v t (P.coeff (m + 1))), e (fun t => v t (P.coeff 0)), ← ih (j + 1)]
    rw [div_eq_mul_inv]
    calc v j (P.coeff 0) * (v j (P.coeff (m + 1)))⁻¹ * v (j + 1) (dmat P (m + 1) k).det *
          ((∏ i ∈ range k, v (j + 1 + i) (P.coeff (m + 1))) * v j (P.coeff (m + 1)))
        = v (j + 1) (dmat P (m + 1) k).det * (∏ i ∈ range k, v (j + 1 + i) (P.coeff (m + 1))) *
            v j (P.coeff 0) * ((v j (P.coeff (m + 1)))⁻¹ * v j (P.coeff (m + 1))) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = _ := by rw [inv_mul_cancel₀ hn, mul_one]

/-- **Unimodularity from the certificate**: if `Δ ≠ 0` and every entry of `Δ · Φ_w` has `v a`-valuation at most
`v a Δ` (the certificate's `N = ∏ (pₙ C)(gⁱ x)` divisible by `π^s`, `s = ord_π Δ`, `Δ = ∏_{i<w} σⁱ(pₙ)`), and the
orders of `p₀` and `pₙ` over the window balance, then `Φ_w` is unimodular at `v a`. -/
theorem unimod_of_cert (hsh : ∀ j x, v j (σF x) = v (j + 1) x) (hpn : P.coeff (m + 1) ≠ 0) (a : ℤ) (w : ℕ)
    (Δ : F) (hΔ : Δ ≠ 0) (hN : ∀ i j, v a (Δ * dmat P (m + 1) w i j) ≤ v a Δ)
    (hsum : ∏ i ∈ range w, v (a + i) (P.coeff 0) = ∏ i ∈ range w, v (a + i) (P.coeff (m + 1))) :
    Unimod (v a) (dmat P (m + 1) w) := by
  have hvΔ : v a Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
  refine ⟨fun i j => ?_, ?_⟩
  · have h := hN i j
    rw [Valuation.map_mul] at h
    calc v a (dmat P (m + 1) w i j) = (v a Δ)⁻¹ * (v a Δ * v a (dmat P (m + 1) w i j)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hvΔ, one_mul]
      _ ≤ (v a Δ)⁻¹ * v a Δ := mul_le_mul_right h _
      _ = 1 := inv_mul_cancel₀ hvΔ
  · have h := val_det_dmat hsh hpn w a
    rw [hsum] at h
    have hX : ∏ i ∈ range w, v (a + i) (P.coeff (m + 1)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => (Valuation.ne_zero_iff _).2 hpn
    exact mul_right_cancel₀ hX (h.trans (one_mul _).symm)

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- Products of unimodular matrices are unimodular. -/
lemma unimod_mul (w : Valuation F Γ₀) {n : ℕ} {A B : Matrix (Fin n) (Fin n) F} (hA : Unimod w A)
    (hB : Unimod w B) : Unimod w (A * B) := by
  refine ⟨fun i j => ?_, by rw [Matrix.det_mul, Valuation.map_mul, hA.2, hB.2, one_mul]⟩
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le w fun t _ => ?_
  rw [Valuation.map_mul]
  calc w (A i t) * w (B t j) ≤ 1 * 1 := mul_le_mul' (hA.1 i t) (hB.1 t j)
    _ = 1 := one_mul 1

/-- Shifting a unimodular matrix along the orbit. -/
lemma unimod_map_sigma (hsh : ∀ j x, v j (σF x) = v (j + 1) x) {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (j : ℤ)
    (hM : Unimod (v (j + 1)) M) : Unimod (v j) (M.map σF) := by
  refine ⟨fun i t => by rw [Matrix.map_apply, hsh]; exact hM.1 i t, ?_⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hsh, hM.2]

omit [MulSemiringAction (Multiplicative ℕ) F] in
/-- At a regular point (`p₀`, `pₙ` units) the companion matrix is unimodular. -/
lemma unimod_comp (w : Valuation F Γ₀) (hint : ∀ i, w (P.coeff i) ≤ 1) (h0 : w (P.coeff 0) = 1)
    (hn : w (P.coeff (m + 1)) = 1) : Unimod w (comp P (m + 1)) := by
  refine ⟨fun i j => ?_, by rw [val_det_comp, h0, hn, div_one]⟩
  simp only [comp, Matrix.of_apply]
  split_ifs
  · simp
  · simp
  · rw [Valuation.map_neg, map_div₀, hn, div_one]; exact hint _

/-- Over regular points the transfer is unimodular. -/
theorem unimod_dmat_regular (hsh : ∀ j x, v j (σF x) = v (j + 1) x) (hint : ∀ j i, v j (P.coeff i) ≤ 1)
    (k : ℕ) (a : ℤ) (hreg : ∀ i : ℕ, i < k → v (a + i) (P.coeff 0) = 1 ∧ v (a + i) (P.coeff (m + 1)) = 1) :
    Unimod (v a) (dmat P (m + 1) k) := by
  induction k generalizing a with
  | zero =>
    refine ⟨fun i j => ?_, by simp [dmat]⟩
    simp only [dmat, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [dmat]
    obtain ⟨h0, hn⟩ := hreg 0 (Nat.succ_pos k)
    simp only [Nat.cast_zero, add_zero] at h0 hn
    refine unimod_mul _ (unimod_comp _ (hint a) h0 hn) (unimod_map_sigma hsh a (ih (a + 1) fun i hi => ?_))
    have := hreg (i + 1) (by omega)
    rwa [show a + ((i + 1 : ℕ) : ℤ) = a + 1 + i by push_cast; ring] at this

/-- The cocycle `Φ_{w₁+w₂} = Φ_{w₁} · σ^{w₁}(Φ_{w₂})`. -/
lemma dmat_add (P : SkewPolynomial F) (n w₁ w₂ : ℕ) :
    dmat P n (w₁ + w₂) = dmat P n w₁ * (dmat P n w₂).map (σF^[w₁]) := by
  induction w₁ with
  | zero => simp [dmat, Matrix.map_id]
  | succ w₁ ih =>
    rw [show w₁ + 1 + w₂ = (w₁ + w₂) + 1 by ring, dmat, dmat, ih, Matrix.map_mul, Matrix.mul_assoc,
      Matrix.map_map, Function.iterate_succ']

/-- Shifting by `σᵏ`. -/
lemma unimod_map_iter (hsh : ∀ j x, v j (σF x) = v (j + 1) x) {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (k : ℕ) (j : ℤ) (hM : Unimod (v (j + k)) M) : Unimod (v j) (M.map (σF^[k])) := by
  induction k generalizing j with
  | zero => simpa [Matrix.map_id] using hM
  | succ k ih =>
    rw [Function.iterate_succ', ← Matrix.map_map]
    exact unimod_map_sigma hsh j (ih (j + 1) (by rwa [show j + 1 + (k : ℤ) = j + ((k + 1 : ℕ) : ℤ) by
      push_cast; ring]))

/-- **Composition**: unimodular over `[a, a+w₁)` and over `[a+w₁, a+w₁+w₂)` gives unimodular over the union. -/
theorem unimod_dmat_add (hsh : ∀ j x, v j (σF x) = v (j + 1) x) (a : ℤ) (w₁ w₂ : ℕ)
    (h₁ : Unimod (v a) (dmat P (m + 1) w₁)) (h₂ : Unimod (v (a + w₁)) (dmat P (m + 1) w₂)) :
    Unimod (v a) (dmat P (m + 1) (w₁ + w₂)) := by
  rw [dmat_add]
  exact unimod_mul _ h₁ (unimod_map_iter hsh w₁ a h₂)

/-- **Extending a unimodular window** by regular points on both sides: the range of `growth_eq_one` can be taken
to contain the support of any given `c` on the orbit. -/
theorem unimod_extend (hsh : ∀ j x, v j (σF x) = v (j + 1) x) (hint : ∀ j i, v j (P.coeff i) ≤ 1) (a : ℤ)
    (l₁ w l₂ : ℕ)
    (hreg : ∀ i : ℕ, (i < l₁ ∨ (l₁ + w ≤ i ∧ i < l₁ + w + l₂)) →
      v (a + i) (P.coeff 0) = 1 ∧ v (a + i) (P.coeff (m + 1)) = 1)
    (hU : Unimod (v (a + l₁)) (dmat P (m + 1) w)) : Unimod (v a) (dmat P (m + 1) (l₁ + w + l₂)) := by
  refine unimod_dmat_add hsh a (l₁ + w) l₂ (unimod_dmat_add hsh a l₁ w
    (unimod_dmat_regular hsh hint l₁ a fun i hi => hreg i (Or.inl hi)) hU)
    (unimod_dmat_regular hsh hint l₂ _ fun i hi => ?_)
  have := hreg (l₁ + w + i) (Or.inr ⟨by omega, by omega⟩)
  rwa [show a + ((l₁ + w + i : ℕ) : ℤ) = a + ((l₁ + w : ℕ) : ℤ) + i by push_cast; ring] at this

/-! ## The crude growth range (non-unimodular windows) -/

/-- **Growth, upper bound on the valuation** (`g_O ≥ -∑ ord pₙ`): `∏_{i<w} v (a+i) c ≤ ∏_{i<w} v (a+i) (pₙ)⁻¹`
for the window `[a, a + w)`, `w = b + 1 - a`. -/
theorem growth_le (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) {M : ℕ}
    (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1) (w : ℕ) (hw : a + w = b + 1) :
    ∏ i ∈ range w, v (a + i) c ≤ ∏ i ∈ range w, (v (a + i) (P.coeff (m + 1)))⁻¹ := by
  have h := pole_left hd hsol (nv_eq_one_left hd hsol hu hfin) w
  rwa [hw, nv_eq_one_right hd hsol hu hfin, mul_one] at h

/-- **Growth, lower bound on the valuation** (`g_O ≤ ∑ ord p₀`): `1 ≤ ∏_{i<w} v (b-i) c · v (b-i) (p₀)⁻¹`. -/
theorem growth_ge (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) {M : ℕ}
    (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1) (w : ℕ) (hw : a + w = b + 1) :
    1 ≤ ∏ i ∈ range w, (v (b - i) c * (v (b - i) (P.coeff 0))⁻¹) := by
  have h := pole_right hd hsol (nv_eq_one_right hd hsol hu hfin) w
  rwa [show b + 1 - (w : ℤ) = a by omega, nv_eq_one_left hd hsol hu hfin] at h

/-! ## Regular points of the orbit, and growth over any range containing the supports -/

/-- Left of the window `u` is regular (and a unit vector): `‖u‖_j = 1` for `j ≤ a`. -/
theorem nv_eq_one_of_le (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) {M : ℕ}
    (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1) (j : ℤ) (hj : j ≤ a) :
    nv (v j) u = 1 := by
  have key : ∀ t : ℕ, nv (v (a - t)) u = nv (v a) u := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih, show a - (t : ℤ) = (a - ((t + 1 : ℕ) : ℤ)) + 1 by push_cast; ring]
      exact (nv_succ_eq hd hsol _ (Or.inl (by push_cast; omega))).symm
  rw [show j = a - ((a - j).toNat : ℕ) by rw [Int.toNat_of_nonneg (by omega)]; omega, key,
    nv_eq_one_left hd hsol hu hfin]

/-- Right of the window `u` is regular: `‖u‖_j = 1` for `j ≥ b + 1`. -/
theorem nv_eq_one_of_ge (hd : OrbitData v P m a b c) (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) {M : ℕ}
    (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1) (j : ℤ) (hj : b + 1 ≤ j) :
    nv (v j) u = 1 := by
  have key : ∀ t : ℕ, nv (v (b + 1 + t)) u = nv (v (b + 1)) u := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← ih, show b + 1 + ((t + 1 : ℕ) : ℤ) = (b + 1 + t) + 1 by push_cast; ring]
      exact nv_succ_eq hd hsol _ (Or.inr (by omega))
  rw [show j = b + 1 + ((j - (b + 1)).toNat : ℕ) by rw [Int.toNat_of_nonneg (by omega)]; omega, key,
    nv_eq_one_right hd hsol hu hfin]

/-- **Growth `0` over any range containing both windows**: `P`'s transfer is unimodular over its window `[a, b]`
(`hU`, e.g. from `unimod_of_cert`), `p₀`, `pₙ` are units outside `[a, b]`, and `c` is a unit outside
`[a', a' + w')` ⊇ `[a, b]`; then `∏_{i<w'} v (a'+i) c = 1`. -/
theorem growth_eq_one_range (hsh : ∀ j x, v j (σF x) = v (j + 1) x) (hint : ∀ j i, v j (P.coeff i) ≤ 1)
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0) (hc0 : c ≠ 0)
    (hP : ∀ j, (j < a ∨ b < j) → v j (P.coeff 0) = 1 ∧ v j (P.coeff (m + 1)) = 1)
    (w : ℕ) (hw : a + w = b + 1) (hU : Unimod (v a) (dmat P (m + 1) w))
    (a' : ℤ) (w' : ℕ) (ha' : a' ≤ a) (hw' : b + 1 ≤ a' + w')
    (hc : ∀ j, (j < a' ∨ a' + w' ≤ j) → v j c = 1)
    (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) {M : ℕ}
    (hfin : ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → v j (u I) = 1) :
    ∏ i ∈ range w', v (a' + i) c = 1 := by
  set l₁ := (a - a').toNat
  set l₂ := (a' + w' - (b + 1)).toNat
  have hl₁ : (l₁ : ℤ) = a - a' := Int.toNat_of_nonneg (by omega)
  have hl₂ : (l₂ : ℤ) = a' + w' - (b + 1) := Int.toNat_of_nonneg (by omega)
  have hw'' : w' = l₁ + w + l₂ := by omega
  have hd : OrbitData v P m a' (a' + w' - 1) c :=
    { shift := hsh, int := hint, p0 := h0, pn := hn, c0 := hc0,
      out := fun j hj => ⟨(hP j (by omega)).1, (hP j (by omega)).2, hc j (by omega)⟩ }
  have hU' : Unimod (v a') (dmat P (m + 1) w') := by
    rw [hw'']
    refine unimod_extend hsh hint a' l₁ w l₂ (fun i hi => hP _ (by omega)) ?_
    rwa [show a' + (l₁ : ℤ) = a by omega]
  exact growth_eq_one hd hsol hu hfin w' (by omega) hU'

end JonesRec.Ore.Sys
