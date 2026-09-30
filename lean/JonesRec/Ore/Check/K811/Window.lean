import JonesRec.Ore.Check.K811.Factor

/-!
# The window: `R • f₂ ≠ 0` for `Â(8_11)` at `q = 2`

`f : ℕ → ℤ[q^±]` is a sequence that `Â(8_11)` annihilates **pointwise from `N = 0`**:
`∑_{i<14} aᵢ(q, qᴺ) f(N + i) = 0` in `ℚ(q)` for every `N` (hypothesis `hAf`; for the coloured Jones polynomials,
`f N = J_{N+1}`, this is the certified q-holonomic recurrence, and is not proved here).  The germ statement
`Â • germQ f = 0` of (M7) follows (`Ahat_smul_germQ`), but it is not enough for a window: a germ is not determined by
finitely many values.

At `q = 2` the recurrence holds pointwise (`ListPoly.spec_pointwise`).  With `D Â₂ = X' R`
(`JonesRec/Ore/Check/K811/Factor.lean`), the sequence `v N = ∑_{i<13} rᵢ(2ᴺ) f₂(N + i)` (whose germ is `R • f₂`)
satisfies `c₀(2ᴺ) v N + c₁(2ᴺ) v (N + 1) = 0` for **every** `N` (`v_rec`), and `c₀(2ᴺ) ≠ 0` for every `N`
(`c0_ne_zero`: for `N ≤ 158` by evaluation, beyond by the `2`-adic valuation `158` of the constant term of `c₀`).  So
one value `v 0 ≠ 0` proves `R • f₂ ≠ 0` (`germ_ne_zero_of_window`).  `v 0` is computed from the table
`f₂ N = J2 N`, `N ≤ 12` (hypothesis `hval`; `J2` in `RData.lean`).

**Headline.**  `Rop_smul_ne_zero f hAf hval : Rop • (fAt 2 f : Gm ℚ) ≠ 0`.
-/

namespace JonesRec.Ore.Check.K811

open Polynomial JonesRec.Ore JonesRec.Ore.ListPoly JonesRec.Ore.DCurv

instance qGeneric_two : QGeneric (2 : ℚ) := QGeneric.of_rat (by norm_num)

instance qGeneric_two' : QGeneric ((2 : ℤ) : ℚ) := QGeneric.of_rat (by norm_num)

/-- The value of an integral polynomial coefficient at `x = gᴺ`, for an integer `g = y`. -/
lemma evq_ιZ1 (g : ℚ) [QGeneric g] (y : ℤ) (hy : (y : ℚ) = g) (a : ℤ[X]) (N : ℕ) :
    evq g N (ιZ1 a) = ((a.eval (y ^ N) : ℤ) : ℚ) := by
  rw [evq, ιZ1_apply, RatFunc.eval_algebraMap]
  subst hy
  simp only [Algebra.algebraMap_self_apply, eval₂_map, RingHomCompTriple.comp_eq]
  rw [show ((y : ℚ) ^ N) = Int.castRingHom ℚ (y ^ N) by simp, eval₂_hom, eq_intCast]

lemma hornerI_eq_headD (l : List ℤ) (y : ℤ) : hornerI l y = l.headD 0 + y * hornerI l.tail y := by
  cases l <;> simp [hornerI]

/-! ## The recurrence at `q = 2` -/

lemma coeffAt_specAt (i N : ℕ) :
    coeffAt 2 (specAt 2 Ahat) i N = ((hornerI (A2 i) (2 ^ N) : ℤ) : ℚ) := by
  rw [coeffAt, coeff_specAt_Ahat, RingEquiv.symm_apply_apply, evq_ιZ1 2 2 (by norm_num),
    eval_polyOfList_int]

lemma coeffAt_Rop (i N : ℕ) :
    coeffAt ((2 : ℤ) : ℚ) Rop i N = ((hornerI (Rl i) (2 ^ N) : ℤ) : ℚ) := by
  rw [coeffAt, coeff_Rop, ιZx, RingEquiv.symm_apply_apply, evq_ιZ1 _ 2 rfl, eval_polyOfList_int]

/-- `D aⱼ = c₀ rⱼ + c₁ rⱼ₋₁(2x)` evaluated at `x = 2ᴺ`. -/
lemma ident_eval (j N : ℕ) :
    hornerI Dl (2 ^ N) * hornerI (A2 j) (2 ^ N) =
      hornerI c0l (2 ^ N) * hornerI (Rl j) (2 ^ N) + hornerI c1l (2 ^ N) * hornerI (Rs j) (2 ^ (N + 1)) := by
  have h := congrArg (eval ((2 : ℤ) ^ N)) (ident j)
  simp only [eval_mul, eval_add, eval_comp, eval_C, eval_X, eval_polyOfList_int] at h
  rwa [show (2 : ℤ) * 2 ^ N = 2 ^ (N + 1) by ring] at h

/-- `v N = ∑_{i<13} rᵢ(2ᴺ) u(N + i)`: the sequence whose germ is `R • u`. -/
noncomputable def vseq (u : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range 13, ((hornerI (Rl i) (2 ^ N) : ℤ) : ℚ) * u (N + i)

lemma Rop_smul (u : ℕ → ℚ) : Rop • (u : Gm ℚ) = ((vseq u : ℕ → ℚ) : Gm ℚ) := by
  rw [smul_germ_apply _ Rop 13 Rop_exactOrd.1 u]
  refine congrArg (fun v : ℕ → ℚ => (v : Gm ℚ)) (funext fun N => ?_)
  simp only [vseq]
  exact Finset.sum_congr rfl fun i _ => by rw [coeffAt_Rop]

/-- The algebra of `v_rec` with the values as variables (so that no tactic compares the data). -/
lemma cast_identity (d a c r c' r' : ℤ) (w : ℚ) (h : d * a = c * r + c' * r') :
    (d : ℚ) * ((a : ℚ) * w) = (c : ℚ) * ((r : ℚ) * w) + (c' : ℚ) * ((r' : ℚ) * w) := by
  have h' := congrArg (fun z : ℤ => (z : ℚ) * w) h
  push_cast at h'
  linear_combination h'

/-- **The first-order recurrence of `v`**, pointwise: if `Â₂` kills `u` at every `N`, then
`c₀(2ᴺ) v N + c₁(2ᴺ) v (N + 1) = 0` at every `N`. -/
theorem v_rec (u : ℕ → ℚ)
    (hpt : ∀ N, ∑ i ∈ Finset.range 14, ((hornerI (A2 i) (2 ^ N) : ℤ) : ℚ) * u (N + i) = 0) (N : ℕ) :
    ((hornerI c0l (2 ^ N) : ℤ) : ℚ) * vseq u N + ((hornerI c1l (2 ^ N) : ℤ) : ℚ) * vseq u (N + 1) = 0 := by
  have h0 : ((hornerI Dl (2 ^ N) : ℤ) : ℚ) *
      ∑ i ∈ Finset.range 14, ((hornerI (A2 i) (2 ^ N) : ℤ) : ℚ) * u (N + i) = 0 := by rw [hpt N, mul_zero]
  rw [Finset.mul_sum] at h0
  have h1 : ∀ i ∈ Finset.range 14, ((hornerI Dl (2 ^ N) : ℤ) : ℚ) * (((hornerI (A2 i) (2 ^ N) : ℤ) : ℚ) * u (N + i)) =
      ((hornerI c0l (2 ^ N) : ℤ) : ℚ) * (((hornerI (Rl i) (2 ^ N) : ℤ) : ℚ) * u (N + i)) +
        ((hornerI c1l (2 ^ N) : ℤ) : ℚ) * (((hornerI (Rs i) (2 ^ (N + 1)) : ℤ) : ℚ) * u (N + i)) := by
    intro i _
    exact cast_identity _ _ _ _ _ _ _ (ident_eval i N)
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h0
  have hv0 : ∑ i ∈ Finset.range 14, ((hornerI (Rl i) (2 ^ N) : ℤ) : ℚ) * u (N + i) = vseq u N := by
    rw [Finset.sum_range_succ, Rl_of_le (le_refl 13)]
    simp [hornerI, vseq]
  have hv1 : ∑ i ∈ Finset.range 14, ((hornerI (Rs i) (2 ^ (N + 1)) : ℤ) : ℚ) * u (N + i) = vseq u (N + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Rs, hornerI, Int.cast_zero, zero_mul, add_zero, vseq]
    exact Finset.sum_congr rfl fun i _ => by rw [show N + (i + 1) = N + 1 + i by ring]
  rw [hv0, hv1] at h0
  exact h0

/-! ## The trailing coefficient `c₀(2ᴺ)` never vanishes -/

/-- `hornerI l (2^(a + i)) ≠ 0` for `i < n`, as a boolean (checked in chunks: one kernel check evaluating many
large values is much slower than several small ones). -/
def allPow2 (l : List ℤ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (hornerI l (Int.ofNat (Nat.pow 2 (a + n))) != 0) && allPow2 l a n

lemma allPow2_spec {l : List ℤ} {a n : ℕ} (h : allPow2 l a n = true) :
    ∀ i < n, hornerI l (2 ^ (a + i)) ≠ 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allPow2, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · simpa using h.1

lemma c0_chunk00 : allPow2 c0l 0 10 = true := by decide +kernel
lemma c0_chunk01 : allPow2 c0l 10 10 = true := by decide +kernel
lemma c0_chunk02 : allPow2 c0l 20 10 = true := by decide +kernel
lemma c0_chunk03 : allPow2 c0l 30 10 = true := by decide +kernel
lemma c0_chunk04 : allPow2 c0l 40 10 = true := by decide +kernel
lemma c0_chunk05 : allPow2 c0l 50 10 = true := by decide +kernel
lemma c0_chunk06 : allPow2 c0l 60 10 = true := by decide +kernel
lemma c0_chunk07 : allPow2 c0l 70 10 = true := by decide +kernel
lemma c0_chunk08 : allPow2 c0l 80 10 = true := by decide +kernel
lemma c0_chunk09 : allPow2 c0l 90 10 = true := by decide +kernel
lemma c0_chunk10 : allPow2 c0l 100 10 = true := by decide +kernel
lemma c0_chunk11 : allPow2 c0l 110 10 = true := by decide +kernel
lemma c0_chunk12 : allPow2 c0l 120 10 = true := by decide +kernel
lemma c0_chunk13 : allPow2 c0l 130 10 = true := by decide +kernel
lemma c0_chunk14 : allPow2 c0l 140 10 = true := by decide +kernel
lemma c0_chunk15 : allPow2 c0l 150 10 = true := by decide +kernel

lemma c0_small (N : ℕ) (hN : N < 160) : hornerI c0l (2 ^ N) ≠ 0 := by
  have hs : ∀ k < 16, allPow2 c0l (10 * k) 10 = true := by
    intro k hk
    interval_cases k
    · exact c0_chunk00
    · exact c0_chunk01
    · exact c0_chunk02
    · exact c0_chunk03
    · exact c0_chunk04
    · exact c0_chunk05
    · exact c0_chunk06
    · exact c0_chunk07
    · exact c0_chunk08
    · exact c0_chunk09
    · exact c0_chunk10
    · exact c0_chunk11
    · exact c0_chunk12
    · exact c0_chunk13
    · exact c0_chunk14
    · exact c0_chunk15
  have := allPow2_spec (hs (N / 10) (by omega)) (N % 10) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

lemma c0_head : c0l.headD 0 % 2 ^ 159 ≠ 0 := by decide +kernel

/-- **`c₀(2ᴺ) ≠ 0` for every `N`.** -/
theorem c0_ne_zero (N : ℕ) : hornerI c0l (2 ^ N) ≠ 0 := by
  rcases Nat.lt_or_ge N 159 with hN | hN
  · exact c0_small N (by omega)
  · intro h0
    rw [hornerI_eq_headD] at h0
    have hdvd : (2 : ℤ) ^ N ∣ c0l.headD 0 := ⟨-hornerI c0l.tail (2 ^ N), by linarith⟩
    exact c0_head (Int.emod_eq_zero_of_dvd ((pow_dvd_pow 2 hN).trans hdvd))

/-! ## The value at `N = 0` -/

lemma v0_table : (∑ i ∈ Finset.range 13, ((hornerI (Rl i) (2 ^ 0) : ℤ) : ℚ) * J2 (0 + i)) ≠ 0 := by
  decide +kernel

/-! ## The window -/

/-- `Â` annihilates `f` pointwise over `ℚ(q)` (the hypothesis of the final theorems). -/
def PointwiseAnn (f : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∀ N, ∑ i ∈ Finset.range 14, coeffAt RatFunc.X Ahat.1 i N * ofLaurent (f (N + i)) = 0

/-- The germ statement `Â • germQ f = 0` of (M7) from the pointwise one. -/
theorem Ahat_smul_germQ (f : ℕ → LaurentPolynomial ℤ) (hAf : PointwiseAnn f) : Ahat.1 • germQ f = 0 :=
  smul_germQ_eq_zero_of_pointwise f Ahat.1 14 Ahat_exactOrd.1 hAf

/-- `Â₂` kills `f₂` at every `N`. -/
theorem spec_rec (f : ℕ → LaurentPolynomial ℤ) (hAf : PointwiseAnn f) (N : ℕ) :
    ∑ i ∈ Finset.range 14, ((hornerI (A2 i) (2 ^ N) : ℤ) : ℚ) * fAt 2 f (N + i) = 0 := by
  have h := spec_pointwise 2 f Ahat 14 hAf N
  have e : ∀ i ∈ Finset.range 14, coeffAt 2 (specAt 2 Ahat) i N * fAt 2 f (N + i) =
      ((hornerI (A2 i) (2 ^ N) : ℤ) : ℚ) * fAt 2 f (N + i) := fun i _ => by rw [coeffAt_specAt]
  rw [Finset.sum_congr rfl e] at h
  exact h

/-- The window recurrence of `v` in the shape of `germ_ne_zero_of_window`. -/
lemma v_rec' (u : ℕ → ℚ)
    (hpt : ∀ N, ∑ i ∈ Finset.range 14, ((hornerI (A2 i) (2 ^ N) : ℤ) : ℚ) * u (N + i) = 0) (N : ℕ) :
    ∑ i ∈ Finset.range (1 + 1), (fun i N => if i = 0 then ((hornerI c0l (2 ^ N) : ℤ) : ℚ)
      else ((hornerI c1l (2 ^ N) : ℤ) : ℚ)) i N * vseq u (N + i) = 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  beta_reduce
  rw [if_pos (rfl : (0 : ℕ) = 0), if_neg (one_ne_zero : (1 : ℕ) ≠ 0)]
  exact v_rec u hpt N

/-- **The window of `R` at `q = 2`**: if `Â(8_11)` annihilates `f` pointwise and `f(N)(2) = J2 N` for
`N ≤ 12`, then `R • f₂ ≠ 0`. -/
theorem Rop_smul_ne_zero (f : ℕ → LaurentPolynomial ℤ) (hAf : PointwiseAnn f)
    (hval : ∀ N < 13, fAt 2 f N = J2 N) : Rop • (fAt 2 f : Gm ℚ) ≠ 0 := by
  rw [Rop_smul]
  refine germ_ne_zero_of_window (vseq (fAt 2 f)) 1 0
    (fun i N => if i = 0 then ((hornerI c0l (2 ^ N) : ℤ) : ℚ) else ((hornerI c1l (2 ^ N) : ℤ) : ℚ))
    (fun N _ => v_rec' _ (spec_rec f hAf) N) (fun N _ => ?_) 0 le_rfl ?_
  · rw [if_pos (rfl : (0 : ℕ) = 0)]
    exact Int.cast_ne_zero.2 (c0_ne_zero N)
  · have e : ∀ i ∈ Finset.range 13, ((hornerI (Rl i) (2 ^ 0) : ℤ) : ℚ) * fAt 2 f (0 + i) =
        ((hornerI (Rl i) (2 ^ 0) : ℤ) : ℚ) * J2 (0 + i) := fun i hi => by
      rw [hval (0 + i) (by rw [Finset.mem_range] at hi; omega)]
    rw [vseq, Finset.sum_congr rfl e]
    exact v0_table

end JonesRec.Ore.Check.K811
