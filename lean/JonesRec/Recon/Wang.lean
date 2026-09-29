import Mathlib

/-!
# Wang's rational reconstruction

`aj/qhsolve.py` recovers each rational coefficient of a recurrence from its residue `x` modulo `M`, the product of
the primes used, by `ratrec`: the extended Euclidean algorithm on `(M, x mod M)`, stopped at the first remainder
`≤ bound = isqrt (M // 2)`, followed by von zur Gathen–Gerhard's check `gcd(t1, M) = 1` (Modern Computer Algebra,
Theorem 5.26).  This file mirrors that function line for line (`ratrec` below) and proves what the solver relies on;
`aj/test_qhsolve.py` checks the Python against it on fixed inputs (`JonesRec/Recon/Check.lean`).  Mathlib has the
extended gcd (`Int.gcdA`, `Nat.xgcd`) but no rational reconstruction.

* `ratrec_sound`: a success `(a, b)` has `0 < b ≤ bound`, `|a| ≤ bound`, `a ≡ b * x [ZMOD M]`, `b` prime to `M` and
  `gcd(a, b) = 1`; `ratrec_residue`: it represents `x`, i.e. `b * u ≡ 1` and `x ≡ a * u` for some `u`.
* `ratModEq_unique`: two fractions `a / b`, `a' / b'` with the same residue and `2 N D < M` (`|a|, |a'| ≤ N`,
  `|b|, |b'| ≤ D`) are equal, `a * b' = a' * b`.
* `ratrec_complete` (Wang's theorem): if `a ≡ b * x [ZMOD M]` with `|a| ≤ bound`, `0 < b ≤ bound` and
  `Int.gcd a b = 1`, and `2 * bound ^ 2 < M`, then `ratrec x M = some (a, b)`.  The inequality holds for every odd
  `M` (`ratrec_complete_of_odd`), which covers every product of odd primes the solver uses.  It cannot be dropped:
  for `M = 2`, `x = 1` both `1 / 1` and `-1 / 1` meet the other hypotheses (`ratrecUnchecked_complete_needs_bound`).
* **The bug the check fixes.**  `ratrecUnchecked` is the solver's function as it was before the check was added.
  Its successes satisfy `a ≡ b * x` (`ratrecUnchecked_sound`), which is not `a / b ≡ x` when `b` is not invertible
  modulo `M`: `ratrecUnchecked 36 105 = some (3, 3)` although `3 / 3 = 1 ≢ 36` (`ratrecUnchecked_36_105`), while
  `ratrec 36 105 = none` (`ratrec_36_105`).  In the pipeline this needs three or more primes: then `bound > p_i`,
  so `p_i ∣ t1` can happen.  The successes of `ratrec` are exactly those of `ratrecUnchecked` with `b` prime to `M`
  (`ratrec_eq_some`), and Wang's theorem holds for both with the same hypotheses, since `a ≡ b * x` and
  `gcd(a, b) = 1` already force `gcd(b, M) = 1` (`isCoprime_of_modEq`).

The completeness proof is the lattice argument, stated through loop invariants rather than continued fractions.  The
pairs `(r, t)` of the loop all satisfy `r ≡ t * x`; two consecutive ones have determinant `r0 * t1 - r1 * t0 = ± M`,
so every solution `(a, b)` of `a ≡ b * x` is `α (r0, t0) + β (r1, t1)` with integers `α, β` (`LoopInv.combo`).  At
the stopping index `r1 ≤ bound < r0`, and the alternating signs of the `t`'s force `α = 0` for a small solution
(`LoopInv.parallel`); coprimality then forces `β = ± 1`.
-/

namespace JonesRec.Recon

/-- `bound = isqrt (M // 2)`, as in `aj/qhsolve.py`. -/
def ratrecBound (M : ℤ) : ℕ := Nat.sqrt (M / 2).toNat

/-- The `while r1 > bound` loop of `ratrecUnchecked`: one step replaces `(r0, r1, t0, t1)` by
`(r1, r0 - qq * r1, t1, t0 - qq * t1)` with `qq = r0 // r1`.  While the loop runs, `r1 > bound ≥ 0`, so Lean's `/`
is Python's floor division there, and `r1` strictly decreases (the new `r1` is `r0 % r1`). -/
def eeaLoop (bound : ℕ) (r0 r1 t0 t1 : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if (bound : ℤ) < r1 then
    eeaLoop bound r1 (r0 - r0 / r1 * r1) t1 (t0 - r0 / r1 * t1)
  else (r0, r1, t0, t1)
termination_by r1.toNat
decreasing_by
  have h1 : 0 < r1 := by omega
  have := Int.emod_lt_of_pos r0 h1
  have := Int.emod_nonneg r0 h1.ne'
  have e : r0 - r0 / r1 * r1 = r0 % r1 := by rw [Int.emod_def]; ring
  rw [e]; omega

/-- Rational reconstruction WITHOUT the coprimality check: `aj/qhsolve.py`'s `ratrec` as it was before the check
was added, kept to record the bug (`ratrecUnchecked_36_105`) and because the proofs about `ratrec` go through it.
`some (num, den)` with `|num|, den ≤ isqrt (M // 2)`, or `none`; a success need not represent `x`. -/
def ratrecUnchecked (x M : ℤ) : Option (ℤ × ℤ) :=
  let bound := ratrecBound M
  let s := eeaLoop bound M (x % M) 0 1
  let r1 := s.2.1
  let t1 := s.2.2.2
  if t1 = 0 ∨ (bound : ℤ) < |t1| then none
  else if t1 < 0 then some (-r1, -t1) else some (r1, t1)

/-! ## The loop -/

theorem eeaLoop_of_lt {B : ℕ} {r0 r1 t0 t1 : ℤ} (h : (B : ℤ) < r1) :
    eeaLoop B r0 r1 t0 t1 = eeaLoop B r1 (r0 - r0 / r1 * r1) t1 (t0 - r0 / r1 * t1) := by
  rw [eeaLoop, if_pos h]

theorem eeaLoop_of_le {B : ℕ} {r0 r1 t0 t1 : ℤ} (h : r1 ≤ B) :
    eeaLoop B r0 r1 t0 t1 = (r0, r1, t0, t1) := by
  rw [eeaLoop, if_neg (not_lt.mpr h)]

/-- Loop induction: a property of the state that one step preserves holds at the exit, where `r1 ≤ bound`. -/
theorem eeaLoop_induction (B : ℕ) (P : ℤ → ℤ → ℤ → ℤ → Prop)
    (step : ∀ r0 r1 t0 t1, (B : ℤ) < r1 → P r0 r1 t0 t1 →
      P r1 (r0 - r0 / r1 * r1) t1 (t0 - r0 / r1 * t1)) :
    ∀ r0 r1 t0 t1, P r0 r1 t0 t1 →
      P (eeaLoop B r0 r1 t0 t1).1 (eeaLoop B r0 r1 t0 t1).2.1 (eeaLoop B r0 r1 t0 t1).2.2.1
        (eeaLoop B r0 r1 t0 t1).2.2.2 ∧ (eeaLoop B r0 r1 t0 t1).2.1 ≤ B := by
  intro r0 r1 t0 t1 h
  induction r0, r1, t0, t1 using eeaLoop.induct B with
  | case1 r0 r1 t0 t1 hlt ih =>
    rw [eeaLoop_of_lt hlt]; exact ih (step _ _ _ _ hlt h)
  | case2 r0 r1 t0 t1 hle =>
    rw [eeaLoop_of_le (not_lt.mp hle)]; exact ⟨h, not_lt.mp hle⟩

/-- The invariants of the Euclidean loop on `(M, x mod M)` with stopping bound `B`. -/
structure LoopInv (M x : ℤ) (B : ℕ) (r0 r1 t0 t1 : ℤ) : Prop where
  cong0 : M ∣ r0 - t0 * x
  cong1 : M ∣ r1 - t1 * x
  det : r0 * t1 - r1 * t0 = M ∨ r0 * t1 - r1 * t0 = -M
  sign : t0 * t1 ≤ 0
  r1_nonneg : 0 ≤ r1
  r0_gt : (B : ℤ) < r0

theorem LoopInv.init {M x : ℤ} {B : ℕ} (hM : (B : ℤ) < M) : LoopInv M x B M (x % M) 0 1 := by
  have hM0 : M ≠ 0 := by omega
  refine ⟨by simp, ?_, Or.inl (by ring), by simp, Int.emod_nonneg x hM0, hM⟩
  have : x % M - 1 * x = -(M * (x / M)) := by rw [Int.emod_def]; ring
  rw [this]; exact (dvd_mul_right M _).neg_right

theorem LoopInv.step {M x : ℤ} {B : ℕ} {r0 r1 t0 t1 : ℤ} (h : LoopInv M x B r0 r1 t0 t1)
    (hlt : (B : ℤ) < r1) : LoopInv M x B r1 (r0 - r0 / r1 * r1) t1 (t0 - r0 / r1 * t1) := by
  obtain ⟨c0, c1, hd, hs, _, hr0⟩ := h
  have hr1 : 0 < r1 := by omega
  have hq : 0 ≤ r0 / r1 := Int.ediv_nonneg (by omega) hr1.le
  refine ⟨c1, ?_, ?_, ?_, ?_, hlt⟩
  · have : r0 - r0 / r1 * r1 - (t0 - r0 / r1 * t1) * x = (r0 - t0 * x) - r0 / r1 * (r1 - t1 * x) := by ring
    rw [this]; exact dvd_sub c0 (dvd_mul_of_dvd_right c1 _)
  · have : r1 * (t0 - r0 / r1 * t1) - (r0 - r0 / r1 * r1) * t1 = -(r0 * t1 - r1 * t0) := by ring
    rw [this]; rcases hd with hd | hd <;> rw [hd]
    · exact Or.inr rfl
    · exact Or.inl (neg_neg M)
  · have : t1 * (t0 - r0 / r1 * t1) = t0 * t1 - r0 / r1 * (t1 * t1) := by ring
    rw [this]; nlinarith [mul_self_nonneg t1]
  · have e : r0 - r0 / r1 * r1 = r0 % r1 := by rw [Int.emod_def]; ring
    rw [e]; exact Int.emod_nonneg r0 hr1.ne'

/-- The state at the exit of `ratrecUnchecked`'s loop satisfies the invariants and has `r1 ≤ bound`. -/
theorem eeaLoop_inv {M x : ℤ} {B : ℕ} (hM : (B : ℤ) < M) :
    LoopInv M x B (eeaLoop B M (x % M) 0 1).1 (eeaLoop B M (x % M) 0 1).2.1
      (eeaLoop B M (x % M) 0 1).2.2.1 (eeaLoop B M (x % M) 0 1).2.2.2 ∧
    (eeaLoop B M (x % M) 0 1).2.1 ≤ B :=
  eeaLoop_induction B (LoopInv M x B) (fun _ _ _ _ hlt h => h.step hlt) _ _ _ _ (LoopInv.init hM)

/-! ## The bound -/

theorem ratrecBound_sq_le {M : ℤ} (hM : 0 ≤ M) : 2 * (ratrecBound M : ℤ) ^ 2 ≤ M := by
  have h := Nat.sqrt_le' (M / 2).toNat
  have h' : (((Nat.sqrt (M / 2).toNat) ^ 2 : ℕ) : ℤ) ≤ ((M / 2).toNat : ℤ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg (by omega)] at h'
  push_cast at h'
  unfold ratrecBound; omega

theorem ratrecBound_sq_lt_of_odd {M : ℤ} (hM : 0 ≤ M) (hodd : Odd M) :
    2 * (ratrecBound M : ℤ) ^ 2 < M := by
  have h := Nat.sqrt_le' (M / 2).toNat
  have h' : (((Nat.sqrt (M / 2).toNat) ^ 2 : ℕ) : ℤ) ≤ ((M / 2).toNat : ℤ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg (by omega)] at h'
  push_cast at h'
  obtain ⟨k, rfl⟩ := hodd
  unfold ratrecBound; omega

theorem ratrecBound_lt {M : ℤ} (hM : 0 < M) : (ratrecBound M : ℤ) < M := by
  have h := ratrecBound_sq_le hM.le
  nlinarith [sq_nonneg ((ratrecBound M : ℤ) - 1)]


/-! ## The lattice argument at the exit -/

/-- Every solution of `a ≡ b * x` is an integer combination of the two current pairs `(r0, t0)`, `(r1, t1)`: they are
a basis of the lattice `{(u, v) | u ≡ v * x [ZMOD M]}`, because their determinant is `± M`. -/
theorem LoopInv.combo {M x a b : ℤ} {B : ℕ} {r0 r1 t0 t1 : ℤ} (h : LoopInv M x B r0 r1 t0 t1)
    (hM : M ≠ 0) (hab : M ∣ a - b * x) :
    ∃ α β : ℤ, a = α * r0 + β * r1 ∧ b = α * t0 + β * t1 := by
  have hP : M ∣ a * t1 - b * r1 := by
    have : a * t1 - b * r1 = (a - b * x) * t1 - b * (r1 - t1 * x) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hab _) (dvd_mul_of_dvd_right h.cong1 _)
  have hQ : M ∣ a * t0 - b * r0 := by
    have : a * t0 - b * r0 = (a - b * x) * t0 - b * (r0 - t0 * x) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hab _) (dvd_mul_of_dvd_right h.cong0 _)
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  rcases h.det with hD | hD
  · refine ⟨p, -q, mul_right_cancel₀ hM ?_, mul_right_cancel₀ hM ?_⟩
    · linear_combination (-a) * hD + r0 * hp - r1 * hq
    · linear_combination (-b) * hD + t0 * hp - t1 * hq
  · refine ⟨-p, q, mul_right_cancel₀ hM ?_, mul_right_cancel₀ hM ?_⟩
    · linear_combination a * hD - r0 * hp + r1 * hq
    · linear_combination b * hD - t0 * hp + t1 * hq

/-- The heart of Wang's theorem: at the exit (`r1 ≤ B < r0`), a small solution cannot use `(r0, t0)` with a positive
coefficient.  A non-negative `β` would make `a ≥ r0 > B`; a negative one makes `α t0` and `β t1` of one sign, so
`|t1| ≤ |b| ≤ B`, and then `a t1 - b r1 = α (r0 t1 - r1 t0)` is at least `M` in size and at most `2 B ^ 2`. -/
theorem LoopInv.not_combo_pos {M x a b α β : ℤ} {B : ℕ} {r0 r1 t0 t1 : ℤ}
    (h : LoopInv M x B r0 r1 t0 t1) (hstop : r1 ≤ B) (hM2 : 2 * (B : ℤ) ^ 2 < M)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hA : a = α * r0 + β * r1) (hB : b = α * t0 + β * t1)
    (hα : 0 < α) : False := by
  obtain ⟨-, -, hd, hs, hr1, hr0⟩ := h
  have hB0 : (0 : ℤ) ≤ B := by positivity
  have hα1 : 0 ≤ α - 1 := by omega
  rcases le_or_gt 0 β with hβ | hβ
  · have : r0 ≤ a := by
      rw [hA]; nlinarith [mul_nonneg hα1 (hB0.trans hr0.le), mul_nonneg hβ hr1]
    linarith [le_abs_self a]
  · have hβ1 : 0 ≤ -β - 1 := by omega
    have ht : |t1| ≤ |b| := by
      rcases lt_trichotomy t1 0 with h1 | h1 | h1
      · have ht0 : 0 ≤ t0 := by
          by_contra hc; push Not at hc; nlinarith [mul_pos_of_neg_of_neg hc h1]
        calc |t1| = -t1 := abs_of_neg h1
          _ ≤ b := by rw [hB]; nlinarith [mul_nonneg hα1 ht0, mul_nonneg hβ1 (neg_nonneg.2 h1.le)]
          _ ≤ |b| := le_abs_self b
      · simp [h1]
      · have ht0 : t0 ≤ 0 := by
          by_contra hc; push Not at hc; nlinarith [mul_pos hc h1]
        calc |t1| = t1 := abs_of_pos h1
          _ ≤ -b := by rw [hB]; nlinarith [mul_nonneg hα1 (neg_nonneg.2 ht0), mul_nonneg hβ1 h1.le]
          _ ≤ |b| := neg_le_abs b
    have hM0 : 0 < M := by nlinarith
    have hP : a * t1 - b * r1 = α * (r0 * t1 - r1 * t0) := by rw [hA, hB]; ring
    have hbig : M ≤ |a * t1 - b * r1| := by
      rw [hP, abs_mul, abs_of_pos hα]
      rcases hd with hd | hd <;> rw [hd]
      · rw [abs_of_pos hM0]; nlinarith
      · rw [abs_neg, abs_of_pos hM0]; nlinarith
    have htri : |a * t1 - b * r1| ≤ |a| * |t1| + |b| * r1 := by
      have := abs_sub (a * t1) (b * r1)
      rwa [abs_mul, abs_mul, abs_of_nonneg hr1] at this
    have e1 : |a| * |t1| ≤ (B : ℤ) * B := mul_le_mul ha (ht.trans hb) (abs_nonneg _) hB0
    have e2 : |b| * r1 ≤ (B : ℤ) * B := mul_le_mul hb hstop hr1 hB0
    nlinarith

/-- At the exit, a small solution of `a ≡ b * x` is a multiple of the last pair `(r1, t1)`. -/
theorem LoopInv.parallel {M x a b : ℤ} {B : ℕ} {r0 r1 t0 t1 : ℤ} (h : LoopInv M x B r0 r1 t0 t1)
    (hstop : r1 ≤ B) (hM2 : 2 * (B : ℤ) ^ 2 < M) (hab : M ∣ a - b * x) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    ∃ β : ℤ, a = β * r1 ∧ b = β * t1 := by
  have hM : M ≠ 0 := by have : (0 : ℤ) ≤ 2 * (B : ℤ) ^ 2 := by positivity
                        omega
  obtain ⟨α, β, hA, hB⟩ := h.combo hM hab
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · exact (h.not_combo_pos (a := -a) (b := -b) (α := -α) (β := -β) hstop hM2 (by rwa [abs_neg])
      (by rwa [abs_neg]) (by rw [hA]; ring) (by rw [hB]; ring) (by omega)).elim
  · exact ⟨β, by rw [hA]; ring, by rw [hB]; ring⟩
  · exact (h.not_combo_pos hstop hM2 ha hb hA hB hα).elim

/-! ## Soundness, uniqueness, completeness -/

/-- Soundness: a success `(a, b)` of `ratrecUnchecked x M` has `0 < b ≤ bound`, `|a| ≤ bound` and `a ≡ b * x [ZMOD M]`. -/
theorem ratrecUnchecked_sound {x M a b : ℤ} (hM : 0 < M) (h : ratrecUnchecked x M = some (a, b)) :
    0 < b ∧ b ≤ ratrecBound M ∧ |a| ≤ ratrecBound M ∧ a ≡ b * x [ZMOD M] := by
  obtain ⟨hinv, hstop⟩ := eeaLoop_inv (x := x) (ratrecBound_lt hM)
  simp only [ratrecUnchecked] at h
  generalize eeaLoop (ratrecBound M) M (x % M) 0 1 = s at h hinv hstop
  obtain ⟨r0, r1, t0, t1⟩ := s
  simp only at h hinv hstop
  have hr1 := hinv.r1_nonneg
  have hc := hinv.cong1
  split_ifs at h with h1 h2 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h
  · push Not at h1
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by omega, ?_, ?_, ?_⟩
    · have := h1.2; rw [abs_of_neg h2] at this; exact this
    · rw [abs_neg, abs_of_nonneg hr1]; exact hstop
    · apply Int.modEq_iff_dvd.mpr
      have : -t1 * x - -r1 = r1 - t1 * x := by ring
      rw [this]; exact hc
  · push Not at h1
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by omega, ?_, ?_, ?_⟩
    · have := h1.2; rw [abs_of_nonneg (not_lt.mp h2)] at this; exact this
    · rw [abs_of_nonneg hr1]; exact hstop
    · apply Int.modEq_iff_dvd.mpr
      have e : t1 * x - r1 = -(r1 - t1 * x) := by ring
      rw [e]; exact hc.neg_right

/-- Uniqueness: two fractions with the same residue and `2 N D < M` are equal.  In particular the rational that
`ratrecUnchecked` returns is the only one of its height with that residue (`ratrecUnchecked_eq_of_small`). -/
theorem ratModEq_unique {M x a b a' b' N D : ℤ} (h : a ≡ b * x [ZMOD M]) (h' : a' ≡ b' * x [ZMOD M])
    (ha : |a| ≤ N) (ha' : |a'| ≤ N) (hb : |b| ≤ D) (hb' : |b'| ≤ D) (hND : 2 * N * D < M) :
    a * b' = a' * b := by
  have d : M ∣ a * b' - a' * b := by
    have e : a * b' - a' * b = (b' * x - a') * b - (b * x - a) * b' := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp h') _)
      (dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp h) _)
  have hN : 0 ≤ N := (abs_nonneg a).trans ha
  have e1 : |a| * |b'| ≤ N * D := mul_le_mul ha hb' (abs_nonneg _) hN
  have e2 : |a'| * |b| ≤ N * D := mul_le_mul ha' hb (abs_nonneg _) hN
  have htri : |a * b' - a' * b| ≤ |a| * |b'| + |a'| * |b| := by
    have := abs_sub (a * b') (a' * b); rwa [abs_mul, abs_mul] at this
  have := Int.eq_zero_of_abs_lt_dvd d (by linarith)
  linarith

/-- Wang's theorem (completeness): if `a / b` is a reduced fraction with `|a|, b ≤ bound` and residue `x`, and
`2 * bound ^ 2 < M`, then `ratrecUnchecked` finds it. -/
theorem ratrecUnchecked_complete {x M a b : ℤ} (hM : 0 < M) (hM2 : 2 * (ratrecBound M : ℤ) ^ 2 < M)
    (hab : a ≡ b * x [ZMOD M]) (ha : |a| ≤ ratrecBound M) (hb0 : 0 < b) (hb : b ≤ ratrecBound M)
    (hg : Int.gcd a b = 1) : ratrecUnchecked x M = some (a, b) := by
  obtain ⟨hinv, hstop⟩ := eeaLoop_inv (x := x) (ratrecBound_lt hM)
  simp only [ratrecUnchecked]
  generalize eeaLoop (ratrecBound M) M (x % M) 0 1 = s at hinv hstop ⊢
  obtain ⟨r0, r1, t0, t1⟩ := s
  simp only at hinv hstop ⊢
  have hab' : M ∣ a - b * x := by
    have := (Int.modEq_iff_dvd.mp hab).neg_right; rwa [neg_sub] at this
  obtain ⟨β, hA, hB⟩ := hinv.parallel hstop hM2 hab' ha (by rwa [abs_of_pos hb0])
  have hu : IsUnit β := by
    have hc : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hg
    rw [hA, hB] at hc
    exact isCoprime_self.mp hc.of_mul_left_left.of_mul_right_left
  rcases Int.isUnit_iff.mp hu with rfl | rfl
  · simp only [one_mul] at hA hB
    subst hA hB
    rw [if_neg (by rw [abs_of_pos hb0]; omega), if_neg (by omega)]
  · simp only [neg_mul, one_mul] at hA hB
    have ht : t1 = -b := by omega
    have hr : r1 = -a := by omega
    subst ht hr
    rw [if_neg (by rw [abs_neg, abs_of_pos hb0]; omega), if_pos (by omega), neg_neg, neg_neg]

/-- Completeness for odd `M`, e.g. every product of odd primes: there `2 * bound ^ 2 < M` holds automatically. -/
theorem ratrecUnchecked_complete_of_odd {x M a b : ℤ} (hM : 0 < M) (hodd : Odd M)
    (hab : a ≡ b * x [ZMOD M]) (ha : |a| ≤ ratrecBound M) (hb0 : 0 < b) (hb : b ≤ ratrecBound M)
    (hg : Int.gcd a b = 1) : ratrecUnchecked x M = some (a, b) :=
  ratrecUnchecked_complete hM (ratrecBound_sq_lt_of_odd hM.le hodd) hab ha hb0 hb hg

/-- The hypothesis `2 * bound ^ 2 < M` cannot be dropped: for `M = 2`, `x = 1` (`bound = 1`) both `1 / 1` and
`-1 / 1` satisfy all the other hypotheses of `ratrecUnchecked_complete`, and `ratrecUnchecked` returns only one value. -/
theorem ratrecUnchecked_complete_needs_bound :
    ¬ ∀ x M a b : ℤ, 0 < M → a ≡ b * x [ZMOD M] → |a| ≤ ratrecBound M → 0 < b →
      b ≤ ratrecBound M → Int.gcd a b = 1 → ratrecUnchecked x M = some (a, b) := by
  intro h
  have hB : ratrecBound 2 = 1 := by decide
  have h1 := h 1 2 1 1 (by norm_num) (by decide) (by simp [hB]) one_pos (by simp [hB]) (by decide)
  have h2 := h 1 2 (-1) 1 (by norm_num) (by decide) (by simp [hB]) one_pos (by simp [hB]) (by decide)
  rw [h1] at h2
  simp at h2

/-- The value `ratrecUnchecked` returns is the only fraction of its height with that residue, for odd `M`: any
`a' ≡ b' * x` with `|a'| ≤ bound`, `0 < b' ≤ bound` is the same rational, `a * b' = a' * b`. -/
theorem ratrecUnchecked_eq_of_small {x M a b a' b' : ℤ} (hM : 0 < M) (hodd : Odd M) (h : ratrecUnchecked x M = some (a, b))
    (h' : a' ≡ b' * x [ZMOD M]) (ha' : |a'| ≤ ratrecBound M) (hb0' : 0 < b') (hb' : b' ≤ ratrecBound M) :
    a * b' = a' * b := by
  obtain ⟨hb0, hb, ha, hab⟩ := ratrecUnchecked_sound hM h
  have h2 := ratrecBound_sq_lt_of_odd hM.le hodd
  exact ratModEq_unique (N := ratrecBound M) (D := ratrecBound M) hab h' ha ha' (by rwa [abs_of_pos hb0]) (by rwa [abs_of_pos hb0'])
    (by nlinarith)

/-! ## The coprimality check (von zur Gathen–Gerhard, Theorem 5.26) -/

/-- `ratrecUnchecked` (the solver's function before the check) can return a pair that does not represent `x`:
`ratrecUnchecked 36 105 = some (3, 3)`, and
`3 ≡ 3 * 36 [ZMOD 105]`, but `3 / 3 = 1` is not `36` modulo `105`, because `3` is not invertible modulo `105`.
`ratrecUnchecked_sound` is still true of it: soundness in the form `a ≡ b * x` does not say `a / b ≡ x`. -/
theorem ratrecUnchecked_36_105 : ratrecUnchecked 36 105 = some (3, 3) ∧ (3 : ℤ) ≡ 3 * 36 [ZMOD 105] ∧
    ¬ IsCoprime (3 : ℤ) 105 ∧ ¬ (1 : ℤ) ≡ 36 [ZMOD 105] := by
  have h52 : ((105 : ℤ) / 2).toNat = 52 := by decide
  have hB : ratrecBound 105 = 7 := by
    unfold ratrecBound; rw [h52]; exact (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  refine ⟨?_, by decide, ?_, by decide⟩
  · simp only [ratrecUnchecked, hB]
    rw [eeaLoop_of_lt (by norm_num), eeaLoop_of_lt (by norm_num), eeaLoop_of_le (by norm_num)]
    norm_num
  · rw [Int.isCoprime_iff_gcd_eq_one]; decide

/-- **Rational reconstruction of `x mod M` (Wang), line for line `ratrec` of `aj/qhsolve.py`**: the extended
Euclidean loop, then reject unless `gcd(t1, M) = 1` (von zur Gathen–Gerhard, Theorem 5.26), then the sign
normalisation.  `some (num, den)` with `|num|, den ≤ isqrt (M // 2)` and `den` prime to `M`, or `none`. -/
def ratrec (x M : ℤ) : Option (ℤ × ℤ) :=
  let bound := ratrecBound M
  let s := eeaLoop bound M (x % M) 0 1
  let r1 := s.2.1
  let t1 := s.2.2.2
  if t1 = 0 ∨ (bound : ℤ) < |t1| then none
  else if Int.gcd t1 M ≠ 1 then none
  else if t1 < 0 then some (-r1, -t1) else some (r1, t1)

/-- The checked version succeeds exactly when `ratrecUnchecked` does and the denominator is prime to `M`. -/
theorem ratrec_eq_some {x M a b : ℤ} :
    ratrec x M = some (a, b) ↔ ratrecUnchecked x M = some (a, b) ∧ Int.gcd b M = 1 := by
  simp only [ratrec, ratrecUnchecked]
  generalize eeaLoop (ratrecBound M) M (x % M) 0 1 = s
  obtain ⟨r0, r1, t0, t1⟩ := s
  simp only
  split_ifs with h1 h2 h3 <;> simp only [false_iff, false_and, Option.some.injEq, Prod.mk.injEq]
  · rintro ⟨⟨-, rfl⟩, h⟩; exact h2 (by rwa [Int.neg_gcd] at h)
  · rintro ⟨⟨-, rfl⟩, h⟩; exact h2 h
  · constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, by rw [Int.neg_gcd]; exact not_not.mp h2⟩
    · rintro ⟨h, -⟩; exact h
  · constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, not_not.mp h2⟩
    · rintro ⟨h, -⟩; exact h

/-- A success of `ratrecUnchecked` carries the loop's determinant: `c * b - a * d = ± M` for some integers `c, d`, so
`gcd(a, b)` divides `M`. -/
theorem ratrecUnchecked_det {x M a b : ℤ} (hM : 0 < M) (h : ratrecUnchecked x M = some (a, b)) :
    ∃ c d : ℤ, c * b - a * d = M ∨ c * b - a * d = -M := by
  obtain ⟨hinv, -⟩ := eeaLoop_inv (x := x) (ratrecBound_lt hM)
  simp only [ratrecUnchecked] at h
  generalize eeaLoop (ratrecBound M) M (x % M) 0 1 = s at h hinv
  obtain ⟨r0, r1, t0, t1⟩ := s
  simp only at h hinv
  have hd := hinv.det
  split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨r0, t0, ?_⟩
    rcases hd with hd | hd
    · right; linear_combination (-1 : ℤ) * hd
    · left; linear_combination (-1 : ℤ) * hd
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨r0, t0, hd⟩

/-- A solution `a ≡ b * x` with `gcd(a, b) = 1` has `b` prime to `M`: a common factor of `b` and `M` divides `a`. -/
theorem isCoprime_of_modEq {x M a b : ℤ} (hab : a ≡ b * x [ZMOD M]) (hg : Int.gcd a b = 1) :
    IsCoprime b M := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd hab)
  exact ⟨u * x + v, -(u * k), by linear_combination huv + u * hk⟩

/-- **Soundness of the checked version**: a success `(a, b)` has `0 < b ≤ bound`, `|a| ≤ bound`,
`a ≡ b * x [ZMOD M]`, `b` prime to `M` and `gcd(a, b) = 1`. -/
theorem ratrec_sound {x M a b : ℤ} (hM : 0 < M) (h : ratrec x M = some (a, b)) :
    0 < b ∧ b ≤ ratrecBound M ∧ |a| ≤ ratrecBound M ∧ a ≡ b * x [ZMOD M] ∧ IsCoprime b M ∧
      Int.gcd a b = 1 := by
  obtain ⟨hr, hg⟩ := ratrec_eq_some.mp h
  obtain ⟨h1, h2, h3, h4⟩ := ratrecUnchecked_sound hM hr
  have hbM : IsCoprime b M := Int.isCoprime_iff_gcd_eq_one.mpr hg
  refine ⟨h1, h2, h3, h4, hbM, ?_⟩
  obtain ⟨c, d, hcd⟩ := ratrecUnchecked_det hM hr
  have hdM : (Int.gcd a b : ℤ) ∣ M := by
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hc : (Int.gcd a b : ℤ) ∣ c * b - a * d :=
      dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
    rcases hcd with e | e <;> rw [e] at hc
    · exact hc
    · exact (dvd_neg).mp hc
  have h1' : (Int.gcd a b : ℤ) ∣ (Int.gcd b M : ℤ) := Int.dvd_coe_gcd (Int.gcd_dvd_right a b) hdM
  rw [hg, Nat.cast_one] at h1'
  exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1'

/-- **What a checked success means**: `b` is invertible modulo `M` and `x ≡ a * b⁻¹ [ZMOD M]`. -/
theorem ratrec_residue {x M a b : ℤ} (hM : 0 < M) (h : ratrec x M = some (a, b)) :
    ∃ u : ℤ, b * u ≡ 1 [ZMOD M] ∧ x ≡ a * u [ZMOD M] := by
  obtain ⟨-, -, -, hab, ⟨u, v, huv⟩, -⟩ := ratrec_sound hM h
  refine ⟨u, ?_, ?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨v, by linear_combination (-1 : ℤ) * huv⟩
  · obtain ⟨k, hk⟩ := Int.ModEq.dvd hab
    exact Int.modEq_iff_dvd.mpr ⟨-(v * x) - k * u, by linear_combination x * huv - u * hk⟩

/-- **Wang's theorem for the checked version**, with the hypotheses of `ratrecUnchecked_complete` unchanged: the check never
rejects the reduced fraction, since `gcd(a, b) = 1` and `a ≡ b * x` already make `b` prime to `M`. -/
theorem ratrec_complete {x M a b : ℤ} (hM : 0 < M) (hM2 : 2 * (ratrecBound M : ℤ) ^ 2 < M)
    (hab : a ≡ b * x [ZMOD M]) (ha : |a| ≤ ratrecBound M) (hb0 : 0 < b) (hb : b ≤ ratrecBound M)
    (hg : Int.gcd a b = 1) : ratrec x M = some (a, b) :=
  ratrec_eq_some.mpr ⟨ratrecUnchecked_complete hM hM2 hab ha hb0 hb hg,
    Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_of_modEq hab hg)⟩

/-- Completeness of the checked version for odd `M`. -/
theorem ratrec_complete_of_odd {x M a b : ℤ} (hM : 0 < M) (hodd : Odd M)
    (hab : a ≡ b * x [ZMOD M]) (ha : |a| ≤ ratrecBound M) (hb0 : 0 < b) (hb : b ≤ ratrecBound M)
    (hg : Int.gcd a b = 1) : ratrec x M = some (a, b) :=
  ratrec_complete hM (ratrecBound_sq_lt_of_odd hM.le hodd) hab ha hb0 hb hg

/-- The check is what removes the counterexample: `ratrec 36 105 = none`. -/
theorem ratrec_36_105 : ratrec 36 105 = none := by
  rcases h : ratrec 36 105 with _ | ⟨a, b⟩
  · rfl
  · obtain ⟨hr, hg⟩ := ratrec_eq_some.mp h
    rw [ratrecUnchecked_36_105.1] at hr
    cases hr
    exact absurd hg (by decide)

end JonesRec.Recon

#print axioms JonesRec.Recon.ratrecUnchecked_sound
#print axioms JonesRec.Recon.ratModEq_unique
#print axioms JonesRec.Recon.ratrecUnchecked_complete
#print axioms JonesRec.Recon.ratrecUnchecked_complete_of_odd
#print axioms JonesRec.Recon.ratrecUnchecked_complete_needs_bound
#print axioms JonesRec.Recon.ratrecUnchecked_eq_of_small
#print axioms JonesRec.Recon.ratrecUnchecked_36_105
#print axioms JonesRec.Recon.ratrec_eq_some
#print axioms JonesRec.Recon.ratrec_sound
#print axioms JonesRec.Recon.ratrec_residue
#print axioms JonesRec.Recon.ratrec_complete
#print axioms JonesRec.Recon.ratrec_complete_of_odd
#print axioms JonesRec.Recon.ratrec_36_105
