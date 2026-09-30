import Mathlib

/-!
# S10, the core: the orbit argument (C's Lemma 9)

Over a field `K` (in use `𝔽_p`), with `g, x₀ ∈ K`, `x₀ ≠ 0`, the points `x_j = x₀ gʲ`, and
`e = ∏_{i ≤ d} (T - gⁱ) = ∑_j e_j Tʲ` (`orbE`).  Let `w` be a vector of polynomials of degree `≤ d` with
`w(x_{j+1}) = U_j w(x_j)` for `j ≤ d`, and `𝕄 = ∑_{j ≤ d+1} e_j U_{j-1} ⋯ U_0` (`orbM`, `orbProd`).  Then
`𝕄 w(x₀) = ∑_j e_j w(x₀ gʲ) = ∑_t w_t x₀ᵗ e(gᵗ) = 0` (`orbM_mulVec_eval`), and `w(x₀) = 0` forces `w = 0` when
`g⁰, …, g^d` are distinct (`eq_zero_of_eval_x₀`: `d + 1` distinct roots).

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `eq_zero_of_orbit`: `𝕄` nonsingular ⇒ `w = 0`.  `eq_smul_of_orbit`: `ker 𝕄 ⊆ K v₀` ⇒ the solutions form a space
  of dimension `≤ 1` (the `resolved` classes).
* `eq_zero_of_orbit_sys`, `eq_smul_of_orbit_sys`: the same for a polynomial system `L(x) w(g x) = N(x) w(x)` whose
  evaluations are `N(x_j) = L(x_j) U_j`, `L(x_j) ≠ 0` (`step_of_sys`).
* Kernel-checkable forms of the hypotheses: `det_ne_zero_of_mul_eq_one` (`𝕄 B = 1`), `ker_le_span_of_mul_eq`
  (`B 𝕄 = 1 - v₀ fᵀ`), `pow_inj_of_pow_ne_one` (`g ≠ 0` and `gⁱ ≠ 1` for `1 ≤ i ≤ d`).

The name `OrbitEval` (orbit *evaluation*) distinguishes this module from the valuation-side orbit lemmas of the
finite-orbit bound, which live in `JonesRec/Ore/Sys/OrbitVal.lean`.
-/

namespace JonesRec.Ore.Sys

open Polynomial Matrix JonesRec.Ore

/-! ## The abstract orbit argument -/

section Orbit

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `e = ∏_{i ≤ d} (T - gⁱ)`. -/
noncomputable def orbE (g : K) (d : ℕ) : K[X] := ∏ i ∈ Finset.range (d + 1), (X - C (g ^ i))

lemma natDegree_orbE (g : K) (d : ℕ) : (orbE g d).natDegree = d + 1 := by
  rw [orbE, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun i _ => natDegree_X_sub_C (g ^ i)]
  simp

lemma eval_orbE_pow (g : K) {d t : ℕ} (ht : t ≤ d) : (orbE g d).eval (g ^ t) = 0 := by
  rw [orbE, eval_prod]
  exact Finset.prod_eq_zero (i := t) (Finset.mem_range.2 (by omega)) (by rw [eval_sub, eval_X, eval_C, sub_self])

/-- `∑_{j ≤ d+1} e_j yʲ = e(y)`. -/
lemma sum_orbE_coeff (g : K) (d : ℕ) (y : K) :
    ∑ j ∈ Finset.range (d + 2), (orbE g d).coeff j * y ^ j = (orbE g d).eval y := by
  rw [eval_eq_sum_range' (n := d + 2) (by rw [natDegree_orbE]; omega)]

/-- `V_0 = 1`, `V_{j+1} = U_j V_j`. -/
def orbProd (U : ℕ → Matrix ι ι K) : ℕ → Matrix ι ι K
  | 0 => 1
  | j + 1 => U j * orbProd U j

/-- `∑_{j ≤ d+1} e_j V_j`. -/
noncomputable def orbM (U : ℕ → Matrix ι ι K) (g : K) (d : ℕ) : Matrix ι ι K :=
  ∑ j ∈ Finset.range (d + 2), (orbE g d).coeff j • orbProd U j

/-- `g⁰, …, g^d` are distinct when `g ≠ 0` and `gⁱ ≠ 1` for `1 ≤ i ≤ d` (a decidable check over `𝔽_p`). -/
theorem pow_inj_of_pow_ne_one {g : K} {d : ℕ} (hg0 : g ≠ 0) (hg : ∀ i, 1 ≤ i → i ≤ d → g ^ i ≠ 1) :
    ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j := by
  have key : ∀ i j, i < j → j ≤ d → g ^ i ≠ g ^ j := by
    intro i j hij hj h
    apply hg (j - i) (by omega) (by omega)
    have : g ^ j = g ^ i * g ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [this] at h
    exact (mul_eq_left₀ (pow_ne_zero _ hg0)).1 h.symm
  intro i j hi hj h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (key i j hlt hj)
  · exact heq
  · exact absurd h.symm (key j i hgt hi)

section Steps

variable {g x₀ : K} {d : ℕ} {w : ι → K[X]} {U : ℕ → Matrix ι ι K}

/-- `w(x_j) = V_j w(x₀)` for `j ≤ d + 1`. -/
lemma eval_eq_orbProd
    (hstep : ∀ j ≤ d, (fun i => (w i).eval (x₀ * g ^ (j + 1))) = U j *ᵥ fun i => (w i).eval (x₀ * g ^ j)) :
    ∀ j ≤ d + 1, (fun i => (w i).eval (x₀ * g ^ j)) = orbProd U j *ᵥ fun i => (w i).eval (x₀ * g ^ 0) := by
  intro j hj
  induction j with
  | zero => rw [orbProd, one_mulVec]
  | succ j ih =>
    rw [orbProd, ← mulVec_mulVec, ← ih (by omega)]
    exact hstep j (by omega)

/-- `𝕄 w(x₀) = 0`: `∏_{i ≤ d} (E - gⁱ)` kills `j ↦ (x₀ gʲ)ᵗ` for `t ≤ d`. -/
lemma orbM_mulVec_eval (hdeg : ∀ i, (w i).natDegree ≤ d)
    (hstep : ∀ j ≤ d, (fun i => (w i).eval (x₀ * g ^ (j + 1))) = U j *ᵥ fun i => (w i).eval (x₀ * g ^ j)) :
    orbM U g d *ᵥ (fun i => (w i).eval (x₀ * g ^ 0)) = 0 := by
  rw [orbM, sum_mulVec]
  funext i
  simp only [smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hsum : ∀ j ∈ Finset.range (d + 2), (orbE g d).coeff j * (orbProd U j *ᵥ fun i => (w i).eval (x₀ * g ^ 0)) i =
      ∑ t ∈ Finset.range (d + 1), (w i).coeff t * x₀ ^ t * ((orbE g d).coeff j * (g ^ t) ^ j) := by
    intro j hj
    rw [← eval_eq_orbProd hstep j (by have := Finset.mem_range.1 hj; omega)]
    dsimp only
    rw [eval_eq_sum_range' (n := d + 1) (by have := hdeg i; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t j]
    ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [← Finset.mul_sum, sum_orbE_coeff, eval_orbE_pow g (by have := Finset.mem_range.1 ht; omega), mul_zero]

/-- `w(x₀) = 0` forces `w = 0`: then `w(x_j) = 0` for `j ≤ d`, `d + 1` distinct points. -/
lemma eq_zero_of_eval_x₀ (hx₀ : x₀ ≠ 0) (hg : ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j)
    (hdeg : ∀ i, (w i).natDegree ≤ d)
    (hstep : ∀ j ≤ d, (fun i => (w i).eval (x₀ * g ^ (j + 1))) = U j *ᵥ fun i => (w i).eval (x₀ * g ^ j))
    (h0 : (fun i => (w i).eval (x₀ * g ^ 0)) = 0) : w = 0 := by
  have h4 : ∀ j ≤ d, (fun i => (w i).eval (x₀ * g ^ j)) = 0 := fun j hj => by
    rw [eval_eq_orbProd hstep j (by omega), h0, mulVec_zero]
  funext i
  have hinj : Function.Injective (fun j : Fin (d + 1) => x₀ * g ^ (j : ℕ)) := by
    intro a b hab
    have hab' : g ^ (a : ℕ) = g ^ (b : ℕ) := mul_left_cancel₀ hx₀ hab
    exact Fin.ext (hg a b (by omega) (by omega) hab')
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (w i) hinj (fun j => ?_) ?_
  · exact congrFun (h4 j (by omega)) i
  · rw [Fintype.card_fin]; have := hdeg i; omega

end Steps

/-- **The orbit argument** (C's Lemma 9, linear-algebra core). -/
theorem eq_zero_of_orbit (g x₀ : K) (d : ℕ) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j)
    (w : ι → K[X]) (hdeg : ∀ i, (w i).natDegree ≤ d) (U : ℕ → Matrix ι ι K)
    (hstep : ∀ j ≤ d, (fun i => (w i).eval (x₀ * g ^ (j + 1))) = U j *ᵥ fun i => (w i).eval (x₀ * g ^ j))
    (hM : (orbM U g d).det ≠ 0) : w = 0 :=
  eq_zero_of_eval_x₀ hx₀ hg hdeg hstep (eq_zero_of_mulVec_eq_zero hM (orbM_mulVec_eval hdeg hstep))

/-- **The orbit argument, rank `m - 1`** (the `resolved` classes): if `ker 𝕄 ⊆ K v₀`, the solutions form a space of
dimension `≤ 1`: every solution `u` is a multiple of a nonzero solution `w`. -/
theorem eq_smul_of_orbit (g x₀ : K) (d : ℕ) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j) (U : ℕ → Matrix ι ι K)
    (w u : ι → K[X]) (hw : w ≠ 0) (hdegw : ∀ i, (w i).natDegree ≤ d) (hdegu : ∀ i, (u i).natDegree ≤ d)
    (hstepw : ∀ j ≤ d, (fun i => (w i).eval (x₀ * g ^ (j + 1))) = U j *ᵥ fun i => (w i).eval (x₀ * g ^ j))
    (hstepu : ∀ j ≤ d, (fun i => (u i).eval (x₀ * g ^ (j + 1))) = U j *ᵥ fun i => (u i).eval (x₀ * g ^ j))
    (v₀ : ι → K) (hker : ∀ v, orbM U g d *ᵥ v = 0 → ∃ c : K, v = c • v₀) :
    ∃ μ : K, u = fun i => C μ * w i := by
  obtain ⟨a, ha⟩ := hker _ (orbM_mulVec_eval hdegw hstepw)
  obtain ⟨b, hb⟩ := hker _ (orbM_mulVec_eval hdegu hstepu)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hw (eq_zero_of_eval_x₀ hx₀ hg hdegw hstepw ha)
  refine ⟨b / a, ?_⟩
  set z : ι → K[X] := fun i => u i - C (b / a) * w i
  have hevz : ∀ j, (fun i => (z i).eval (x₀ * g ^ j)) =
      (fun i => (u i).eval (x₀ * g ^ j)) - (b / a) • fun i => (w i).eval (x₀ * g ^ j) := fun j => by
    funext i; simp [z]
  have hz : z = 0 := by
    refine eq_zero_of_eval_x₀ (U := U) hx₀ hg (fun i => ?_) (fun j hj => ?_) ?_
    · exact (natDegree_sub_le _ _).trans (max_le (hdegu i) ((natDegree_C_mul_le _ _).trans (hdegw i)))
    · rw [hevz, hevz, hstepu j hj, hstepw j hj, mulVec_sub, mulVec_smul]
    · rw [hevz, ha, hb, smul_smul, div_mul_cancel₀ _ ha0, sub_self]
  funext i
  exact sub_eq_zero.1 (congrFun hz i)

/-- The inverse form: a matrix `B` with `𝕄 B = 1` (a kernel-checkable certificate) makes `𝕄` nonsingular. -/
theorem det_ne_zero_of_mul_eq_one {M B : Matrix ι ι K} (h : M * B = 1) : M.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, h0, zero_mul, det_one] at this
  exact zero_ne_one this

/-- The rank-`(m - 1)` certificate: `B 𝕄 = 1 - v₀ fᵀ` gives `ker 𝕄 ⊆ K v₀`. -/
theorem ker_le_span_of_mul_eq {M B : Matrix ι ι K} (v₀ f : ι → K) (h : B * M = 1 - vecMulVec v₀ f) :
    ∀ v, M *ᵥ v = 0 → ∃ c : K, v = c • v₀ := by
  intro v hv
  refine ⟨f ⬝ᵥ v, ?_⟩
  have h1 : (B * M) *ᵥ v = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero]
  rw [h, sub_mulVec, one_mulVec, sub_eq_zero] at h1
  conv_lhs => rw [h1, vecMulVec_mulVec, op_smul_eq_smul]

omit [DecidableEq ι] in
/-- One step of a polynomial system `L(x) w(g x) = N(x) w(x)` at `x_j`, when `N(x_j) = L(x_j) U_j`. -/
lemma step_of_sys {g x₀ : K} {L : K[X]} {N : Matrix ι ι K[X]} {w : ι → K[X]} {U : Matrix ι ι K} {j : ℕ}
    (hsys : ∀ I, L * (w I).comp (C g * X) = ∑ J, N I J * w J)
    (hL : L.eval (x₀ * g ^ j) ≠ 0) (hN : N.map (evalRingHom (x₀ * g ^ j)) = L.eval (x₀ * g ^ j) • U) :
    (fun i => (w i).eval (x₀ * g ^ (j + 1))) = U *ᵥ fun i => (w i).eval (x₀ * g ^ j) := by
  funext I
  have h := congrArg (eval (x₀ * g ^ j)) (hsys I)
  rw [eval_mul, eval_comp, eval_mul, eval_C, eval_X, eval_finsetSum] at h
  have hx : g * (x₀ * g ^ j) = x₀ * g ^ (j + 1) := by ring
  rw [hx] at h
  apply mul_left_cancel₀ hL
  rw [h, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have := congrFun (congrFun hN I) J
  rw [map_apply, coe_evalRingHom, Matrix.smul_apply, smul_eq_mul] at this
  rw [eval_mul, this]
  ring

/-- **The orbit argument for a polynomial system** `L(x) w(g x) = N(x) w(x)`. -/
theorem eq_zero_of_orbit_sys (g x₀ : K) (d : ℕ) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j)
    (L : K[X]) (N : Matrix ι ι K[X]) (w : ι → K[X]) (hdeg : ∀ i, (w i).natDegree ≤ d)
    (hsys : ∀ I, L * (w I).comp (C g * X) = ∑ J, N I J * w J) (U : ℕ → Matrix ι ι K)
    (hU : ∀ j ≤ d, L.eval (x₀ * g ^ j) ≠ 0 ∧ N.map (evalRingHom (x₀ * g ^ j)) = L.eval (x₀ * g ^ j) • U j)
    (hM : (orbM U g d).det ≠ 0) : w = 0 :=
  eq_zero_of_orbit g x₀ d hx₀ hg w hdeg U (fun j hj => step_of_sys hsys (hU j hj).1 (hU j hj).2) hM

/-- **The rank-`(m - 1)` orbit argument for a polynomial system.** -/
theorem eq_smul_of_orbit_sys (g x₀ : K) (d : ℕ) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j)
    (L : K[X]) (N : Matrix ι ι K[X]) (U : ℕ → Matrix ι ι K)
    (hU : ∀ j ≤ d, L.eval (x₀ * g ^ j) ≠ 0 ∧ N.map (evalRingHom (x₀ * g ^ j)) = L.eval (x₀ * g ^ j) • U j)
    (w u : ι → K[X]) (hw : w ≠ 0) (hdegw : ∀ i, (w i).natDegree ≤ d) (hdegu : ∀ i, (u i).natDegree ≤ d)
    (hsysw : ∀ I, L * (w I).comp (C g * X) = ∑ J, N I J * w J)
    (hsysu : ∀ I, L * (u I).comp (C g * X) = ∑ J, N I J * u J)
    (v₀ : ι → K) (hker : ∀ v, orbM U g d *ᵥ v = 0 → ∃ c : K, v = c • v₀) :
    ∃ μ : K, u = fun i => C μ * w i :=
  eq_smul_of_orbit g x₀ d hx₀ hg U w u hw hdegw hdegu
    (fun j hj => step_of_sys hsysw (hU j hj).1 (hU j hj).2)
    (fun j hj => step_of_sys hsysu (hU j hj).1 (hU j hj).2) v₀ hker

end Orbit

end JonesRec.Ore.Sys
