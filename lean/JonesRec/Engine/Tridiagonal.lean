import Mathlib
import JonesRec.Engine.Algorithm

/-!
# Tridiagonality of the 6j tables (layer 5), from the facts of layer 4

`Algorithm.sixjRec_eq` proves that the engine's recurrence-built 6j table is the direct one **under** `Tridiag`:
column-independent coefficients `(α r, β r, γ r)` with

    x(e) U[r+1, e] = α r U[r+2, e] + β r U[r+1, e] + γ r U[r, e],        x(e) = A^{2e+2} + A^{-2e-2}.

This file proves `Tridiag` itself, from two facts about the 6j table that the recoupling theory (layer 4) supplies:

* **orthogonality (O)** — the rows are orthogonal for the weights `normG`, with norms `1 / normD`: the engine's
  inverse relation, which `KauffmanLins.sixj_inverse_of_moves'` derives from the local moves and the recoupling
  theorem;
* **polynomiality (P)** — `U[r, e] = φ(e) P_r(x(e))` with `P_r` a polynomial of exact degree `r`: the table is a
  family of (q-Racah) orthogonal polynomials in the Casimir eigenvalue, a property of the explicit 6j formula.

The argument is the classical one for orthogonal polynomials, done over the finite set of columns.  The rows are
orthogonal with nonzero norms, so they are a basis of the functions on the columns.  `x · U[r]` has its components
only along rows `r - 1, r, r + 1`: against row `t ≤ r - 2` the pairing moves `x` across to `x · U[t] = φ (X P_t)(x)`,
a polynomial of degree `t + 1 < r`, and row `r` is orthogonal to all of those; symmetrically for `t ≥ r + 2`.

`skein/` checks (O) and (P) exactly over `ℚ` at `A = 3/2` for `n ≤ 5` and every total label (61 rows, 0 failures);
here they are the hypotheses, and the recurrence is the theorem.
-/

namespace JonesRec
namespace Tridiagonal

open Polynomial Finset

variable {K : Type*} [Field K] {d : ℕ}

/-- The weighted pairing of two functions on the columns. -/
def pairW (w : Fin d → K) (f g : Fin d → K) : K := ∑ k, f k * w k * g k

theorem pairW_comm (w f g : Fin d → K) : pairW w f g = pairW w g f := by
  unfold pairW; refine Finset.sum_congr rfl fun k _ => ?_; ring

theorem pairW_move (w x f g : Fin d → K) : pairW w (fun k => x k * f k) g = pairW w f (fun k => x k * g k) := by
  unfold pairW; refine Finset.sum_congr rfl fun k _ => ?_; ring

theorem pairW_sum_smul {ι : Type*} (s : Finset ι) (w : Fin d → K) (c : ι → K) (v : ι → Fin d → K) (g : Fin d → K) :
    pairW w (∑ i ∈ s, c i • v i) g = ∑ i ∈ s, c i * pairW w (v i) g := by
  unfold pairW
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem pairW_lin (w f g h : Fin d → K) (a b : K) :
    pairW w (fun k => a * f k + b * g k) h = a * pairW w f h + b * pairW w g h := by
  unfold pairW; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; ring

/-- The data of layer 4 for one table, in the abstract: rows `u r` (zero past `d`), weights `w`, reciprocal norms
`D`, orthogonality in the engine's shape, and the polynomial structure `u r = φ · P_r(x)` with `deg P_r = r`. -/
structure OrthPoly (K : Type*) [Field K] (d : ℕ) where
  u : ℕ → Fin d → K
  w : Fin d → K
  D : Fin d → K
  x : Fin d → K
  φ : Fin d → K
  P : ℕ → K[X]
  zero : ∀ r, d ≤ r → u r = 0
  orth : ∀ i i' : Fin d, pairW w (u i) (u i') * D i' = if i = i' then 1 else 0
  poly : ∀ (r : ℕ), r < d → ∀ k, u r k = φ k * (P r).eval (x k)
  deg : ∀ r, (P r).natDegree = r
  ne : ∀ r, P r ≠ 0

variable (h : OrthPoly K d)

theorem OrthPoly.norm_ne (i : Fin d) : pairW h.w (h.u i) (h.u i) ≠ 0 := by
  intro h0; have := h.orth i i; rw [if_pos rfl, h0, zero_mul] at this; exact zero_ne_one this

theorem OrthPoly.orth_ne {i t : ℕ} (hi : i < d) (ht : t < d) (hit : i ≠ t) : pairW h.w (h.u i) (h.u t) = 0 := by
  have hD : h.D ⟨t, ht⟩ ≠ 0 := by
    intro h0; have := h.orth ⟨t, ht⟩ ⟨t, ht⟩; rw [if_pos rfl, h0, mul_zero] at this; exact zero_ne_one this
  have := h.orth ⟨i, hi⟩ ⟨t, ht⟩
  rw [if_neg (fun e => hit (congrArg Fin.val e)), mul_eq_zero] at this
  exact this.resolve_right hD

/-- The rows are linearly independent: pairing a vanishing combination with row `t` leaves `g t` times its norm. -/
theorem OrthPoly.linIndep : LinearIndependent K (fun i : Fin d => h.u i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  have h1 := congrArg (fun v => pairW h.w v (h.u t)) hg
  simp only [pairW_sum_smul] at h1
  rw [Finset.sum_eq_single t] at h1
  · have h0 : pairW h.w (0 : Fin d → K) (h.u t) = 0 := by simp [pairW]
    rw [h0] at h1
    exact (mul_eq_zero.1 h1).resolve_right (h.norm_ne t)
  · intro s _ hst; rw [h.orth_ne s.isLt t.isLt (fun e => hst (Fin.ext e)), mul_zero]
  · intro hn; exact absurd (Finset.mem_univ t) hn

/-- **A vector orthogonal to every row is zero**: the rows are a basis of the functions on the columns. -/
theorem OrthPoly.eq_zero_of_orth (v : Fin d → K) (hv : ∀ t : Fin d, pairW h.w v (h.u t) = 0) : v = 0 := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent h.linIndep
  have hb : ∀ i, b i = h.u i := by
    intro i; simp only [b, basisOfPiSpaceOfLinearIndependent]
    split_ifs with hne
    · simp
    · exact absurd ⟨i⟩ hne
  have hsum : v = ∑ i, b.repr v i • h.u i := by
    conv_lhs => rw [← b.sum_repr v]
    exact Finset.sum_congr rfl fun i _ => by rw [hb]
  have hcoef : ∀ t, b.repr v t = 0 := by
    intro t
    have h1 := hv t
    rw [hsum, pairW_sum_smul, Finset.sum_eq_single t] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (h.norm_ne t)
    · intro s _ hst; rw [h.orth_ne s.isLt t.isLt (fun e => hst (Fin.ext e)), mul_zero]
    · intro hn; exact absurd (Finset.mem_univ t) hn
  rw [hsum]; simp [hcoef]

/-- **Row `r` is orthogonal to every polynomial of lower degree** (times `φ`), by induction on the degree: the
leading term is a multiple of a lower row, and the rest has smaller degree. -/
theorem OrthPoly.orth_poly {r : ℕ} (hr : r < d) :
    ∀ Q : K[X], Q.degree < r → pairW h.w (h.u r) (fun k => h.φ k * Q.eval (h.x k)) = 0 := by
  intro Q
  induction hm : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | _ m ih =>
    intro hQ
    by_cases hQ0 : Q = 0
    · subst hQ0; simp [pairW]
    have hmr : m < r := by rw [← hm]; exact (natDegree_lt_iff_degree_lt hQ0).2 hQ
    have hPm : (h.P m).degree = m := by rw [degree_eq_natDegree (h.ne m), h.deg m]
    set c := Q.leadingCoeff / (h.P m).leadingCoeff
    have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hQ0) (leadingCoeff_ne_zero.2 (h.ne m))
    set Q' := Q - C c * h.P m
    have hdeg' : Q'.degree < m := by
      have hQdeg : Q.degree = m := by rw [degree_eq_natDegree hQ0, hm]
      have hlt := degree_sub_lt (p := Q) (q := C c * h.P m) (by rw [degree_C_mul hc, hPm, hQdeg]) hQ0
        (by rw [leadingCoeff_mul, leadingCoeff_C]
            exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 (h.ne m))).symm)
      rwa [hQdeg] at hlt
    have hQ'0 : pairW h.w (h.u r) (fun k => h.φ k * Q'.eval (h.x k)) = 0 := by
      by_cases hz : Q' = 0
      · rw [hz]; simp [pairW]
      · exact ih Q'.natDegree ((natDegree_lt_iff_degree_lt hz).2 hdeg') Q' rfl (lt_trans hdeg' (by exact_mod_cast hmr))
    have hsplit : (fun k => h.φ k * Q.eval (h.x k))
        = fun k => 1 * (h.φ k * Q'.eval (h.x k)) + c * h.u m k := by
      funext k
      rw [h.poly m (lt_trans hmr hr) k]
      simp only [Q', eval_sub, eval_mul, eval_C]
      ring
    have e1 : pairW h.w (fun k => h.φ k * Q'.eval (h.x k)) (h.u r) = 0 := by rw [pairW_comm]; exact hQ'0
    have e2 : pairW h.w (h.u m) (h.u r) = 0 := h.orth_ne (lt_trans hmr hr) hr (ne_of_lt hmr)
    rw [pairW_comm, hsplit, pairW_lin, e1, e2]
    ring

/-- `x · u t` is `φ` times the polynomial `X · P_t`, of degree `t + 1`. -/
theorem OrthPoly.x_mul_u {t : ℕ} (ht : t < d) :
    (fun k => h.x k * h.u t k) = fun k => h.φ k * (X * h.P t).eval (h.x k) := by
  funext k; rw [h.poly t ht k, eval_mul, eval_X]; ring

theorem OrthPoly.degree_X_mul_P (t : ℕ) : (X * h.P t).degree = ((t + 1 : ℕ) : WithBot ℕ) := by
  rw [X_mul, degree_mul_X, degree_eq_natDegree (h.ne t), h.deg t]; push_cast; rfl

/-- **`x · u r` only meets rows `r - 1, r, r + 1`**: its pairing with any row `t` with `|t - r| ≥ 2` vanishes. -/
theorem OrthPoly.far_zero {r t : ℕ} (hr : r < d) (ht : t < d) (hfar : t + 2 ≤ r ∨ r + 2 ≤ t) :
    pairW h.w (fun k => h.x k * h.u r k) (h.u t) = 0 := by
  rcases hfar with hlo | hhi
  · rw [pairW_move, h.x_mul_u ht]
    exact h.orth_poly hr _ (by rw [h.degree_X_mul_P]; exact_mod_cast (by omega : t + 1 < r))
  · rw [pairW_comm, h.x_mul_u hr]
    exact h.orth_poly ht _ (by rw [h.degree_X_mul_P]; exact_mod_cast (by omega : r + 1 < t))

/-- The coefficient of `x · u s` along row `t`: its pairing over the norm, zero past the last row. -/
noncomputable def OrthPoly.coef (s t : ℕ) : K :=
  if t < d then pairW h.w (fun k => h.x k * h.u s k) (h.u t) / pairW h.w (h.u t) (h.u t) else 0

/-- **The three-term recurrence.** -/
theorem OrthPoly.three_term :
    ∃ α β γ : ℕ → K, ∀ r k, h.x k * h.u (r + 1) k = α r * h.u (r + 2) k + β r * h.u (r + 1) k + γ r * h.u r k := by
  refine ⟨fun r => h.coef (r + 1) (r + 2), fun r => h.coef (r + 1) (r + 1), fun r => h.coef (r + 1) r, ?_⟩
  intro r
  by_cases hr : r + 1 < d
  · -- the difference is orthogonal to every row, hence zero
    set v : Fin d → K := fun k => h.x k * h.u (r + 1) k
      - (h.coef (r + 1) (r + 2) * h.u (r + 2) k + h.coef (r + 1) (r + 1) * h.u (r + 1) k
        + h.coef (r + 1) r * h.u r k) with hv
    have hzero : v = 0 := by
      refine h.eq_zero_of_orth v fun t => ?_
      have hpair : pairW h.w v (h.u t)
          = pairW h.w (fun k => h.x k * h.u (r + 1) k) (h.u t)
            - (h.coef (r + 1) (r + 2) * pairW h.w (h.u (r + 2)) (h.u t)
              + h.coef (r + 1) (r + 1) * pairW h.w (h.u (r + 1)) (h.u t)
              + h.coef (r + 1) r * pairW h.w (h.u r) (h.u t)) := by
        simp only [hv, pairW, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
      rw [hpair]
      have hN := h.norm_ne t
      -- each row pairs with row `t` as `δ · norm`, rows past `d` vanish
      have row : ∀ s, pairW h.w (h.u s) (h.u t) = if s = t.val then pairW h.w (h.u t) (h.u t) else 0 := by
        intro s
        split_ifs with hs
        · subst hs; rfl
        · by_cases hsd : s < d
          · exact h.orth_ne hsd t.isLt hs
          · rw [h.zero s (by omega)]; simp [pairW]
      rw [row (r + 2), row (r + 1), row r]
      by_cases h0 : t.val = r
      · have : h.coef (r + 1) r = pairW h.w (fun k => h.x k * h.u (r + 1) k) (h.u t) / pairW h.w (h.u t) (h.u t) := by
          simp only [OrthPoly.coef, if_pos (show r < d by omega)]; subst h0; rfl
        rw [if_neg (by omega), if_neg (by omega), if_pos h0.symm, this]; field_simp; ring
      by_cases h1 : t.val = r + 1
      · have : h.coef (r + 1) (r + 1) = pairW h.w (fun k => h.x k * h.u (r + 1) k) (h.u t) / pairW h.w (h.u t) (h.u t) := by
          simp only [OrthPoly.coef, if_pos hr]; rw [← h1]
        rw [if_neg (by omega), if_pos h1.symm, if_neg (by omega), this]; field_simp; ring
      by_cases h2 : t.val = r + 2
      · have : h.coef (r + 1) (r + 2) = pairW h.w (fun k => h.x k * h.u (r + 1) k) (h.u t) / pairW h.w (h.u t) (h.u t) := by
          simp only [OrthPoly.coef, if_pos (show r + 2 < d by omega)]; rw [← h2]
        rw [if_pos h2.symm, if_neg (by omega), if_neg (by omega), this]; field_simp; ring
      rw [if_neg (Ne.symm h2), if_neg (Ne.symm h1), if_neg (Ne.symm h0),
        h.far_zero hr t.isLt (by omega)]
      ring
    intro k
    have := congrFun hzero k
    simp only [hv, Pi.zero_apply, sub_eq_zero] at this
    exact this
  · intro k
    have hu1 := h.zero (r + 1) (by omega)
    have hu2 := h.zero (r + 2) (by omega)
    have hc : h.coef (r + 1) r = 0 := by
      unfold OrthPoly.coef; split_ifs <;> simp [hu1, pairW]
    simp only [hu1, hu2, hc, Pi.zero_apply, mul_zero, zero_mul, add_zero]

end Tridiagonal

/-! ### The engine's tables -/

namespace Engine

open Polynomial Tridiagonal

variable {K : Type*} [Field K] [DecidableEq K]

/-- **The layer-4 facts for one 6j table**, in the engine's own terms: the rows of `sixjDirect` are orthogonal for
the weights `normG` with norms `1 / normD` (the inverse relation), and each row is `φ · P_r(x)` in the Casimir
eigenvalues with `deg P_r = r` (the q-Racah structure of the explicit formula). -/
structure SixJFacts (A : K) (n j : ℕ) : Prop where
  orth : ∀ i i' : Fin (dim n j),
    (∑ k, sixjDirect A n j i k * normG A n j k * sixjDirect A n j i' k) * normD A n j i' = if i = i' then 1 else 0
  poly : ∃ (φ : Fin (dim n j) → K) (P : ℕ → K[X]), (∀ r, (P r).natDegree = r ∧ P r ≠ 0) ∧
    ∀ i k : Fin (dim n j), sixjDirect A n j i k = φ k * (P i).eval (casimirVec A n j k)

omit [DecidableEq K] in
theorem sixjRow_of_lt (A : K) (n j r : ℕ) (hr : r < dim n j) (k : Fin (dim n j)) :
    sixjRow A n j r k = sixjDirect A n j ⟨r, hr⟩ k := by
  simp [sixjRow, sixjDirect, hr]

omit [DecidableEq K] in
/-- **Layer 5 from layer 4: the tables are tridiagonal.** -/
theorem tridiag_of_facts (A : K) (n j : ℕ) (h : SixJFacts A n j) : Tridiag A n j := by
  obtain ⟨φ, P, hP, hpoly⟩ := h.poly
  let op : OrthPoly K (dim n j) :=
    { u := sixjRow A n j
      w := normG A n j
      D := normD A n j
      x := casimirVec A n j
      φ := φ
      P := P
      zero := fun r hr => by funext k; simp [sixjRow, show ¬ r < dim n j by omega]
      orth := fun i i' => by
        have := h.orth i i'
        simp only [pairW, sixjRow_of_lt A n j _ i.isLt, sixjRow_of_lt A n j _ i'.isLt]
        simpa using this
      poly := fun r hr k => by rw [sixjRow_of_lt A n j r hr]; exact hpoly ⟨r, hr⟩ k
      deg := fun r => (hP r).1
      ne := fun r => (hP r).2 }
  exact op.three_term

/-- **The engine's recurrence-built 6j table is the direct one**, from the layer-4 facts alone: `Tridiag` is no
longer an assumption. -/
theorem sixjRec_eq_of_facts (A : K) (n j : ℕ) (h : SixJFacts A n j) : sixjRec A n j = sixjDirect A n j :=
  sixjRec_eq A n j (tridiag_of_facts A n j h)

end Engine
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms.
#print axioms JonesRec.Tridiagonal.OrthPoly.three_term
#print axioms JonesRec.Engine.tridiag_of_facts
#print axioms JonesRec.Engine.sixjRec_eq_of_facts
