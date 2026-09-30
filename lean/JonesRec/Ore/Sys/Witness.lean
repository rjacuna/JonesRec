import JonesRec.Ore.Sys.Wedge
import JonesRec.Ore.Sys.OrbitEval

/-!
# S10: the orbit-evaluation rank witness in MINCERT's form

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `ClassSys r n k num den D g w`: **the class system (★)** of MINCERT_FORMAT.md §5.4 (C's Theorem 7) in polynomial
  form, `num · D · r_n · w(g x) = den · D(g x) · B_k(x) w(x)`, `B_k = wedgePoly r n k = r_n Λᵏ C` (S3), `c'' = num/den`,
  over any commutative ring, `w` indexed by the `k`-subsets (column vector, MINCERT's orientation).
* `witnessM`: MINCERT's `𝕄 = ∑_{j ≤ d+1} e_j s_j (D(x_j)/D(x_0)) Λᵏ T_j` with `T_{j+1} = C(x_j) T_j` (`orbT`, `C` the
  row companion at `x_j`), `s_{j+1} = s_j den(x_j)/num(x_j)` (`orbS`), `e` = `orbE`.  It is `orbM` of the one-step
  matrices `witnessU` (`witnessM_eq_orbM`, by `wedgeMat_mul`).
* **`no_solution_of_witness`** (C's Lemma 9): `x₀ ≠ 0`, `g⁰, …, g^d` distinct, `r_n`, `num`, `D` nonzero at `x_j`
  (`j ≤ d`), `𝕄` nonsingular ⇒ (★) has no nonzero solution of degree `≤ d`.  MINCERT's extra hypotheses
  (`ord g ≥ d + 2`, `den(x_j) ≠ 0`, `D(x_{d+1}) ≠ 0`) are not needed.  `no_solution_of_witness_inv`: with `𝕄 B = 1`.
* `eq_smul_of_witness`: `ker 𝕄 ⊆ K v₀` ⇒ any two solutions of degree `≤ d`, the first nonzero, are proportional.
-/

namespace JonesRec.Ore.Sys

open Polynomial Matrix JonesRec.Ore

/-- **The class system (★) in polynomial form** (MINCERT_FORMAT.md §5.4, C's Theorem 7), over any commutative ring:
`num · D · r_n · w(g x) = den · D(g x) · B_k(x) w(x)`, with `B_k = wedgePoly r n k = r_n Λᵏ C` (S3), `C` the row
companion of `r`, `c'' = num / den`; the vector `w` is indexed by the `k`-subsets of `Fin n` (column vector,
MINCERT's orientation). -/
def ClassSys {R : Type*} [CommRing R] (r : ℕ → R[X]) (n k : ℕ) (num den D : R[X]) (g : R)
    (w : Incr k n → R[X]) : Prop :=
  ∀ I, num * D * r n * (w I).comp (C g * X) = den * D.comp (C g * X) * ∑ J, wedgePoly r n k I J * w J

section Mincert

variable {K : Type*} [Field K]

/-- `T_0 = 1`, `T_{j+1} = C(x_j) T_j`, with `C(y) = rowComp (r · (y)) n` the row companion at `y` and
`x_j = x₀ gʲ`. -/
noncomputable def orbT (r : ℕ → K[X]) (n : ℕ) (g x₀ : K) : ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 1
  | j + 1 => rowComp (fun l => (r l).eval (x₀ * g ^ j)) n * orbT r n g x₀ j

/-- `s_0 = 1`, `s_{j+1} = s_j · den(x_j) / num(x_j)`, i.e. `s_j = ∏_{i<j} c''(x_i)⁻¹` for `c'' = num / den`. -/
noncomputable def orbS (num den : K[X]) (g x₀ : K) : ℕ → K
  | 0 => 1
  | j + 1 => orbS num den g x₀ j * (den.eval (x₀ * g ^ j) / num.eval (x₀ * g ^ j))

/-- **MINCERT's witness matrix** `𝕄 = ∑_{j ≤ d+1} e_j s_j (D(x_j) / D(x_0)) Λᵏ T_j` (MINCERT_FORMAT.md §5.4). -/
noncomputable def witnessM (r : ℕ → K[X]) (n k : ℕ) (num den D : K[X]) (g x₀ : K) (d : ℕ) :
    Matrix (Incr k n) (Incr k n) K :=
  ∑ j ∈ Finset.range (d + 2), ((orbE g d).coeff j * orbS num den g x₀ j * (D.eval (x₀ * g ^ j) / D.eval x₀)) •
    wedgeMat (orbT r n g x₀ j) k

/-- The one-step matrices `U_j = (den(x_j) D(x_{j+1}) / (num(x_j) D(x_j))) Λᵏ C(x_j)`. -/
noncomputable def witnessU (r : ℕ → K[X]) (n k : ℕ) (num den D : K[X]) (g x₀ : K) (j : ℕ) :
    Matrix (Incr k n) (Incr k n) K :=
  (den.eval (x₀ * g ^ j) * D.eval (x₀ * g ^ (j + 1)) / (num.eval (x₀ * g ^ j) * D.eval (x₀ * g ^ j))) •
    wedgeMat (rowComp (fun l => (r l).eval (x₀ * g ^ j)) n) k

variable {r : ℕ → K[X]} {n k : ℕ} {num den D : K[X]} {g x₀ : K} {d : ℕ}

lemma orbProd_witnessU (hD : ∀ j ≤ d, D.eval (x₀ * g ^ j) ≠ 0) :
    ∀ j ≤ d + 1, orbProd (witnessU r n k num den D g x₀) j =
      (orbS num den g x₀ j * (D.eval (x₀ * g ^ j) / D.eval x₀)) • wedgeMat (orbT r n g x₀ j) k := by
  intro j hj
  induction j with
  | zero =>
    have h0 : D.eval x₀ ≠ 0 := by simpa using hD 0 (Nat.zero_le _)
    rw [orbProd, orbS, orbT, wedgeMat_one, pow_zero, mul_one, div_self h0, mul_one, one_smul]
  | succ j ih =>
    rw [orbProd, ih (by omega), witnessU, orbT, orbS, wedgeMat_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hDj := hD j (by omega)
    field_simp

theorem witnessM_eq_orbM (hD : ∀ j ≤ d, D.eval (x₀ * g ^ j) ≠ 0) :
    witnessM r n k num den D g x₀ d = orbM (witnessU r n k num den D g x₀) g d := by
  rw [witnessM, orbM]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [orbProd_witnessU hD j (by have := Finset.mem_range.1 hj; omega), smul_smul]
  congr 1
  ring

/-- `L = num D r_n` and `N = den D(g x) B_k`: the class system in the form `L w(g x) = N w(x)`. -/
lemma classSys_LN {w : Incr k n → K[X]} (hsys : ClassSys r n k num den D g w) (I : Incr k n) :
    num * D * r n * (w I).comp (C g * X) =
      ∑ J, (Matrix.of fun I J => den * D.comp (C g * X) * wedgePoly r n k I J) I J * w J := by
  rw [hsys I, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [of_apply]; ring

/-- The evaluations of the class system at `x_j` are `L(x_j) U_j`. -/
lemma classSys_hU (hr : ∀ j ≤ d, (r n).eval (x₀ * g ^ j) ≠ 0) (hnum : ∀ j ≤ d, num.eval (x₀ * g ^ j) ≠ 0)
    (hD : ∀ j ≤ d, D.eval (x₀ * g ^ j) ≠ 0) :
    ∀ j ≤ d, (num * D * r n).eval (x₀ * g ^ j) ≠ 0 ∧
      (Matrix.of fun I J => den * D.comp (C g * X) * wedgePoly r n k I J).map (evalRingHom (x₀ * g ^ j)) =
        (num * D * r n).eval (x₀ * g ^ j) • witnessU r n k num den D g x₀ j := by
  intro j hj
  have hy : (r n).eval (x₀ * g ^ j) ≠ 0 := hr j hj
  have hL : (num * D * r n).eval (x₀ * g ^ j) ≠ 0 := by
    rw [eval_mul, eval_mul]
    exact mul_ne_zero (mul_ne_zero (hnum j hj) (hD j hj)) hy
  refine ⟨hL, ?_⟩
  have hW := wedgePoly_eval (k := k) r (x₀ * g ^ j) hy
  ext I J
  have hIJ := congrFun (congrFun hW I) J
  rw [map_apply, coe_evalRingHom] at hIJ
  rw [map_apply, of_apply, coe_evalRingHom, eval_mul, eval_mul, hIJ, witnessU, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, eval_comp, eval_mul, eval_C,
    eval_X, eval_mul, eval_mul]
  have hgy : g * (x₀ * g ^ j) = x₀ * g ^ (j + 1) := by ring
  rw [hgy]
  have h1 := hnum j hj
  have h2 := hD j hj
  field_simp

/-- **S10 (C's Lemma 9, MINCERT form).**  Let `w` be a vector of polynomials of degree `≤ d` indexed by the
`k`-subsets of `Fin n`, solving the class system (★) in polynomial form
`num · D · r_n · w(g x) = den · D(g x) · B_k(x) w(x)`, `B_k = wedgePoly r n k = r_n Λᵏ C` (S3).  If `x₀ ≠ 0`,
`g⁰, …, g^d` are distinct, `r_n`, `num`, `D` do not vanish at `x_j = x₀ gʲ` for `j ≤ d`, and the witness matrix
`𝕄 = witnessM` is nonsingular, then `w = 0`. -/
theorem no_solution_of_witness (hx₀ : x₀ ≠ 0) (hg : ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j)
    (hr : ∀ j ≤ d, (r n).eval (x₀ * g ^ j) ≠ 0) (hnum : ∀ j ≤ d, num.eval (x₀ * g ^ j) ≠ 0)
    (hD : ∀ j ≤ d, D.eval (x₀ * g ^ j) ≠ 0) (hM : (witnessM r n k num den D g x₀ d).det ≠ 0)
    (w : Incr k n → K[X]) (hdeg : ∀ I, (w I).natDegree ≤ d) (hsys : ClassSys r n k num den D g w) : w = 0 := by
  rw [witnessM_eq_orbM hD] at hM
  exact eq_zero_of_orbit_sys g x₀ d hx₀ hg _ _ w hdeg (classSys_LN hsys) _ (classSys_hU hr hnum hD) hM

/-- The same with the inverse certificate `𝕄 B = 1`. -/
theorem no_solution_of_witness_inv (hx₀ : x₀ ≠ 0) (hg : ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j)
    (hr : ∀ j ≤ d, (r n).eval (x₀ * g ^ j) ≠ 0) (hnum : ∀ j ≤ d, num.eval (x₀ * g ^ j) ≠ 0)
    (hD : ∀ j ≤ d, D.eval (x₀ * g ^ j) ≠ 0) (B : Matrix (Incr k n) (Incr k n) K)
    (hB : witnessM r n k num den D g x₀ d * B = 1)
    (w : Incr k n → K[X]) (hdeg : ∀ I, (w I).natDegree ≤ d) (hsys : ClassSys r n k num den D g w) : w = 0 :=
  no_solution_of_witness hx₀ hg hr hnum hD (det_ne_zero_of_mul_eq_one hB) w hdeg hsys

/-- **S10, rank `m - 1`** (MINCERT's `resolved` classes): if `ker 𝕄 ⊆ K v₀` (e.g. `B 𝕄 = 1 - v₀ fᵀ`,
`ker_le_span_of_mul_eq`), any two solutions of degree `≤ d` of (★), the first nonzero, are proportional. -/
theorem eq_smul_of_witness (hx₀ : x₀ ≠ 0) (hg : ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j)
    (hr : ∀ j ≤ d, (r n).eval (x₀ * g ^ j) ≠ 0) (hnum : ∀ j ≤ d, num.eval (x₀ * g ^ j) ≠ 0)
    (hD : ∀ j ≤ d, D.eval (x₀ * g ^ j) ≠ 0) (v₀ : Incr k n → K)
    (hker : ∀ v, witnessM r n k num den D g x₀ d *ᵥ v = 0 → ∃ c : K, v = c • v₀)
    (w u : Incr k n → K[X]) (hw : w ≠ 0) (hdegw : ∀ I, (w I).natDegree ≤ d) (hdegu : ∀ I, (u I).natDegree ≤ d)
    (hsysw : ClassSys r n k num den D g w) (hsysu : ClassSys r n k num den D g u) :
    ∃ μ : K, u = fun I => C μ * w I := by
  rw [witnessM_eq_orbM hD] at hker
  exact eq_smul_of_orbit_sys g x₀ d hx₀ hg _ _ _ (classSys_hU hr hnum hD) w u hw hdegw hdegu
    (classSys_LN hsysw) (classSys_LN hsysu) v₀ hker

end Mincert

end JonesRec.Ore.Sys
