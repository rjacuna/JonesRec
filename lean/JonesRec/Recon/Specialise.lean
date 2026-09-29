import JonesRec.Engine.Algorithm
import JonesRec.Engine.SixJFacts
import JonesRec.Recon.Integrality
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The engine at every point where its own denominators are nonzero

`Integrality.lean` proves that the engine computes the Jones polynomial, `Engine.jones A w n = jonesPoly w n (A)`
(`jones_eq_eval`), at every `A ≠ 0` with `[k]_A ≠ 0` for `1 ≤ k ≤ 30n + 8`.  That order comes from the q-series
proofs of the 6j facts (`Table.sixjFacts_of_generic`, `Table.sixj_inverse_generic`, which ask for order
`6(2n + j) + 8`), not from anything the engine divides by.  This file lowers it to `3n + 1`, which is the engine's
own requirement, and proves at the same points the two facts behind the engine's shortcuts for runs of `σ₂`.

**Headlines** (namespace `JonesRec.Recon`).  Throughout, `A ≠ 0` in a field `K` and `[k]_A ≠ 0` for `1 ≤ k ≤ 3n + 1`.
* `jones_eq_eval_engine`: for a 3-braid knot word `w`,
  `Engine.jones A w n = eval₂ (Int.castRingHom K) A (jonesPoly w n)`.  `jones_zmod_engine` is the case `K = ZMod p`.
* `sixj_inverse_at`: for `j ≤ 3n`, `Uᵀ diag(D) U diag(g) = 1`, with `U = sixjRec A n j` (the table built by the row
  recurrence), `D = normD A n j` and `g = normG A n j`.  This is the hypothesis of `SigmaPower.sigma_pow`.
* `sigma2_pow_at`: for `j ≤ 3n` and every `r`, `ρ_j(σ₂)^r = U diag(tʳ g) Uᵀ diag(D)`, with `t` the twist
  eigenvalues.  The right side is how `BraidRep.sigma2(sign, r)` in `skein/modjones.py` builds a run of `r` equal
  `σ₂`-letters, in one product.
* `closureRuns_eq`: the Markov closure computed from runs `(letter, r)` in the engine's way — a `σ₂`-run as that one
  product, a `σ₁`/`σ₃`-run as the `r`-th power of its diagonal, and the trace by `TraceWord.traceWord` — equals
  `Engine.closure` of the expanded word.  Together with `jones_eq_eval_engine`, the run-collapsed closure therefore
  gives the Jones polynomial at every point where the engine's denominators are nonzero.

**Why `3n + 1`.**  The engine divides by `A`, by `A² - A⁻²` (inside `[k]`), by `[n + 1]`, by factorials `[m]!` with
`m ≤ 3n` (in `tet`), by `Δ_e = ±[e + 1]` with `e ≤ 2n` (in `normG`), and by theta nets `θ(a, b, c)` (in `recouple`
and `normD`).  A theta net is nonzero exactly when `[k] ≠ 0` for `k ≤ (a + b + c)/2 + 1`, and the largest net the
engine meets is `θ(n, 3n, 2n)`, in the block `j = 3n`, with `[3n + 1]!` in its numerator.  So the conditions on the
divisors are exactly `A ≠ 0` and `[k] ≠ 0` for `k ≤ 3n + 1`.  The row recurrence (`sixjRec`) also divides, by the
determinant of each row's sample system and by a leading coefficient, but these are guards: when either is zero
the row is computed directly.

**The mathematics.**  The proof specialises from the transcendental point.  Write `X` for the variable of
`RatFunc K`.  At `X` every `[k]` is nonzero (`qint_X_ne`), so `jones_eq_eval` and the 6j theorems hold there.  The
relation `Sp A x a`, "`x = p / q` with `q(A) ≠ 0` and `a = p(A) / q(A)`", is closed under the ring operations,
under division by an element whose value is nonzero, and under finite sums and products; the value is unique
(`sp_unique`).  Each engine quantity at `X` specialises to the same quantity at `A` when its divisors at `A` are
nonzero (`sp_qint`, `sp_theta_of`, `sp_tet`, `sp_sixjRow`, `sp_normD`, `sp_normG`, `spM_sigma2`, `sp_closure`,
`sp_jones`), and so does the evaluation of a Laurent polynomial (`sp_eval₂`).  So both sides of an identity at `X`
specialise, and uniqueness gives the identity at `A`.

The recurrence needs one more step.  At `X` the 6j table satisfies a three-term relation in the row label
(`Table.sixjFacts_of_generic` and `Engine.tridiag_of_facts`).  `local_of_sp` carries it to `A` at every row whose
sample system is nonsingular at `A`: the system is then nonsingular at `X`, so Cramer's rule at `X` gives the
relation's coefficients, and these specialise.  `rowsRec_eq_of_local` shows that this local relation is all the
recurrence needs, whichever branch each row takes.  Hence `sixjRec A n j = sixjDirect A n j` (`sixjRec_eq_at`).

**What Mathlib supplies.**  The field `RatFunc K` and the injectivity of `K[X] → RatFunc K`, `X ^ m - C 1 ≠ 0`,
induction on Laurent polynomials, and matrix algebra (a one-sided inverse of a square matrix is two-sided).

**What this does not claim.**  That the Python engine computes these Lean functions is checked by reading and by
tests (see `Engine/Algorithm.lean`); it is not proved here.
-/

namespace JonesRec.Recon.Specialise
open Polynomial

variable {K : Type*} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- `x` specialises to `a` at `X ↦ A`: `x = p/q` with `q(A) ≠ 0` and `a = p(A)/q(A)`. -/
def Sp (A : K) (x : RatFunc K) (a : K) : Prop :=
  ∃ p q : K[X], q.eval A ≠ 0 ∧ x = ι p / ι q ∧ a = p.eval A / q.eval A

variable {A : K}

theorem ne_zero_of_eval {q : K[X]} (h : q.eval A ≠ 0) : ι q ≠ 0 := by
  intro h0
  apply h
  rw [(RatFunc.algebraMap_injective K).eq_iff.mp (h0.trans (map_zero _).symm)]
  simp

theorem sp_unique {x : RatFunc K} {a b : K} (ha : Sp A x a) (hb : Sp A x b) : a = b := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := ha
  obtain ⟨p', q', hq', hx, rfl⟩ := hb
  have h1 := ne_zero_of_eval hq
  have h2 := ne_zero_of_eval hq'
  rw [div_eq_div_iff h1 h2, ← map_mul, ← map_mul] at hx
  have hx' := congrArg (Polynomial.eval A) ((RatFunc.algebraMap_injective K) hx)
  simp only [eval_mul] at hx'
  rw [div_eq_div_iff hq hq', hx']

theorem sp_poly (p : K[X]) : Sp A (ι p) (p.eval A) :=
  ⟨p, 1, by simp, by simp, by simp⟩

theorem sp_C (c : K) : Sp A (ι (C c)) c := by
  simpa using sp_poly (A := A) (C c)

theorem sp_X : Sp A RatFunc.X A := by
  simpa [RatFunc.algebraMap_X] using sp_poly (A := A) X

theorem sp_zero : Sp A 0 0 := by simpa using sp_C (A := A) 0
theorem sp_one : Sp A 1 1 := by simpa using sp_C (A := A) 1

theorem sp_add {x y : RatFunc K} {a b : K} (hx : Sp A x a) (hy : Sp A y b) : Sp A (x + y) (a + b) := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  obtain ⟨p', q', hq', rfl, rfl⟩ := hy
  refine ⟨p * q' + p' * q, q * q', by simp [hq, hq'], ?_, ?_⟩
  · rw [div_add_div _ _ (ne_zero_of_eval hq) (ne_zero_of_eval hq')]; simp only [map_add, map_mul]; ring
  · rw [div_add_div _ _ hq hq']; simp only [eval_add, eval_mul]; ring

theorem sp_mul {x y : RatFunc K} {a b : K} (hx : Sp A x a) (hy : Sp A y b) : Sp A (x * y) (a * b) := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  obtain ⟨p', q', hq', rfl, rfl⟩ := hy
  refine ⟨p * p', q * q', by simp [hq, hq'], ?_, ?_⟩
  · rw [div_mul_div_comm]; simp
  · rw [div_mul_div_comm]; simp

theorem sp_neg {x : RatFunc K} {a : K} (hx : Sp A x a) : Sp A (-x) (-a) := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  exact ⟨-p, q, hq, by simp [neg_div], by simp [neg_div]⟩

theorem sp_sub {x y : RatFunc K} {a b : K} (hx : Sp A x a) (hy : Sp A y b) : Sp A (x - y) (a - b) := by
  simpa [sub_eq_add_neg] using sp_add hx (sp_neg hy)

theorem sp_inv {x : RatFunc K} {a : K} (hx : Sp A x a) (ha : a ≠ 0) : Sp A x⁻¹ a⁻¹ := by
  obtain ⟨p, q, hq, rfl, rfl⟩ := hx
  have hp : p.eval A ≠ 0 := by intro h; apply ha; simp [h]
  exact ⟨q, p, hp, by rw [inv_div], by rw [inv_div]⟩

theorem sp_div {x y : RatFunc K} {a b : K} (hx : Sp A x a) (hy : Sp A y b) (hb : b ≠ 0) :
    Sp A (x / y) (a / b) := by
  simpa [div_eq_mul_inv] using sp_mul hx (sp_inv hy hb)

theorem sp_pow {x : RatFunc K} {a : K} (hx : Sp A x a) : ∀ m : ℕ, Sp A (x ^ m) (a ^ m)
  | 0 => by simpa using sp_one
  | m + 1 => by simpa [pow_succ] using sp_mul (sp_pow hx m) hx

theorem sp_zpow {x : RatFunc K} {a : K} (hx : Sp A x a) (ha : a ≠ 0) (m : ℤ) : Sp A (x ^ m) (a ^ m) := by
  cases m with
  | ofNat m => simpa using sp_pow hx m
  | negSucc m => simpa using sp_inv (sp_pow hx (m + 1)) (pow_ne_zero _ ha)

theorem sp_intCast (z : ℤ) : Sp A (z : RatFunc K) (z : K) := by
  simpa using sp_C (A := A) (z : K)

theorem sp_neg_one_pow (m : ℕ) : Sp A ((-1 : RatFunc K) ^ m) ((-1 : K) ^ m) :=
  sp_pow (sp_neg sp_one) m

theorem sp_list_prod {ι' : Type*} (l : List ι') {f : ι' → RatFunc K} {g : ι' → K}
    (h : ∀ i ∈ l, Sp A (f i) (g i)) : Sp A (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => simpa using sp_one
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact sp_mul (h i (by simp)) (ih fun k hk => h k (by simp [hk]))

theorem sp_list_sum {ι' : Type*} (l : List ι') {f : ι' → RatFunc K} {g : ι' → K}
    (h : ∀ i ∈ l, Sp A (f i) (g i)) : Sp A (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => simpa using sp_zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact sp_add (h i (by simp)) (ih fun k hk => h k (by simp [hk]))

theorem sp_finset_sum {ι' : Type*} (s : Finset ι') {f : ι' → RatFunc K} {g : ι' → K}
    (h : ∀ i ∈ s, Sp A (f i) (g i)) : Sp A (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sp_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact sp_add (h i (by simp)) (ih fun k hk => h k (by simp [hk]))

/-- A value that specialises to something nonzero is nonzero. -/
theorem ne_zero_of_sp {x : RatFunc K} {a : K} (hx : Sp A x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl; exact ha (sp_unique hx sp_zero)

/-! ### The engine's scalar functions -/

noncomputable abbrev XX : RatFunc K := RatFunc.X

theorem sp_qint (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (k : ℕ) :
    Sp A (Engine.qint (XX : RatFunc K) k) (Engine.qint A k) := by
  unfold Engine.qint
  exact sp_div (sp_sub (sp_zpow sp_X hA _) (sp_zpow sp_X hA _)) (sp_sub (sp_zpow sp_X hA _) (sp_zpow sp_X hA _)) h4

theorem sp_qfact (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) :
    ∀ k : ℕ, Sp A (Engine.qfact (XX : RatFunc K) k) (Engine.qfact A k)
  | 0 => by simpa [Engine.qfact] using sp_one
  | k + 1 => by
    simp only [Engine.qfact]
    exact sp_mul (sp_qfact hA h4 k) (sp_qint hA h4 (k + 1))

theorem sp_loop (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (k : ℕ) :
    Sp A (Engine.loop (XX : RatFunc K) k) (Engine.loop A k) :=
  sp_mul (sp_neg_one_pow k) (sp_qint hA h4 (k + 1))

/-- `θ(a,b,c)` specialises whenever its three denominator factorials are nonzero at `A`. -/
theorem sp_theta (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (a b c : ℕ)
    (hden : Engine.qfact A ((a + b - c) / 2 + (b + c - a) / 2) * Engine.qfact A ((b + c - a) / 2 + (a + c - b) / 2)
      * Engine.qfact A ((a + b - c) / 2 + (a + c - b) / 2) ≠ 0) :
    Sp A (Engine.theta (XX : RatFunc K) a b c) (Engine.theta A a b c) := by
  unfold Engine.theta
  have hf := sp_qfact (A := A) hA h4
  exact sp_div (sp_mul (sp_mul (sp_mul (sp_mul (sp_neg_one_pow _) (hf _)) (hf _)) (hf _)) (hf _))
    (sp_mul (sp_mul (hf _) (hf _)) (hf _)) hden

theorem sp_casimir (hA : A ≠ 0) (e : ℕ) : Sp A (Engine.casimir (XX : RatFunc K) e) (Engine.casimir A e) :=
  sp_add (sp_zpow sp_X hA _) (sp_zpow sp_X hA _)

theorem sp_twist (hA : A ≠ 0) (a b c : ℕ) (pos : Bool) :
    Sp A (Engine.twist (XX : RatFunc K) a b c pos) (Engine.twist A a b c pos) :=
  sp_mul (sp_neg_one_pow _) (sp_zpow sp_X hA _)

/-! ### The generic point: every quantum integer is nonzero at `X` -/

theorem qint_X_ne (k : ℕ) (hk : 1 ≤ k) : Engine.qint (XX : RatFunc K) k ≠ 0 := by
  have hX : (XX : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  -- `X^{2m} - X^{-2m} = X^{-2m} (X^{4m} - 1)` and `X^{4m} - 1 ≠ 0`
  have key : ∀ m : ℕ, 1 ≤ m → (XX : RatFunc K) ^ ((2 * m : ℕ) : ℤ) - XX ^ (-((2 * m : ℕ) : ℤ)) ≠ 0 := by
    intro m hm h
    have h1 : (XX : RatFunc K) ^ (4 * m) - 1 = 0 := by
      have : (XX : RatFunc K) ^ (4 * m) - 1
          = XX ^ ((2 * m : ℕ) : ℤ) * (XX ^ ((2 * m : ℕ) : ℤ) - XX ^ (-((2 * m : ℕ) : ℤ))) := by
        rw [mul_sub, ← zpow_add₀ hX, ← zpow_add₀ hX, add_neg_cancel, zpow_zero, ← zpow_natCast]
        congr 2; push_cast; ring
      rw [this, h, mul_zero]
    have h2 : ι ((X : K[X]) ^ (4 * m) - C 1) = 0 := by
      simp only [map_sub, map_pow, RatFunc.algebraMap_X, map_one]
      simpa using h1
    have h3 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).mp h2
    exact X_pow_sub_C_ne_zero (by omega) (1 : K) h3
  unfold Engine.qint
  refine div_ne_zero (key k hk) ?_
  simpa using key 1 le_rfl


/-! ### The row recurrence: branch-independence under specialisation -/

section Rows
open RowRecurrence

variable {E : Type*} {F : Type*} [Field F] [DecidableEq F]

/-- **`rowsRec_eq` with the recurrence needed only where the engine uses it**: at each row whose sample system is
nonsingular, SOME coefficients satisfy the three-term relation at every column.  Rows where the system is singular
take the direct branch and need nothing. -/
theorem rowsRec_eq_of_local (direct : ℕ → E → F) (x : E → F) (cols : Fin 3 → E) (ver : E)
    (hloc : ∀ a, det3 (sys (direct (a + 2)) (direct (a + 1)) (direct a) cols) ≠ 0 →
      ∃ ca cb cg : F, ∀ e, x e * direct (a + 1) e = ca * direct (a + 2) e + cb * direct (a + 1) e + cg * direct a e) :
    ∀ r, rowsRec direct x cols ver r = direct r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [rowsRec]
    | 1 => simp [rowsRec]
    | a + 2 =>
      have h1 : rowsRec direct x cols ver (a + 1) = direct (a + 1) := ih (a + 1) (by omega)
      have h0 : rowsRec direct x cols ver a = direct a := ih a (by omega)
      rw [rowsRec]
      split_ifs with hbad
      · rfl
      · have hD : det3 (sys (direct (a + 2)) (direct (a + 1)) (direct a) cols) ≠ 0 := fun h => hbad (Or.inl h)
        obtain ⟨ca, cb, cg, hrec⟩ := hloc a hD
        have hdet : (sys (direct (a + 2)) (direct (a + 1)) (direct a) cols).det ≠ 0 := by rwa [← det3_eq]
        have hca : ca ≠ 0 := by
          intro h
          exact hbad (Or.inr (by rw [det3_eq, Da_eq cols hrec, h, mul_zero]))
        rw [h1, h0, cramerCoeff_eq cols hrec hdet, cramerCoeff_eq cols hrec hdet, cramerCoeff_eq cols hrec hdet]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons]
        rw [nextRow_eq hca hrec]
        simp

theorem sp_det3 {M : Matrix (Fin 3) (Fin 3) (RatFunc K)} {N : Matrix (Fin 3) (Fin 3) K}
    (h : ∀ i j, Sp A (M i j) (N i j)) : Sp A (det3 M) (det3 N) := by
  unfold det3
  exact sp_add (sp_sub (sp_mul (h _ _) (sp_sub (sp_mul (h _ _) (h _ _)) (sp_mul (h _ _) (h _ _))))
    (sp_mul (h _ _) (sp_sub (sp_mul (h _ _) (h _ _)) (sp_mul (h _ _) (h _ _)))))
    (sp_mul (h _ _) (sp_sub (sp_mul (h _ _) (h _ _)) (sp_mul (h _ _) (h _ _))))

/-- **The local recurrence at `A` from the generic one.**  If the table at the generic point satisfies the
three-term relation (with any coefficients), every entry specialises, and the sample system of row `a` is
nonsingular AT `A`, then the relation holds at `A` for row `a`, with the specialised Cramer coefficients. -/
theorem local_of_sp (dX : ℕ → E → RatFunc K) (xX : E → RatFunc K) (dA : ℕ → E → K) (xA : E → K)
    (hd : ∀ r e, Sp A (dX r e) (dA r e)) (hx : ∀ e, Sp A (xX e) (xA e)) (α β γ : ℕ → RatFunc K)
    (hrecX : ∀ r e, xX e * dX (r + 1) e = α r * dX (r + 2) e + β r * dX (r + 1) e + γ r * dX r e)
    (cols : Fin 3 → E) (a : ℕ) (hD : det3 (sys (dA (a + 2)) (dA (a + 1)) (dA a) cols) ≠ 0) :
    ∃ ca cb cg : K, ∀ e, xA e * dA (a + 1) e = ca * dA (a + 2) e + cb * dA (a + 1) e + cg * dA a e := by
  have hsys : ∀ i j, Sp A (sys (dX (a + 2)) (dX (a + 1)) (dX a) cols i j) (sys (dA (a + 2)) (dA (a + 1)) (dA a) cols i j) := by
    intro i j
    fin_cases j <;> simp [sys, hd]
  have hDs := sp_det3 hsys
  have hDX : (sys (dX (a + 2)) (dX (a + 1)) (dX a) cols).det ≠ 0 := by
    rw [← det3_eq]; exact ne_zero_of_sp hDs hD
  -- the Cramer coefficients specialise
  have hcr : ∀ j : Fin 3, Sp A (cramerCoeff (dX (a + 2)) (dX (a + 1)) (dX a) xX cols j)
      (cramerCoeff (dA (a + 2)) (dA (a + 1)) (dA a) xA cols j) := by
    intro j
    unfold cramerCoeff
    refine sp_div (sp_det3 fun i k => ?_) hDs hD
    rw [Matrix.updateCol_apply, Matrix.updateCol_apply]
    split_ifs
    · exact sp_mul (hx _) (hd _ _)
    · exact hsys i k
  refine ⟨cramerCoeff (dA (a + 2)) (dA (a + 1)) (dA a) xA cols 0,
    cramerCoeff (dA (a + 2)) (dA (a + 1)) (dA a) xA cols 1,
    cramerCoeff (dA (a + 2)) (dA (a + 1)) (dA a) xA cols 2, fun e => ?_⟩
  have hc := fun j => cramerCoeff_eq (x := xX) cols (hrecX a) hDX j
  have hL := sp_mul (hx e) (hd (a + 1) e)
  have hR := sp_add (sp_add (sp_mul (hcr 0) (hd (a + 2) e)) (sp_mul (hcr 1) (hd (a + 1) e)))
    (sp_mul (hcr 2) (hd a e))
  rw [hc 0, hc 1, hc 2] at hR
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons] at hR
  rw [← hrecX a e] at hR
  exact sp_unique hL hR

end Rows


/-! ### Engine-level specialisation -/

section EngineSp
open Engine

theorem qfact_ne_of {L : ℕ} (hq : ∀ k, 1 ≤ k → k ≤ L → Engine.qint A k ≠ 0) :
    ∀ m, m ≤ L → Engine.qfact A m ≠ 0
  | 0, _ => one_ne_zero
  | m + 1, h => mul_ne_zero (qfact_ne_of hq m (by omega)) (hq (m + 1) (by omega) h)

theorem theta_ne_of {L : ℕ} (hf : ∀ m, m ≤ L → Engine.qfact A m ≠ 0) (a b c : ℕ)
    (hadm : Engine.adm a b c = true) (hL : (a + b + c) / 2 + 1 ≤ L) : Engine.theta A a b c ≠ 0 := by
  rw [adm_iff] at hadm
  unfold Engine.theta
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hf _ ?_)) (hf _ ?_)) (hf _ ?_)) (hf _ ?_))
    (mul_ne_zero (mul_ne_zero (hf _ ?_) (hf _ ?_)) (hf _ ?_)) <;> omega

theorem sp_theta_of (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {L : ℕ}
    (hf : ∀ m, m ≤ L → Engine.qfact A m ≠ 0) (a b c : ℕ)
    (hadm : Engine.adm a b c = true) (hL : (a + b + c) / 2 + 1 ≤ L) :
    Sp A (Engine.theta (XX : RatFunc K) a b c) (Engine.theta A a b c) := by
  rw [adm_iff] at hadm
  refine sp_theta hA h4 a b c (mul_ne_zero (mul_ne_zero (hf _ ?_) (hf _ ?_)) (hf _ ?_)) <;> omega

theorem tet_k_facts {x1 x2 x3 x4 y1 y2 y3 t : ℕ}
    (ht : t < min (min (min y3 y1) y2) y3 + 1 - max (max (max (max 0 x1) x2) x3) x4) :
    x1 ≤ max (max (max (max 0 x1) x2) x3) x4 + t ∧ max (max (max (max 0 x1) x2) x3) x4 + t ≤ y1 := by
  omega

theorem sp_tet (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {L : ℕ}
    (hf : ∀ m, m ≤ L → Engine.qfact A m ≠ 0) (a b e c d f : ℕ)
    (hlab : a ≤ L ∧ b ≤ L ∧ e ≤ L ∧ c ≤ L ∧ d ≤ L ∧ f ≤ L)
    (hdiff : ∀ u ∈ [(a + d + e) / 2, (b + c + e) / 2, (a + b + f) / 2, (c + d + f) / 2],
      ∀ v ∈ [(b + d + e + f) / 2, (a + c + e + f) / 2, (a + b + c + d) / 2], v ≤ u + L) :
    Sp A (Engine.tet (XX : RatFunc K) a b e c d f) (Engine.tet A a b e c d f) := by
  have hq := sp_qfact (A := A) hA h4
  have hinv : ∀ k, k ≤ L → Sp A (Engine.qfact (XX : RatFunc K) k)⁻¹ (Engine.qfact A k)⁻¹ :=
    fun k hk => sp_inv (hq k) (hf k hk)
  obtain ⟨la, lb, le, lc, ld, lf⟩ := hlab
  unfold Engine.tet
  dsimp only
  refine sp_mul (sp_mul ?_ ?_) ?_
  · exact sp_list_prod _ fun v _ => sp_list_prod _ fun u _ => hq _
  · refine sp_list_prod _ fun v hv => hinv v ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · refine sp_list_sum _ fun t ht => ?_
    rw [List.mem_range] at ht
    simp only [List.foldl_cons, List.foldl_nil] at ht ⊢
    obtain ⟨hx1k, hky1⟩ := tet_k_facts ht
    refine sp_mul (sp_mul (sp_mul (sp_neg_one_pow _) (hq _)) (sp_list_prod _ fun u hu => hinv _ ?_))
      (sp_list_prod _ fun v hv => hinv _ ?_)
    · -- `k - u ≤ y₁ - u ≤ L`
      exact tsub_le_iff_left.mpr (le_trans hky1 (hdiff u hu _ (by simp)))
    · -- `v - k ≤ v - x₁ ≤ L`
      exact le_trans (Nat.sub_le_sub_left hx1k v) (tsub_le_iff_left.mpr (hdiff _ (by simp) v hv))

/-- The channel labels: even, at most `2n`, admissible with `(n, j)`. -/
theorem channel_facts (n j : ℕ) (i : Fin (dim n j)) :
    (channels n j).get i % 2 = 0 ∧ (channels n j).get i ≤ 2 * n ∧ Engine.adm ((channels n j).get i) n j = true := by
  have hm : (channels n j).get i ∈ channels n j := List.get_mem _ _
  generalize (channels n j).get i = c at hm ⊢
  simp only [channels, List.mem_filter, List.mem_map, List.mem_range] at hm
  obtain ⟨⟨t, ht, rfl⟩, hadm⟩ := hm
  exact ⟨by omega, by omega, hadm⟩

/-- `[1] ≠ 0` forces `A² - A⁻² ≠ 0`, the denominator of every quantum integer. -/
theorem h4_of {n : ℕ} (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0) :
    A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0 := by
  intro h; apply hq 1 le_rfl (by omega); unfold Engine.qint; rw [h, div_zero]

variable (hA : A ≠ 0) {n : ℕ} (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0)
include hA hq

theorem sp_sixjRow {j : ℕ} (hj : j ≤ 3 * n) (r : ℕ) (k : Fin (dim n j)) :
    Sp A (sixjRow (XX : RatFunc K) n j r k) (sixjRow A n j r k) := by
  have h4 := h4_of hq
  have hf := qfact_ne_of hq
  unfold sixjRow
  split_ifs with hr
  · obtain ⟨hc0, hc1, hc2⟩ := channel_facts n j ⟨r, hr⟩
    obtain ⟨he0, he1, he2⟩ := channel_facts n j k
    generalize (channels n j).get ⟨r, hr⟩ = c at *
    generalize (channels n j).get k = e at *
    unfold recouple
    split_ifs with hadm
    · simp only [Bool.and_eq_true] at hadm
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := hadm
      have h1' := (adm_iff _ _ _).mp h1
      have h2' := (adm_iff _ _ _).mp h2
      have h3' := (adm_iff _ _ _).mp h3
      have h5' := (adm_iff _ _ _).mp h5
      refine sp_div (sp_mul (sp_tet hA h4 hf _ _ _ _ _ _ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ?_
)
          (sp_loop hA h4 _))
        (sp_mul (sp_theta_of hA h4 hf _ _ _ h3 (by omega)) (sp_theta_of hA h4 hf _ _ _ h5 (by omega)))
        (mul_ne_zero (theta_ne_of hf _ _ _ h3 (by omega)) (theta_ne_of hf _ _ _ h5 (by omega)))
      clear hq hf h4 h1 h2 h3 h5
      intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
    · exact sp_zero
  · exact sp_zero

end EngineSp


/-! ### Matrices, the closure and the engine's value -/

section MatSp
open Engine Matrix

/-- Entrywise specialisation of matrices. -/
def SpM {β : Type*} (A : K) (M : Matrix β β (RatFunc K)) (N : Matrix β β K) : Prop := ∀ i k, Sp A (M i k) (N i k)

theorem spM_mul {β : Type*} [Fintype β] {M M' : Matrix β β (RatFunc K)} {N N' : Matrix β β K}
    (h : SpM A M N) (h' : SpM A M' N') : SpM A (M * M') (N * N') := fun i k => by
  simp only [Matrix.mul_apply]
  exact sp_finset_sum _ fun j _ => sp_mul (h i j) (h' j k)

theorem spM_diagonal {β : Type*} [DecidableEq β] {d : β → RatFunc K} {d' : β → K} (h : ∀ i, Sp A (d i) (d' i)) :
    SpM A (diagonal d) (diagonal d') := fun i k => by
  simp only [diagonal_apply]
  split_ifs
  · exact h i
  · exact sp_zero

theorem spM_one {β : Type*} [DecidableEq β] : SpM A (1 : Matrix β β (RatFunc K)) (1 : Matrix β β K) := by
  rw [← diagonal_one, ← diagonal_one]; exact spM_diagonal fun _ => sp_one

theorem spM_transpose {β : Type*} {M : Matrix β β (RatFunc K)} {N : Matrix β β K} (h : SpM A M N) :
    SpM A Mᵀ Nᵀ := fun i k => h k i

theorem spM_list_prod {β α : Type*} [Fintype β] [DecidableEq β] (l : List α) {f : α → Matrix β β (RatFunc K)}
    {g : α → Matrix β β K} (h : ∀ x ∈ l, SpM A (f x) (g x)) : SpM A (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => simpa using spM_one
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact spM_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem sp_trace {β : Type*} [Fintype β] {M : Matrix β β (RatFunc K)} {N : Matrix β β K} (h : SpM A M N) :
    Sp A (trace M) (trace N) := by
  simp only [trace, diag]
  exact sp_finset_sum _ fun i _ => h i i

/-- At the transcendental point every order of genericity holds. -/
theorem generic_X (L : ℕ) : QSeries.Generic ((XX : RatFunc K) ^ 2) L :=
  TLC.generic_of_qint (XX : RatFunc K) (N := L) fun k hk _ => qint_X_ne k hk

variable (hA : A ≠ 0) {n : ℕ} (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0)
include hA hq

/-- `D2[c] = Δ_c / (θ(n,n,c) θ(n,j,c))` specialises: its thetas need `[k] ≠ 0` for `k ≤ (n + j + c)/2 + 1 ≤ 3n + 1`. -/
theorem sp_normD {j : ℕ} (hj : j ≤ 3 * n) (i : Fin (dim n j)) :
    Sp A (normD (XX : RatFunc K) n j i) (normD A n j i) := by
  have h4 := h4_of hq
  have hf := qfact_ne_of hq
  obtain ⟨hc0, hc1, hc2⟩ := channel_facts n j i
  unfold normD; dsimp only
  generalize (channels n j).get i = c at *
  have h' := (adm_iff _ _ _).mp hc2
  have hnn : Engine.adm n n c = true := (adm_iff _ _ _).mpr (by omega)
  have hnj : Engine.adm n j c = true := (adm_iff _ _ _).mpr (by omega)
  exact sp_div (sp_loop hA h4 _) (sp_mul (sp_theta_of hA h4 hf _ _ _ hnn (by omega))
    (sp_theta_of hA h4 hf _ _ _ hnj (by omega)))
    (mul_ne_zero (theta_ne_of hf _ _ _ hnn (by omega)) (theta_ne_of hf _ _ _ hnj (by omega)))

/-- `g[e] = θ(n,j,e) θ(n,n,e) / Δ_e` specialises: `Δ_e = ±[e + 1]` with `e ≤ 2n`. -/
theorem sp_normG {j : ℕ} (hj : j ≤ 3 * n) (i : Fin (dim n j)) :
    Sp A (normG (XX : RatFunc K) n j i) (normG A n j i) := by
  have h4 := h4_of hq
  have hf := qfact_ne_of hq
  obtain ⟨hc0, hc1, hc2⟩ := channel_facts n j i
  unfold normG; dsimp only
  generalize (channels n j).get i = c at *
  have h' := (adm_iff _ _ _).mp hc2
  have hnn : Engine.adm n n c = true := (adm_iff _ _ _).mpr (by omega)
  have hnj : Engine.adm n j c = true := (adm_iff _ _ _).mpr (by omega)
  refine sp_div (sp_mul (sp_theta_of hA h4 hf _ _ _ hnj (by omega)) (sp_theta_of hA h4 hf _ _ _ hnn (by omega)))
    (sp_loop hA h4 _) (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hq _ (by omega) (by omega)))

omit hq in
theorem sp_twistVec {j : ℕ} (pos : Bool) (i : Fin (dim n j)) :
    Sp A (twistVec (XX : RatFunc K) n j pos i) (twistVec A n j pos i) :=
  sp_twist hA _ _ _ _

variable [DecidableEq K]

/-- **The row recurrence at a point generic only to order `3n + 1`** reproduces the direct table. -/
theorem sixjRec_eq_at {j : ℕ} (hj : j ≤ 3 * n) : sixjRec A n j = sixjDirect A n j := by
  classical
  have hX : (XX : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨α, β, γ, hrec⟩ := Engine.tridiag_of_facts (XX : RatFunc K) n j
    (Table.sixjFacts_of_generic (XX : RatFunc K) hX (generic_X _) n j le_rfl)
  unfold sixjRec
  split_ifs with h4
  · ext i k
    simp only [Matrix.of_apply]
    rw [rowsRec_eq_of_local (sixjRow A n j) (casimirVec A n j) _ _ fun a hD =>
      local_of_sp (sixjRow (XX : RatFunc K) n j) (casimirVec (XX : RatFunc K) n j) (sixjRow A n j)
        (casimirVec A n j) (sp_sixjRow hA hq hj) (fun e => sp_casimir hA _) α β γ hrec _ a hD]
    simp [sixjRow, sixjDirect, i.isLt]
  · rfl

/-- The recurrence-built table at `X` specialises to the one at `A`: both are the direct table. -/
theorem spM_sixjRec {j : ℕ} (hj : j ≤ 3 * n) [DecidableEq (RatFunc K)] :
    SpM A (sixjRec (XX : RatFunc K) n j) (sixjRec A n j) := by
  rw [sixjRec_eq_at hA hq hj, Table.sixjRec_eq_generic (XX : RatFunc K) RatFunc.X_ne_zero (generic_X _) n j le_rfl]
  intro i k
  simpa [sixjRow, sixjDirect, i.isLt] using sp_sixjRow hA hq hj i.val k

theorem spM_sigma2 {j : ℕ} (hj : j ≤ 3 * n) (pos : Bool) [DecidableEq (RatFunc K)] :
    SpM A (sigma2 (XX : RatFunc K) n j pos) (sigma2 A n j pos) := by
  have hU := spM_sixjRec hA hq hj
  unfold sigma2 SigmaPower.sigma
  exact spM_mul (spM_mul (spM_mul hU (spM_diagonal fun e => sp_mul (sp_twistVec hA pos e) (sp_normG hA hq hj e)))
    (spM_transpose hU)) (spM_diagonal (sp_normD hA hq hj))

theorem sp_closure (w : List ℤ) [DecidableEq (RatFunc K)] :
    Sp A (Engine.closure (XX : RatFunc K) w n) (Engine.closure A w n) := by
  have h4 := h4_of hq
  unfold Engine.closure
  refine sp_list_sum _ fun j hj => ?_
  simp only [totals, List.mem_filter, List.mem_range] at hj
  refine sp_mul (sp_loop hA h4 _) (sp_trace (spM_list_prod _ fun l _ => ?_))
  unfold rho
  split_ifs
  · exact spM_sigma2 hA hq (by omega) _
  · exact spM_diagonal fun i => sp_twist hA _ _ _ _

theorem sp_jones (w : List ℤ) [DecidableEq (RatFunc K)] :
    Sp A (Engine.jones (XX : RatFunc K) w n) (Engine.jones A w n) := by
  unfold Engine.jones
  dsimp only
  have hJ := sp_mul (sp_closure hA hq w) (sp_zpow (sp_X (A := A)) hA (-(writhe w * n * (n + 2))))
  split_ifs
  · exact sp_div hJ (sp_qint hA (h4_of hq) _) (hq _ (by omega) (by omega))
  · exact sp_div (sp_neg hJ) (sp_qint hA (h4_of hq) _) (hq _ (by omega) (by omega))

end MatSp

open LaurentPolynomial in
/-- Evaluating an integral Laurent polynomial at `X` specialises to evaluating it at `A`. -/
theorem sp_eval₂ (hA : A ≠ 0) (P : LaurentPolynomial ℤ) :
    Sp A (eval₂ (Int.castRingHom (RatFunc K)) (Units.mk0 (XX : RatFunc K) RatFunc.X_ne_zero) P)
      (eval₂ (Int.castRingHom K) (Units.mk0 A hA) P) := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using sp_add hp hq
  | C_mul_T m c =>
    rw [map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_mk0,
      eq_intCast, eq_intCast]
    exact sp_mul (sp_intCast c) (sp_zpow sp_X hA m)

end JonesRec.Recon.Specialise

/-! ### Headlines -/

namespace JonesRec.Recon

open Specialise Engine Matrix

variable {K : Type*} [Field K] [DecidableEq K]

/-- **The engine computes the Jones polynomial wherever its own denominators are nonzero**: at every `A ≠ 0` with
`[1], …, [3n + 1] ≠ 0`, in place of the `[1], …, [30n + 8] ≠ 0` of `jones_eq_eval`. -/
theorem jones_eq_eval_engine (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (A : K) (hA : A ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0) :
    Engine.jones A w n = LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPoly w n) := by
  letI : DecidableEq (RatFunc K) := Classical.decEq _
  have hgen := jones_eq_eval w hw n (XX : RatFunc K) RatFunc.X_ne_zero (fun k hk _ => qint_X_ne k hk)
  have h1 := sp_jones hA hq w
  rw [hgen] at h1
  exact sp_unique h1 (sp_eval₂ hA _)

/-- `jones_eq_eval_engine` over `GF(p)`: the `3n + 1` sibling of `jones_zmod`. -/
theorem jones_zmod_engine (p : ℕ) [Fact p.Prime] (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (g : ZMod p)
    (hg : g ≠ 0) (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint g k ≠ 0) :
    Engine.jones g w n = LaurentPolynomial.eval₂ (Int.castRingHom (ZMod p)) (Units.mk0 g hg) (jonesPoly w n) :=
  jones_eq_eval_engine w hw n g hg hq

/-- **The 6j inverse relation at order `3n + 1`**: `Uᵀ diag(D) U diag(g) = 1` for the recurrence-built table
`U = sixjRec A n j` and the norms `D = normD`, `g = normG`, for every `j ≤ 3n`.  This is the hypothesis of
`SigmaPower.sigma_pow`.  `Table.sixj_inverse_generic` proves it at order `6(2n + j) + 8`; here it is specialised
from the transcendental point, and the divisors involved (`θ`s and `Δ_e`) need only `[k] ≠ 0` for `k ≤ 3n + 1`. -/
theorem sixj_inverse_at (A : K) (hA : A ≠ 0) (n : ℕ) (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0)
    (j : ℕ) (hj : j ≤ 3 * n) :
    (sixjRec A n j)ᵀ * diagonal (normD A n j) * sixjRec A n j * diagonal (normG A n j) = 1 := by
  letI : DecidableEq (RatFunc K) := Classical.decEq _
  have hX := Table.sixj_inverse_generic (XX : RatFunc K) RatFunc.X_ne_zero (generic_X _) n j le_rfl
  have hU := spM_sixjRec hA hq hj
  have hS := spM_mul (spM_mul (spM_mul (spM_transpose hU) (spM_diagonal (sp_normD hA hq hj))) hU)
    (spM_diagonal (sp_normG hA hq hj))
  rw [hX] at hS
  ext i k
  exact (sp_unique (spM_one i k) (hS i k)).symm

/-- **A run of `σ₂`-letters in one product, at order `3n + 1`**: for `j ≤ 3n` and every `r`,
`ρ_j(σ₂)^r = U diag(tʳ g) Uᵀ diag(D)` with `U = sixjRec A n j`, `t` the twist eigenvalues, `g = normG` and
`D = normD`.  The right side is `BraidRep.sigma2(sign, r)` of `skein/modjones.py`.  For `r ≥ 1` this is
`SigmaPower.sigma_pow` with `sixj_inverse_at`; for `r = 0` it is the inverse relation read the other way round. -/
theorem sigma2_pow_at (A : K) (hA : A ≠ 0) (n : ℕ) (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0)
    (j : ℕ) (hj : j ≤ 3 * n) (pos : Bool) (r : ℕ) :
    sigma2 A n j pos ^ r = sixjRec A n j * diagonal (fun e => twistVec A n j pos e ^ r * normG A n j e)
      * (sixjRec A n j)ᵀ * diagonal (normD A n j) := by
  have hinv := sixj_inverse_at A hA n hq j hj
  cases r with
  | zero =>
    have h1 : ((sixjRec A n j)ᵀ * diagonal (normD A n j)) * (sixjRec A n j * diagonal (normG A n j)) = 1 := by
      simpa only [Matrix.mul_assoc] using hinv
    have h2 := mul_eq_one_comm.1 h1
    simp only [pow_zero, one_mul]
    rw [← h2]
    simp only [Matrix.mul_assoc]
  | succ r => exact SigmaPower.sigma_pow _ _ _ _ hinv r

/-! ### The closure from runs -/

/-- One run `(letter, r)` as the engine carries it: a `σ₂`-run as the single product `U diag(tʳ g) Uᵀ diag(D)`
(`BraidRep.sigma2(sign, r)`), a `σ₁`- or `σ₃`-run as the `r`-th power of its diagonal (`BraidRep.diag1(sign, r)`). -/
noncomputable def runFactor (A : K) (n j : ℕ) (lr : ℤ × ℕ) : TraceWord.Factor (Fin (dim n j)) K :=
  if lr.1.natAbs = 2 then
    .mat (sixjRec A n j * diagonal (fun e => twistVec A n j (0 < lr.1) e ^ lr.2 * normG A n j e)
      * (sixjRec A n j)ᵀ * diagonal (normD A n j))
  else .diag fun i => twistVec A n j (0 < lr.1) i ^ lr.2

/-- The Markov closure from runs, in the engine's way: `Σ_j Δ_j · trace_word(runs)`. -/
noncomputable def closureRuns (A : K) (runs : List (ℤ × ℕ)) (n : ℕ) : K :=
  ((totals n).map fun j => loop A j * TraceWord.traceWord (runs.map (runFactor A n j))).sum

/-- The word a list of runs stands for. -/
def unrun (runs : List (ℤ × ℕ)) : List ℤ := runs.flatMap fun lr => List.replicate lr.2 lr.1

theorem runFactor_toMat (A : K) (hA : A ≠ 0) (n : ℕ) (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0)
    (j : ℕ) (hj : j ≤ 3 * n) (lr : ℤ × ℕ) :
    (runFactor A n j lr).toMat = rho A n j lr.1 ^ lr.2 := by
  unfold runFactor rho
  split_ifs with h
  · rw [sigma2_pow_at A hA n hq j hj]; rfl
  · simp only [TraceWord.Factor.toMat, sigma1, diagonal_pow]; rfl

/-- **The run-collapsed closure is the closure**, at order `3n + 1`: grouping a word into runs, building each
`σ₂`-run as one product and each diagonal run as a power, and taking the trace by `trace_word` gives
`Engine.closure` of the expanded word.  Runs of length `0` are allowed. -/
theorem closureRuns_eq (A : K) (hA : A ≠ 0) (n : ℕ) (hq : ∀ k, 1 ≤ k → k ≤ 3 * n + 1 → Engine.qint A k ≠ 0)
    (runs : List (ℤ × ℕ)) : closureRuns A runs n = Engine.closure A (unrun runs) n := by
  unfold closureRuns Engine.closure
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [totals, List.mem_filter, List.mem_range] at hj
  have hj' : j ≤ 3 * n := by omega
  rw [TraceWord.traceWord_eq]
  congr 2
  induction runs with
  | nil => simp [unrun]
  | cons lr rest ih =>
    simp only [unrun, List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_replicate, List.prod_replicate] at ih ⊢
    rw [ih, runFactor_toMat A hA n hq j hj' lr]

end JonesRec.Recon

-- Each prints only Lean's three standard axioms.
#print axioms JonesRec.Recon.jones_eq_eval_engine
#print axioms JonesRec.Recon.jones_zmod_engine
#print axioms JonesRec.Recon.sixj_inverse_at
#print axioms JonesRec.Recon.sigma2_pow_at
#print axioms JonesRec.Recon.closureRuns_eq
