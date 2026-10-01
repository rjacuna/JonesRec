import JonesRec.Ore.ZeroWindow

/-! # Pointwise action of polynomial-coefficient Ore operators

Finite lists retain duplicate terms. Their exact twisted product acts on
sequences at every index, avoiding the poles of rational coefficients.
Coefficients lie in K[Q], with q in K; for symbolic q take K = RatFunc ℚ.
-/
namespace JonesRec.Ore.PolyAction
open Polynomial
variable {K : Type*} [Field K]

abbrev Term (K : Type*) [Field K] := ℕ × Polynomial K
abbrev Op (K : Type*) [Field K] := List (Term K)

noncomputable def termAct (q : K) (t : Term K) (f : ℕ → K) (N : ℕ) : K :=
  t.2.eval (q ^ N) * f (N + t.1)

noncomputable def act (q : K) (P : Op K) (f : ℕ → K) (N : ℕ) : K :=
  (P.map (fun t => termAct q t f N)).sum

noncomputable def termMul (q : K) (t u : Term K) : Term K :=
  (t.1 + u.1, t.2 * u.2.comp (C (q ^ t.1) * X))

noncomputable def mul (q : K) (P B : Op K) : Op K :=
  P.flatMap (fun t => B.map (termMul q t))

@[simp] theorem act_nil (q : K) (f : ℕ → K) (N : ℕ) : act q [] f N = 0 := rfl
@[simp] theorem act_cons (q : K) (t : Term K) (P : Op K) (f : ℕ → K) (N : ℕ) :
    act q (t :: P) f N = termAct q t f N + act q P f N := rfl

@[simp] theorem act_append (q : K) (P B : Op K) (f : ℕ → K) (N : ℕ) :
    act q (P ++ B) f N = act q P f N + act q B f N := by
  simp [act, List.sum_append]

theorem termAct_mul (q : K) (t u : Term K) (f : ℕ → K) (N : ℕ) :
    termAct q (termMul q t u) f N = termAct q t (termAct q u f) N := by
  simp only [termAct, termMul, eval_mul, eval_comp, eval_C, eval_X, pow_add]
  rw [mul_comm (q ^ t.1) (q ^ N), Nat.add_assoc, mul_assoc]

theorem act_map_mul (q : K) (t : Term K) (B : Op K) (f : ℕ → K) (N : ℕ) :
    act q (B.map (termMul q t)) f N = termAct q t (act q B f) N := by
  induction B with
  | nil => simp [termAct]
  | cons u B ih =>
    simp only [List.map_cons, act_cons, termAct_mul, ih]
    simp [termAct, mul_add]

/-- The pointwise Ore composition bridge, with no eventual threshold. -/
theorem act_mul (q : K) (P B : Op K) (f : ℕ → K) (N : ℕ) :
    act q (mul q P B) f N = act q P (act q B f) N := by
  induction P with
  | nil => simp [mul]
  | cons t P ih =>
    simp only [mul, List.flatMap_cons, act_append, act_cons]
    rw [act_map_mul, ← ih]
    rfl

/-- An evaluated coefficient of E^i; duplicate terms are summed. -/
noncomputable def coefficient (q : K) (P : Op K) (i N : ℕ) : K :=
  (P.map (fun t => if t.1 = i then t.2.eval (q ^ N) else 0)).sum

theorem act_eq_sum (q : K) (P : Op K) (d : ℕ)
    (hord : ∀ t ∈ P, t.1 ≤ d) (f : ℕ → K) (N : ℕ) :
    act q P f N = ∑ i ∈ Finset.range (d + 1), coefficient q P i N * f (N + i) := by
  induction P with
  | nil => simp [coefficient]
  | cons t P ih =>
    rw [act_cons, ih (fun u hu => hord u (by simp [hu]))]
    simp only [coefficient, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single t.1]
    · simp [termAct]
    · intro i hi hne
      simp [Ne.symm hne]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (hord t (by simp))))).elim

/-- Retain a right factor after checking one sufficiently late zero window.
The original annihilation hypothesis is kept explicit. -/
theorem reduction_zero_tail (q : K) (T B : Op K) (d N₀ : ℕ)
    (hord : ∀ t ∈ T, t.1 ≤ d) (f : ℕ → K)
    (hP : ∀ N, N₀ ≤ N → act q (mul q T B) f N = 0)
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0)
    (hwin : ∀ j < d, act q B f (N₀ + j) = 0) :
    ∀ N, N₀ ≤ N → act q B f N = 0 := by
  apply zero_tail_of_window (act q B f) d N₀ (coefficient q T)
  · intro N hN
    rw [← act_eq_sum q T d hord, ← act_mul]
    exact hP N hN
  · exact hlc
  · exact hwin

/-- Embed the list into the existing localized Ore ring. -/
noncomputable def toOre (q : K) (P : Op K) : QWeyl K q :=
  (P.map (fun t => SkewPolynomial.monomial t.1
    (QRat.ofRat q (algebraMap K[X] (RatFunc K) t.2)))).sum

/-- Polynomial pointwise action agrees with the established germ action. -/
theorem toOre_smul (q : K) [QGeneric q] (P : Op K) (f : ℕ → K) :
    toOre q P • (f : Gm K) = ((act q P f : ℕ → K) : Gm K) := by
  induction P with
  | nil => simp [toOre]; rfl
  | cons t P ih =>
    simp only [toOre, List.map_cons, List.sum_cons, add_smul] at *
    rw [ih, monomial_smul, shiftG_iterate_coe]
    have ht : evQ q (QRat.ofRat q (algebraMap K[X] (RatFunc K) t.2)) =
        ((fun N => t.2.eval (q ^ N) : ℕ → K) : Gm K) := by
      change ((fun N => evq q N (algebraMap K[X] (RatFunc K) t.2) : ℕ → K) : Gm K) = _
      congr 1
      funext N
      simp [evq, RatFunc.eval_algebraMap]
    rw [ht]
    rfl

/-- A verified factor window puts B in the localized annihilator of f. -/
theorem reduction_mem_ann (q : K) [QGeneric q] (T B : Op K) (d N₀ : ℕ)
    (hord : ∀ t ∈ T, t.1 ≤ d) (f : ℕ → K)
    (hP : ∀ N, N₀ ≤ N → act q (mul q T B) f N = 0)
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0)
    (hwin : ∀ j < d, act q B f (N₀ + j) = 0) :
    toOre q B • (f : Gm K) = 0 := by
  rw [toOre_smul, germ_eq_zero_iff, Filter.eventually_atTop]
  exact ⟨N₀, reduction_zero_tail q T B d N₀ hord f hP hlc hwin⟩

/-- Applying a polynomial-coefficient operator preserves a zero tail. -/
theorem act_zero_tail (q : K) (P : Op K) (f : ℕ → K) (N₀ : ℕ)
    (hf : ∀ N, N₀ ≤ N → f N = 0) (N : ℕ) (hN : N₀ ≤ N) :
    act q P f N = 0 := by
  induction P with
  | nil => rfl
  | cons t P ih => simp [termAct, hf (N + t.1) (by omega), ih]

/-- Arbitrary-candidate reduction through a verified common-left-multiple
identity T B = U P, expressed as its pointwise action. This also permits
independent testing of a left cofactor. -/
theorem candidate_mem_ann (q : K) [QGeneric q] (P T B U : Op K) (d N₀ : ℕ)
    (hord : ∀ t ∈ T, t.1 ≤ d) (f : ℕ → K)
    (hidentity : ∀ N, act q (mul q T B) f N = act q (mul q U P) f N)
    (hP : ∀ N, N₀ ≤ N → act q P f N = 0)
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0)
    (hwin : ∀ j < d, act q B f (N₀ + j) = 0) :
    toOre q B • (f : Gm K) = 0 := by
  apply reduction_mem_ann q T B d N₀ hord f _ hlc hwin
  intro N hN
  rw [hidentity, act_mul]
  exact act_zero_tail q U (act q P f) N₀ hP N hN

end JonesRec.Ore.PolyAction
