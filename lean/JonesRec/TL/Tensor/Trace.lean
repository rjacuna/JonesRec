import JonesRec.TL.Tensor.Basic

/-!
# The tensor model, IV: the closure

The closure of an `n`-strand endomorphism is the quantum trace `qtr n x = Tr (D^{⊗n} x) = ∑_f w f * x f f` with
the pivotal weight `D = diag (-A², -A⁻²) = U Cᵀ`. (Background, not proved or used here: on diagram maps this is the
Kauffman-bracket evaluation of the closure on the right.) Everything about it is a matrix identity:

* `qtr_zero_one`: the empty closure is `1`;
* `qtr_wrM`: an added closed strand is a loop, `∑ d = loopVal` (for EVERY matrix `x`);
* `qtr_wr_e`: an added strand closed through the end cap–cup closes the last strand, `U D Cᵀ = 1` (every `x`);
* `qtr_comm_of_inter`: cyclicity, from `Matrix.trace_mul_comm`, for `y` intertwining the weights
  (`Inter A y : Dm m * y = y * Dm n`). The end cup and cap intertwine because `d 0 * d 1 = 1`, and `Inter` is
  closed under `wrM` and products, so (in `Tensor.lean`) every morphism intertwines — no basis theorem anywhere.

`Inter` is strictly bigger than the span of the diagram maps (it is the centralizer of the weight grading, e.g. all
diagonal matrices on one strand), which is why it is only the proof device and not the carrier. (Background, not
proved here: this is the closure on the right; the left one `Tr (D⁻¹ x)` agrees with it on the diagram maps but not
on all of `Inter`. The interface only ever closes on the right.)
-/

namespace JonesRec
namespace TLC
namespace Tensor

variable {K : Type*} [Field K] (A : K)

/-- The weight of a bit-string, `∏ d (f j)`. -/
def w (n : ℕ) (f : Fin n → Fin 2) : K := ∏ j, d A (f j)
/-- `D^{⊗n}`, the pivotal weight on `n` strands. -/
def Dm (n : ℕ) : M K n n := Matrix.diagonal (w A n)

/-- The quantum trace `Tr (D^{⊗n} ·)`, as a linear map. -/
noncomputable def qtr (n : ℕ) : M K n n →ₗ[K] K :=
  (Matrix.traceLinearMap (Fin n → Fin 2) K K).comp (LinearMap.mulLeft K (Dm A n))

theorem qtr_apply (n : ℕ) (x : M K n n) : qtr A n x = ∑ f, w A n f * x f f := by
  simp [qtr, Matrix.trace, Dm, Matrix.diagonal_mul]

theorem w_snoc (n : ℕ) (f : Fin n → Fin 2) (a : Fin 2) : w A (n + 1) (Fin.snoc f a) = w A n f * d A a := by
  simp [w, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

theorem qtr_zero_one : qtr A 0 (1 : M K 0 0) = 1 := by simp [qtr_apply, w]

theorem qtr_wrM (n : ℕ) (x : M K n n) : qtr A (n + 1) (wrM x) = loopVal A * qtr A n x := by
  simp only [qtr_apply, sum_snoc, wrM_snoc, w_snoc, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Fin.sum_univ_two, d, loopVal]; ring

/-- `x` intertwines the pivotal weights. -/
def Inter {n m : ℕ} (x : M K n m) : Prop := Dm A m * x = x * Dm A n

theorem inter_iff {n m : ℕ} (x : M K n m) : Inter A x ↔ ∀ f g, w A m f * x f g = x f g * w A n g := by
  simp [Inter, Dm, Matrix.diagonal_mul, Matrix.mul_diagonal, ← Matrix.ext_iff]

theorem inter_one (n : ℕ) : Inter A (1 : M K n n) := by simp [Inter]

theorem inter_mul {n m k : ℕ} {x : M K m k} {y : M K n m} (hx : Inter A x) (hy : Inter A y) : Inter A (x * y) := by
  simp only [Inter] at *
  rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]

theorem inter_wrM {n m : ℕ} {x : M K n m} (hx : Inter A x) : Inter A (wrM x) := by
  rw [inter_iff] at hx ⊢
  intro f g
  rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self g]
  simp only [wrM_snoc, w_snoc]
  split_ifs with h
  · rw [h]; linear_combination d A (g (Fin.last n)) * hx (Fin.init f) (Fin.init g)
  · simp

theorem inter_cupEnd (hA : A ≠ 0) (n : ℕ) : Inter A (cupEnd A n) := by
  rw [inter_iff]
  intro f g
  rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self (Fin.init f)]
  simp only [cupEnd_snoc, w_snoc]
  split_ifs with h
  · subst h
    generalize Fin.init f (Fin.last n) = a
    generalize f (Fin.last (n + 1)) = b
    fin_cases a <;> fin_cases b <;> simp [d, U] <;> field_simp
  · simp

theorem inter_capEnd (hA : A ≠ 0) (n : ℕ) : Inter A (capEnd A n) := by
  rw [inter_iff]
  intro f g
  rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self (Fin.init g)]
  simp only [capEnd_snoc, w_snoc]
  split_ifs with h
  · subst h
    generalize Fin.init g (Fin.last n) = a
    generalize g (Fin.last (n + 1)) = b
    fin_cases a <;> fin_cases b <;> simp [d, C] <;> field_simp
  · simp

/-- Cyclicity of the quantum trace against an intertwiner: `Tr (D x y) = Tr (D y x)` once `D y = y D`. -/
theorem qtr_comm_of_inter {n m : ℕ} (x : M K m n) (y : M K n m) (hy : Inter A y) :
    qtr A n (x * y) = qtr A m (y * x) := by
  simp only [Inter] at hy
  simp only [qtr, LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply]
  rw [← Matrix.mul_assoc (Dm A m), hy, Matrix.mul_assoc y, Matrix.trace_mul_comm y, Matrix.mul_assoc]

theorem cupEnd_mul_capEnd_snoc (n : ℕ) (h : Fin n → Fin 2) (c e : Fin 2) (f : Fin n → Fin 2) (a b : Fin 2) :
    (cupEnd A n * capEnd A n) (Fin.snoc (Fin.snoc h c) e) (Fin.snoc (Fin.snoc f a) b) =
      if h = f then U A c e * C A a b else 0 := by
  simp only [Matrix.mul_apply, cupEnd_snoc, capEnd_snoc]
  simp [ite_mul, Finset.sum_ite_eq']

theorem wr_mul_e_snoc (n : ℕ) (x : M K (n + 1) (n + 1)) (f : Fin n → Fin 2) (a b : Fin 2) (g : Fin n → Fin 2)
    (a' b' : Fin 2) :
    (wrM x * (cupEnd A n * capEnd A n)) (Fin.snoc (Fin.snoc f a) b) (Fin.snoc (Fin.snoc g a') b') =
      ∑ c, x (Fin.snoc f a) (Fin.snoc g c) * (U A c b * C A a' b') := by
  rw [Matrix.mul_apply]
  simp only [sum_snoc, wrM_snoc, cupEnd_mul_capEnd_snoc]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']

/-- Markov: an added strand closed through the end cap–cup closes the last strand, `∑_b d_b U_cb C_ab = [c = a]`. -/
theorem qtr_wr_e (hA : A ≠ 0) (n : ℕ) (x : M K (n + 1) (n + 1)) :
    qtr A (n + 2) (wrM x * (cupEnd A n * capEnd A n)) = qtr A (n + 1) x := by
  rw [qtr_apply, qtr_apply]
  simp only [sum_snoc]
  refine Finset.sum_congr rfl fun f' _ => ?_
  simp only [w_snoc, wr_mul_e_snoc]
  simp only [Fin.sum_univ_two]
  simp [d, U, C]
  field_simp

end Tensor
end TLC
end JonesRec
