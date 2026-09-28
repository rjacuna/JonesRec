import Mathlib

/-!
# The tensor model of the Temperley–Lieb category, I: strands, generators, `wr`

A strand is a tensor factor of `V = K²`; `n` strands is `V^{⊗n}`, whose standard basis is indexed by bit-strings
`Fin n → Fin 2`; a map from `n` strands to `m` strands is a matrix `M K n m` (rows = target), so that composition is
the matrix product. The cup and cap are the Kauffman-bracket tensors `U`, `C = U⁻¹`, placed on the LAST two strands
(`cupEnd`, `capEnd`); a strand is added on the right by `wrM` (`x ⊗ 1`); the cup at position `i` of `n` strands is
`wrM^(n - i) (cupEnd i)`, by recursion on `n` (`cupP`). Positions `i > n` clamp to the last one.

Nothing here has a hypothesis on `A`.
-/

namespace JonesRec
namespace TLC
namespace Tensor

variable {K : Type*} [Field K]

/-- Maps from `n` strands to `m` strands: matrices indexed by bit-strings, i.e. linear maps
`(K²)^{⊗n} → (K²)^{⊗m}` in the standard basis. Rows are indexed by the target, so `comp = (*)`. -/
abbrev M (K : Type*) (n m : ℕ) : Type _ := Matrix (Fin m → Fin 2) (Fin n → Fin 2) K

variable (A : K)

/-- The cup tensor, `U = A e₀₁ - A⁻¹ e₁₀`. -/
def U : Fin 2 → Fin 2 → K := ![![0, A], ![-A⁻¹, 0]]
/-- The cap tensor, `C = U⁻¹` as a matrix. -/
def C : Fin 2 → Fin 2 → K := ![![0, -A], ![A⁻¹, 0]]
/-- The strand weight, `diag (U Cᵀ) = (-A², -A⁻²)`. -/
def d : Fin 2 → K := ![-(A ^ 2), -(A⁻¹ ^ 2)]
/-- The loop value, `∑ d = -(A² + A⁻²)`. -/
def loopVal : K := -(A ^ 2 + A⁻¹ ^ 2)

/-! ### Primitives: add a strand on the right, cup and cap on the last two strands -/

/-- `x ⊗ 1`: the same map with a through strand added on the right (the last tensor factor). -/
def wrM {n m : ℕ} (x : M K n m) : M K (n + 1) (m + 1) :=
  fun f g => if f (Fin.last m) = g (Fin.last n) then x (Fin.init f) (Fin.init g) else 0

/-- `1_n ⊗ U : n → n + 2`, the cup on the last two strands (`n, n + 1`, zero-based). -/
def cupEnd (n : ℕ) : M K n (n + 2) :=
  fun f g => if Fin.init (Fin.init f) = g then U A (Fin.init f (Fin.last n)) (f (Fin.last (n + 1))) else 0

/-- `1_n ⊗ C : n + 2 → n`, the cap on the last two strands. -/
def capEnd (n : ℕ) : M K (n + 2) n :=
  fun f g => if f = Fin.init (Fin.init g) then C A (Fin.init g (Fin.last n)) (g (Fin.last (n + 1))) else 0

/-- The cup at position `i ≤ n` of `n` strands, by recursion on `n`: `wr` of the smaller one unless `i = n`, the
last position. (Positions `i > n` are a junk range, clamped to the last one; `Cat.lean` never reaches it.) -/
def cupP : (n i : ℕ) → M K n (n + 2)
  | 0, _ => cupEnd A 0
  | n + 1, i => if i ≤ n then wrM (cupP n i) else cupEnd A (n + 1)

/-- The cap at position `i` of `n` strands, by the same recursion. -/
def capP : (n i : ℕ) → M K (n + 2) n
  | 0, _ => capEnd A 0
  | n + 1, i => if i ≤ n then wrM (capP n i) else capEnd A (n + 1)

theorem cupP_succ_of_le (n i : ℕ) (h : i ≤ n) : cupP A (n + 1) i = wrM (cupP A n i) := by simp [cupP, h]
theorem cupP_self (n : ℕ) : cupP A n n = cupEnd A n := by
  cases n with
  | zero => rfl
  | succ n => simp [cupP]
theorem cupP_of_ge (n i : ℕ) (h : n ≤ i) : cupP A n i = cupEnd A n := by
  cases n with
  | zero => rfl
  | succ n => simp [cupP, show ¬ i ≤ n by omega]
theorem capP_succ_of_le (n i : ℕ) (h : i ≤ n) : capP A (n + 1) i = wrM (capP A n i) := by simp [capP, h]
theorem capP_self (n : ℕ) : capP A n n = capEnd A n := by
  cases n with
  | zero => rfl
  | succ n => simp [capP]
theorem capP_of_ge (n i : ℕ) (h : n ≤ i) : capP A n i = capEnd A n := by
  cases n with
  | zero => rfl
  | succ n => simp [capP, show ¬ i ≤ n by omega]

/-! ### The one sum decomposition and the snoc characterisations -/

omit [Field K] in
/-- A sum over `Fin (k + 1) → α` is a sum over `Fin k → α` and the last value. Use with `simp only`, not `rw`. -/
theorem sum_snoc {α β : Type*} [Fintype α] [AddCommMonoid β] {k : ℕ} (F : (Fin (k + 1) → α) → β) :
    ∑ h, F h = ∑ h' : Fin k → α, ∑ a : α, F (Fin.snoc h' a) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => α) (fun p => F (Fin.snocEquiv (fun _ => α) p)) F (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

@[simp] theorem wrM_snoc {n m : ℕ} (x : M K n m) (f : Fin m → Fin 2) (a : Fin 2) (g : Fin n → Fin 2) (b : Fin 2) :
    wrM x (Fin.snoc f a) (Fin.snoc g b) = if a = b then x f g else 0 := by
  simp [wrM, Fin.snoc_last, Fin.init_snoc]

@[simp] theorem cupEnd_snoc (n : ℕ) (f : Fin n → Fin 2) (a b : Fin 2) (g : Fin n → Fin 2) :
    cupEnd A n (Fin.snoc (Fin.snoc f a) b) g = if f = g then U A a b else 0 := by
  simp [cupEnd, Fin.snoc_last, Fin.init_snoc]

@[simp] theorem capEnd_snoc (n : ℕ) (f : Fin n → Fin 2) (g : Fin n → Fin 2) (a b : Fin 2) :
    capEnd A n f (Fin.snoc (Fin.snoc g a) b) = if f = g then C A a b else 0 := by
  simp [capEnd, Fin.snoc_last, Fin.init_snoc]

omit [Field K] in
/-- Matrix extensionality along `Fin.snoc_init_self` on both indices. -/
theorem ext_snoc {k l : ℕ} {x y : Matrix (Fin (k + 1) → Fin 2) (Fin (l + 1) → Fin 2) K}
    (h : ∀ f a g b, x (Fin.snoc f a) (Fin.snoc g b) = y (Fin.snoc f a) (Fin.snoc g b)) : x = y := by
  ext f g
  rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self g]
  exact h _ _ _ _

/-! ### `wr` is a linear functor -/

theorem wrM_mul {n m k : ℕ} (x : M K m k) (y : M K n m) : wrM (x * y) = wrM x * wrM y := by
  apply ext_snoc
  intro f a g b
  simp only [wrM_snoc, Matrix.mul_apply, sum_snoc]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq']

theorem wrM_one (n : ℕ) : wrM (1 : M K n n) = 1 := by
  apply ext_snoc
  intro f a g b
  simp only [wrM_snoc, Matrix.one_apply, Fin.snoc_inj]
  by_cases hab : a = b <;> by_cases hfg : f = g <;> simp [hab, hfg]

theorem wrM_add {n m : ℕ} (x y : M K n m) : wrM (x + y) = wrM x + wrM y := by
  ext f g; simp only [wrM, Matrix.add_apply]; split_ifs <;> simp

theorem wrM_smul {n m : ℕ} (c : K) (x : M K n m) : wrM (c • x) = c • wrM x := by
  ext f g; simp only [wrM, Matrix.smul_apply]; split_ifs <;> simp

theorem wrM_zero (n m : ℕ) : wrM (0 : M K n m) = 0 := by ext f g; simp [wrM]

end Tensor
end TLC
end JonesRec
