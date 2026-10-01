import JonesRec.Holonomic.MultiAction
import JonesRec.QSeries.Basic

/-! Elementary proper-term semantics on the integer lattice. Reciprocal
factorials retain their zero extension, so the cleared identities below include
boundary indices. This file does not assert a multisum closure theorem. -/
namespace JonesRec.Holonomic

structure AffineIndex (r : ℕ) where
  constant : ℤ
  coeff : Fin r → ℤ

namespace AffineIndex
variable {r : ℕ}

def linear (a : AffineIndex r) (n : Index r) : ℤ := ∑ i, a.coeff i * n i
def eval (a : AffineIndex r) (n : Index r) : ℤ := a.constant + a.linear n

theorem linear_add (a : AffineIndex r) (n s : Index r) :
    a.linear (n + s) = a.linear n + a.linear s := by
  simp [linear, mul_add, Finset.sum_add_distrib]

theorem eval_add (a : AffineIndex r) (n s : Index r) :
    a.eval (n + s) = a.eval n + a.linear s := by
  simp [eval, linear_add, add_assoc]

@[simp] theorem linear_single (a : AffineIndex r) (i : Fin r) :
    a.linear (Pi.single i 1) = a.coeff i := by
  classical
  simp [linear, Pi.single_apply]

end AffineIndex

variable {r : ℕ} {K : Type*} [Field K]

noncomputable def reciprocalFactorial (v : K) (a : AffineIndex r) : Seq r K :=
  fun n => QSeries.rf v (a.eval n)

theorem reciprocalFactorial_zero (v : K) (a : AffineIndex r) (n : Index r)
    (h : a.eval n < 0) : reciprocalFactorial v a n = 0 :=
  QSeries.rf_of_neg v h

/-- Unit affine shifts give a polynomially cleared identity, also at the
support wall where one side first becomes zero. -/
theorem reciprocalFactorial_shift (v : K) (a : AffineIndex r) (s : Index r)
    (hs : a.linear s = 1)
    (hv : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m + 1) ≠ 0) :
    ShiftIdentity (reciprocalFactorial v a) s
      (fun n => QSeries.qn v (a.eval n + 1)) (fun _ => 1) := by
  intro n
  simp only [reciprocalFactorial, AffineIndex.eval_add, hs, one_mul]
  exact (QSeries.rf_eq_mul_succ v (a.eval n) (hv (a.eval n))).symm

/-- Cleared factorial ratio for an arbitrary forward integral step. Negative
factorial arguments are included; no ratio is taken at a zero of the term. -/
theorem rf_shift_nat (v : K)
    (hv : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m + 1) ≠ 0) (m : ℤ) (t : ℕ) :
    QSeries.rf v m =
      (∏ i ∈ Finset.range t, QSeries.qn v (m + (i : ℤ) + 1)) *
        QSeries.rf v (m + (t : ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    calc
      QSeries.rf v m =
          (∏ i ∈ Finset.range t, QSeries.qn v (m + (i : ℤ) + 1)) *
            (QSeries.qn v (m + (t : ℤ) + 1) * QSeries.rf v (m + (t : ℤ) + 1)) := by
        rw [← QSeries.rf_eq_mul_succ v _ (hv _)]; exact ih
      _ = _ := by simp only [← mul_assoc, add_assoc]

theorem reciprocalFactorial_shift_nat (v : K) (a : AffineIndex r) (s : Index r)
    (t : ℕ) (hs : a.linear s = (t : ℤ))
    (hv : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m + 1) ≠ 0) :
    ShiftIdentity (reciprocalFactorial v a) s
      (fun n => ∏ i ∈ Finset.range t, QSeries.qn v (a.eval n + (i : ℤ) + 1))
      (fun _ => 1) := by
  intro n
  simp only [reciprocalFactorial, AffineIndex.eval_add, hs, one_mul]
  exact (rf_shift_nat v hv (a.eval n) t).symm

/-- Multiplicative monomial atom with an affine exponent. -/
noncomputable def affinePower (q : K) (a : AffineIndex r) : Seq r K :=
  fun n => q ^ (a.eval n)

theorem affinePower_shift (q : K) (hq : q ≠ 0) (a : AffineIndex r) (s : Index r) :
    ShiftIdentity (affinePower q a) s (fun _ => 1) (fun _ => q ^ (a.linear s)) := by
  intro n
  simp only [affinePower, one_mul, AffineIndex.eval_add, zpow_add₀ hq]
  exact mul_comm _ _

/-- Two reciprocal factorials supply finite support without any cancellation
or division argument. This is a basic source of genuine summation boundaries. -/
noncomputable def intervalFactorials (v : K) (N k : ℤ) : K :=
  QSeries.rf v k * QSeries.rf v (N - k)

theorem intervalFactorials_zero_left (v : K) (N k : ℤ) (hk : k < 0) :
    intervalFactorials v N k = 0 := by
  simp [intervalFactorials, QSeries.rf_of_neg v hk]

theorem intervalFactorials_zero_right (v : K) (N k : ℤ) (hk : N < k) :
    intervalFactorials v N k = 0 := by
  simp [intervalFactorials, QSeries.rf_of_neg v (show N-k < 0 by omega)]

theorem intervalFactorials_support (v : K) (N k : ℤ)
    (hk : intervalFactorials v N k ≠ 0) : 0 ≤ k ∧ k ≤ N := by
  constructor
  · by_contra h
    exact hk (intervalFactorials_zero_left v N k (by omega))
  · by_contra h
    exact hk (intervalFactorials_zero_right v N k (by omega))

theorem intervalFactorials_finite_support (v : K) (N : ℤ) :
    (Function.support (intervalFactorials v N)).Finite := by
  apply (Set.finite_Icc (0 : ℤ) N).subset
  intro k hk
  exact intervalFactorials_support v N k hk

/-- Product of the elementary interval cutoffs on a lattice box. -/
noncomputable def boxFactorials (v : K) (N : Index r) : Seq r K :=
  fun n => ∏ i, intervalFactorials v (N i) (n i)

theorem boxFactorials_support (v : K) (N n : Index r)
    (hn : boxFactorials v N n ≠ 0) : n ∈ Set.Icc (0 : Index r) N := by
  have hi : ∀ i, intervalFactorials v (N i) (n i) ≠ 0 := by
    simpa only [boxFactorials, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left] using hn
  exact ⟨fun i => (intervalFactorials_support v (N i) (n i) (hi i)).1,
    fun i => (intervalFactorials_support v (N i) (n i) (hi i)).2⟩

theorem boxFactorials_finite_support (v : K) (N : Index r) :
    Function.HasFiniteSupport (boxFactorials v N) := by
  apply (Set.finite_Icc (0 : Index r) N).subset
  intro n hn
  exact boxFactorials_support v N n hn

end JonesRec.Holonomic
