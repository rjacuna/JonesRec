import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Matrix.Mul

/-! A bounded coefficient interface for powers of linear orbit factors.
Only the first r Taylor coefficients are required; no derivatives divided
by factorials, characteristic assumptions, or sequence hypotheses occur. -/
namespace JonesRec.Ore.DCurv.TaylorJet
open Polynomial
variable {R : Type*} [CommRing R]

theorem linear_pow_dvd_iff (a : R) (r : ℕ) (f : R[X]) :
    (X - C a) ^ r ∣ f ↔ ∀ j < r, (taylor a f).coeff j = 0 := by
  rw [← map_dvd_iff (taylorEquiv a)]
  change taylor a ((X - C a) ^ r) ∣ taylor a f ↔ _
  rw [taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, X_pow_dvd_iff]

def Agree (a : R) (r : ℕ) (f g : R[X]) : Prop :=
  ∀ j < r, (taylor a f).coeff j = (taylor a g).coeff j

theorem agree_iff_dvd_sub (a : R) (r : ℕ) (f g : R[X]) :
    Agree a r f g ↔ (X - C a)^r ∣ f - g := by
  rw [linear_pow_dvd_iff]
  simp only [Agree, map_sub, coeff_sub, sub_eq_zero]

theorem agree_mul {a : R} {r : ℕ} {f f' g g' : R[X]}
    (hf : Agree a r f f') (hg : Agree a r g g') :
    Agree a r (f*g) (f'*g') := by
  intro j hj
  simp only [taylor_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

theorem agree_add {a : R} {r : ℕ} {f f' g g' : R[X]}
    (hf : Agree a r f f') (hg : Agree a r g g') :
    Agree a r (f+g) (f'+g') := by
  intro j hj
  simp only [map_add, coeff_add, hf j hj, hg j hj]

theorem agree_sum {ι : Type*} (s : Finset ι) {a : R} {r : ℕ}
    {f g : ι → R[X]} (h : ∀ i ∈ s, Agree a r (f i) (g i)) :
    Agree a r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro j hj
  simp only [map_sum, finsetSum_coeff]
  exact Finset.sum_congr rfl (fun i hi => h i hi j hj)

theorem agree_matrix_mul {ι κ τ : Type*} [Fintype κ] {a : R} {r : ℕ}
    {A A' : Matrix ι κ R[X]} {B B' : Matrix κ τ R[X]}
    (hA : ∀ i k, Agree a r (A i k) (A' i k))
    (hB : ∀ k j, Agree a r (B k j) (B' k j)) (i : ι) (j : τ) :
    Agree a r ((A*B) i j) ((A'*B') i j) := by
  apply agree_sum
  intro k hk
  exact agree_mul (hA i k) (hB k j)

end JonesRec.Ore.DCurv.TaylorJet
#print axioms JonesRec.Ore.DCurv.TaylorJet.linear_pow_dvd_iff
#print axioms JonesRec.Ore.DCurv.TaylorJet.agree_matrix_mul
