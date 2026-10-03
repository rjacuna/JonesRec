import JonesRec.Holonomic.PhysicalSecondLocal00Polynomial811
import JonesRec.Ore.Germ
import Mathlib.Tactic.LinearCombination

namespace JonesRec.Holonomic.PhysicalSecondLocal00Guards811
open PhysicalSecondLocal00Data811 PhysicalSecondLocal00Polynomial811
variable {K : Type*} [Field K]

private theorem positive_pow_plus (v : K) [Ore.QGeneric v] (m : ℕ) (hm : 0 < m) :
    v^m+1 ≠ 0 := by
  intro h
  have he : v^m = -1 := by linear_combination h
  have ht : v^(m*2)=1 := by rw [pow_mul,he]; ring
  exact Ore.QGeneric.pow_ne_one (q:=v) (m*2) (by omega) ht

/-- All original atoms of this literal circuit, including both shape poles.
No final denominator is used to establish an original guard. -/
theorem original_regular_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    OriginalRegular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hn : v^n ≠ 0 := pow_ne_zero _ hv
  have hm : v^2*v^n-1 ≠ 0 := by
    rw [← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (2+n) (by omega))
  have hp : v^2*v^n+1 ≠ 0 := by
    rw [← pow_add]
    exact positive_pow_plus v (2+n) (by omega)
  have hz : v^4*(v^n)^2*(v^k3)^2-1 ≠ 0 := by
    convert sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (4+n*2+k3*2) (by omega)) using 1 <;>
      simp [pow_add,pow_mul,mul_assoc]
  have hy : v^4*(v^n)^2*(v^k2)^2-1 ≠ 0 := by
    convert sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (4+n*2+k2*2) (by omega)) using 1 <;>
      simp [pow_add,pow_mul,mul_assoc]
  have hm' : -1+v^2*v^n ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using hm
  have hp' : 1+v^2*v^n ≠ 0 := by simpa [add_comm] using hp
  have hz' : -1+v^4*(v^n)^2*(v^k3)^2 ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using hz
  have hy' : -1+v^4*(v^n)^2*(v^k2)^2 ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using hy
  constructor
  · rw [factor3]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero (pow_ne_zero _ hv) hm'))
      (mul_ne_zero hp' (mul_ne_zero hz' hy'))
  · rw [factor6]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hv))
      (mul_ne_zero hm' (mul_ne_zero hp' hz'))
  · simp [p1]
  · rw [factor9]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hv))
      (mul_ne_zero hm' (mul_ne_zero hp' hz'))
  · simpa [p12] using hy'

#print axioms original_regular_at
end JonesRec.Holonomic.PhysicalSecondLocal00Guards811
