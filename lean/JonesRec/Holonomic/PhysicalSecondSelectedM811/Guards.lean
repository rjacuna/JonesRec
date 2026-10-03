import JonesRec.Holonomic.PhysicalSecondSelectedM811.Polynomial

namespace JonesRec.Holonomic.PhysicalSecondSelectedM811.Guards
open JonesRec.Holonomic.PhysicalSecondSelectedM811.Data JonesRec.Holonomic.PhysicalSecondSelectedM811.Polynomial
variable {K : Type*} [Field K]

theorem regular (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y) (hZ : Z ≠ 0) :
    Regular v N Y Z := by
  have hc := FirstK2RemainingRows811.split_color3 v N Y h
  have hs0 : atom0 v N Y Z ≠ 0 := h.v_ne
  have hs1 : atom1 v N Y Z ≠ 0 := h.N_ne
  have hs2 : atom2 v N Y Z ≠ 0 := h.x3_ne
  have hs3 : atom3 v N Y Z ≠ 0 := hZ
  have hs4 : atom4 v N Y Z ≠ 0 := h.quantum
  have hs5 : atom5 v N Y Z ≠ 0 := hc.1
  have hs6 : atom6 v N Y Z ≠ 0 := hc.2
  have hs7 : atom7 v N Y Z ≠ 0 := h.self
  have hs8 : atom8 v N Y Z ≠ 0 := h.mixed
  have hs9 : atom9 v N Y Z ≠ 0 := h.interior
  constructor
  · rw [factor0]
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 hs1)) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9)))
  · rw [factor1]
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 hs0)) (mul_ne_zero (pow_ne_zero 4 hs1) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor2]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 1 hs5)) (mul_ne_zero (pow_ne_zero 1 hs6) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor3]
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 1 hs5))) (mul_ne_zero (pow_ne_zero 1 hs6) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor4]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs5) (pow_ne_zero 1 hs6)) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9)))
  · rw [factor5]
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 2 hs5))) (mul_ne_zero (pow_ne_zero 2 hs6) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor6]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hs0) (pow_ne_zero 4 hs1)) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9)))
  · rw [factor7]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs5) (pow_ne_zero 2 hs6)) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9)))
  · rw [factor8]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 hs0)) (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 1 hs2))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs4) (pow_ne_zero 1 hs7)) (mul_ne_zero (pow_ne_zero 1 hs8) (pow_ne_zero 1 hs9))))
  · rw [factor9]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs0) (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 1 hs2))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs4) (pow_ne_zero 1 hs7)) (mul_ne_zero (pow_ne_zero 1 hs8) (pow_ne_zero 1 hs9))))
  · rw [factor10]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs0) (pow_ne_zero 2 hs1)) (mul_ne_zero (pow_ne_zero 1 hs2) (pow_ne_zero 2 hs4))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs5) (pow_ne_zero 1 hs6)) (mul_ne_zero (pow_ne_zero 2 hs7) (mul_ne_zero (pow_ne_zero 1 hs8) (pow_ne_zero 1 hs9)))))
  · rw [factor11]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs0) (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 1 hs2))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs4) (pow_ne_zero 2 hs7)) (mul_ne_zero (pow_ne_zero 1 hs8) (pow_ne_zero 1 hs9))))
  · rw [factor12]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs0) (pow_ne_zero 1 hs3)) (mul_ne_zero (pow_ne_zero 2 hs4) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor13]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs0) (pow_ne_zero 2 hs1)) (mul_ne_zero (pow_ne_zero 1 hs2) (pow_ne_zero 1 hs3))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs4) (pow_ne_zero 1 hs5)) (mul_ne_zero (pow_ne_zero 1 hs6) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9)))))
  · rw [factor14]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs0) (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 1 hs2))) (mul_ne_zero (pow_ne_zero 2 hs4) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor15]
    exact (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9)))
  · rw [factor16]
    exact (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))
  · rw [factor17]
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 hs5)) (mul_ne_zero (pow_ne_zero 1 hs6) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor18]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs5) (pow_ne_zero 1 hs6)) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9)))
  · rw [factor19]
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 hs5)) (mul_ne_zero (pow_ne_zero 1 hs6) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor20]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs0) (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 1 hs2))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs4) (pow_ne_zero 1 hs7)) (mul_ne_zero (pow_ne_zero 1 hs8) (pow_ne_zero 1 hs9))))
  · rw [factor21]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs0) (pow_ne_zero 2 hs1)) (mul_ne_zero (pow_ne_zero 1 hs2) (pow_ne_zero 2 hs4))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs5) (pow_ne_zero 1 hs6)) (mul_ne_zero (pow_ne_zero 2 hs7) (mul_ne_zero (pow_ne_zero 1 hs8) (pow_ne_zero 1 hs9)))))
  · rw [factor22]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 hs0) (pow_ne_zero 1 hs3)) (mul_ne_zero (pow_ne_zero 2 hs4) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))
  · rw [factor23]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs0) (pow_ne_zero 2 hs1)) (mul_ne_zero (pow_ne_zero 1 hs2) (pow_ne_zero 1 hs3))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs4) (pow_ne_zero 1 hs5)) (mul_ne_zero (pow_ne_zero 1 hs6) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9)))))
  · rw [factor24]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs0) (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 1 hs2))) (mul_ne_zero (pow_ne_zero 2 hs4) (mul_ne_zero (pow_ne_zero 2 hs7) (pow_ne_zero 1 hs9))))

theorem regular_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2<n) :
    Regular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  exact regular _ _ _ _ (by simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 hk)
    (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero))

#print axioms regular
#print axioms regular_at
end JonesRec.Holonomic.PhysicalSecondSelectedM811.Guards
