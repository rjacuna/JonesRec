import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
import JonesRec.Holonomic.ThirdSourceMoments811
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811

/-! Actual source-family1/column1. Auxiliary coefficients are defined in
factored form; actual source entries and original pole guards remain explicit. -/
namespace JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811
open ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]

def normalizedWeight21 (v N Y Z : K) : K :=
  (v^2*N^2-Y)*(v^2*N^2-Z)/
    (N^2*Z*(v^2*Y-1)*(v^4*N^2*Y-1)*(v^6*N^4-1))

theorem actual_weight21 (v N Y Z : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hS : v^2-1 ≠ 0) (ha : v^2*Y-1 ≠ 0)
    (hb : v^4*N^2*Y-1 ≠ 0) (hc : v^6*N^4-1 ≠ 0) :
    coreWeight 1 v N Y Z 2 1 = normalizedWeight21 v N Y Z := by
  change
    (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
      (-v^3*(v^2*Y-1)/(v^2-1)^2) *
      ((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1))) - 0 = _
  rw [sub_zero]
  unfold normalizedWeight21
  have hd : (v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1)) *
      (v^2-1)^2 * (N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hv | exact hN | exact hY | exact hZ | exact hS | exact ha | exact hb | exact hc
  have hn : N^2*Z*(v^2*Y-1)*(v^4*N^2*Y-1)*(v^6*N^4-1) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hN | exact hZ | exact ha | exact hb | exact hc
  simp only [div_mul_div_comm]
  exact (div_eq_div_iff hd hn).2 (by ring)

def selectedCoefficient6 (v N Z : K) : K :=
  (v^2*N^2-Z)^2/(v^6*N^4*(v^2*Z-1)^2*(N^2-Z)*(v^2*N^2-1))
def selectedCoefficient28 (v N Z : K) : K :=
  -(v^2*N^2-Z)^2*(v^4*N^2-1)/
    (v^4*N^2*(v^2*Z-1)^2*(N^2-Z)*(v^6*N^4-1)*(v^2*N^2-1))
def zeroCoefficient2 (v N Z : K) : K :=
  Z*(v^2*N^2-Z)/((v^2*Z-1)^2*(N^2-Z))

theorem actual_selected6 (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y 6 1 = 1/(Y-1/(v^4*N^2)) := by
  change ThirdSourceMoments811.literalShape v N Y 1 = ThirdSourceMoments811.nestedShape v N Y 1
  exact (ThirdSourceMoments811.nested_fraction_binding v N Y hv hN 1).symm

theorem actual_selected28 (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y 28 1 = 1/(Y-1/v^2) := by
  change ThirdSourceMoments811.literalShape v N Y 2 = ThirdSourceMoments811.nestedShape v N Y 2
  exact (ThirdSourceMoments811.nested_fraction_binding v N Y hv hN 2).symm

theorem actual_coefficient1_1 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hColor1 : v^2*N^2-1 ≠ 0) :
    selectedCoefficient6 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 6 1 +
      selectedCoefficient28 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 28 1 +
      zeroCoefficient2 v N Z * coreWeight 1 v N Y Z 2 1 = 0 := by
  rw [actual_selected6 v N Y hOuter.v_ne hOuter.N_ne,
    actual_selected28 v N Y hOuter.v_ne hOuter.N_ne,
    actual_weight21 v N Y Z hOuter.v_ne hOuter.N_ne hY hOuter.x3_ne
      hOuter.quantum hMoment.self hMoment.mixed hOuter.color3]
  have h1 : Y-1/(v^4*N^2) ≠ 0 := by
    intro he
    apply hMoment.mixed
    rw [sub_eq_zero.mp he]
    field_simp [hOuter.v_ne,hOuter.N_ne] <;> ring
  have h2 : Y-1/v^2 ≠ 0 := by
    intro he
    apply hMoment.self
    rw [sub_eq_zero.mp he]
    simp [pow_ne_zero 2 hOuter.v_ne]
  unfold selectedCoefficient6 selectedCoefficient28 zeroCoefficient2 normalizedWeight21
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.self,hOuter.interior,
    hOuter.color3,hColor1,hMoment.self,hMoment.mixed,h1,h2] <;> ring

theorem actual_weight21_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 2 1 =
      normalizedWeight21 v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have h := ThirdSourceMoments811.regular_at v n k2
  have hc : v^6*(v^n)^4-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using
      QSeries.RacahNewton.power_minus_ne v (6+n*4) (by omega)
  exact actual_weight21 _ _ _ _ h.v_ne h.N_ne
    (pow_ne_zero _ (pow_ne_zero _ h.v_ne))
    (pow_ne_zero _ (pow_ne_zero _ h.v_ne))
    (QSeries.RacahNewton.power_minus_ne v 2 (by omega)) h.self h.mixed hc

theorem actual_coefficient1_1_at (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (hk3 : k3 < n) :
    selectedCoefficient6 v (v^n) ((v^k3)^2) *
        ThirdSourceTensorSelectedBinding811.coreSelected v (v^n) ((v^k2)^2) 6 1 +
      selectedCoefficient28 v (v^n) ((v^k3)^2) *
        ThirdSourceTensorSelectedBinding811.coreSelected v (v^n) ((v^k2)^2) 28 1 +
      zeroCoefficient2 v (v^n) ((v^k3)^2) *
        coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 2 1 = 0 := by
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k3 hk3
  have hc : v^2*(v^n)^2-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using
      QSeries.RacahNewton.power_minus_ne v (2+n*2) (by omega)
  exact actual_coefficient1_1 _ _ _ _ ho (ThirdSourceMoments811.regular_at v n k2)
    (pow_ne_zero _ (pow_ne_zero _ ho.v_ne)) hc

#print axioms actual_weight21_at
#print axioms actual_coefficient1_1_at
#print axioms actual_weight21
#print axioms actual_selected6
#print axioms actual_selected28
#print axioms actual_coefficient1_1
end
end JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811
