import JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811

/-! Even-column companion of the actual constant-incident family.
It keeps the original three selected moment shapes and zero-primitive row. -/
namespace JonesRec.Holonomic.ThirdSourceTensorConstantEven811
open ThirdSourceTensorR1C1Actual811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]

def normalizedWeight20 (v N Y Z : K) : K :=
  -v^2*Y*(v^2*Y*Z-1)/(Z*(v^2*Y-1)*(v^4*N^2*Y-1))

theorem actual_weight20 (v N Y Z : K) (hv : v ≠ 0) (hZ : Z ≠ 0)
    (hS : v^2-1 ≠ 0) (ha : v^2*Y-1 ≠ 0) (hb : v^4*N^2*Y-1 ≠ 0) :
    coreWeight 1 v N Y Z 2 0 = normalizedWeight20 v N Y Z := by
  change
    (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
      (-v^3*(v^2*Y-1)/(v^2-1)^2) *
      (-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2)) - 0 = _
  rw [sub_zero]
  unfold normalizedWeight20
  have hd : (v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1)) *
      (v^2-1)^2 * (Z*(v^2-1)^2) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hv | exact hZ | exact hS | exact ha | exact hb
  have hn : Z*(v^2*Y-1)*(v^4*N^2*Y-1) ≠ 0 := by
    repeat' first | apply mul_ne_zero | exact hZ | exact ha | exact hb
  simp only [div_mul_div_comm]
  exact (div_eq_div_iff hd hn).2 (by ring)

def coefficientConstant (v N Z : K) : K := zeroCoefficient2 v N Z/(v^2*N^2)
def coefficientSelf (v N Z : K) : K :=
  (Z-1)*(v^2*N^2-Z)/(v^2*(v^2*Z-1)^2*(N^2-Z)*(v^2*N^2-1))

theorem selected0 (v N Y : K) : ThirdSourceTensorSelectedBinding811.coreSelected v N Y 0 0 = 1 := by
  change (1 : K)/1 = 1
  simp

theorem selected5 (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y 5 0 = 1/(Y-1/(v^4*N^2)) := by
  change ThirdSourceMoments811.literalShape v N Y 1 = ThirdSourceMoments811.nestedShape v N Y 1
  exact (ThirdSourceMoments811.nested_fraction_binding v N Y hv hN 1).symm

theorem selected27 (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y 27 0 = 1/(Y-1/v^2) := by
  change ThirdSourceMoments811.literalShape v N Y 2 = ThirdSourceMoments811.nestedShape v N Y 2
  exact (ThirdSourceMoments811.nested_fraction_binding v N Y hv hN 2).symm

theorem actual_coefficient1_0 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y)
    (hColor1 : v^2*N^2-1 ≠ 0) :
    coefficientConstant v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 0 0 +
      selectedCoefficient6 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 5 0 +
      coefficientSelf v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 27 0 +
      zeroCoefficient2 v N Z * coreWeight 1 v N Y Z 2 0 = 0 := by
  rw [selected0,selected5 v N Y hOuter.v_ne hOuter.N_ne,
    selected27 v N Y hOuter.v_ne hOuter.N_ne,
    actual_weight20 v N Y Z hOuter.v_ne hOuter.x3_ne hOuter.quantum hMoment.self hMoment.mixed]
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
  unfold coefficientConstant coefficientSelf selectedCoefficient6 zeroCoefficient2 normalizedWeight20
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.self,hOuter.interior,
    hColor1,hMoment.self,hMoment.mixed,h1,h2] <;> ring

#print axioms actual_weight20
#print axioms actual_coefficient1_0
end
end JonesRec.Holonomic.ThirdSourceTensorConstantEven811
