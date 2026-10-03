import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
import JonesRec.Holonomic.ThirdSourceMoments811
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
import JonesRec.Holonomic.ThirdSourceTensorNodeAffine811

/-! Concrete canceled primitive entry used by source-family20, column11.
No interior guard excludes k2=n: this is an actual canonical coefficient,
not substitution into the uncanceled original second-axis connection. -/
namespace JonesRec.Holonomic.ThirdSourceTensorWeightPilot811
open ThirdSourceTensorCanonicalBinding811 SecondSourceTwoPrimitive811
open SecondSourceTwoPrimitiveCanceled811 SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]

theorem actual_selected_other_column (v N Y : K) (r : Fin 65) (c : Fin 22)
    (h : c ≠ (ThirdSourceTensorSelectedBinding811.coreCoordinates r).2) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y r c = 0 := by
  simp [ThirdSourceTensorSelectedBinding811.coreSelected,h]

def normalizedB0 (v N Z : K) : K :=
  (v^2*N^2-Z)^2/(v^2*N^2*(v^2*Z-1)^2*(N^2-Z)*(v^6*N^4-1))

def portableB0 (v N Z : K) : K :=
  (v^4*N^4-2*v^2*N^2*Z+Z^2)/
    (v^12*N^8*Z^2-v^12*N^6*Z^3-2*v^10*N^8*Z+2*v^10*N^6*Z^2+
      v^8*N^8-v^8*N^6*Z-v^6*N^4*Z^2+v^6*N^2*Z^3+
      2*v^4*N^4*Z-2*v^4*N^2*Z^2-v^2*N^4+v^2*N^2*Z)

theorem portable_b0_binding (v N Z : K) : portableB0 v N Z = normalizedB0 v N Z := by
  unfold portableB0 normalizedB0
  congr 1 <;> ring

theorem actual_b0_binding (v N Z : K) (h : ThirdSourceIndex811.Regular v N 1 Z) :
    ThirdSourceTensorNodeAffine811.b0 v N Z = portableB0 v N Z := by
  rw [portable_b0_binding]
  change
    (-N^2*Z^2*(v^2-1)^4/((v^2*Z-1)^2*(N^2-Z)*(v^4*N^2*Z-1))) *
      ((v^2*N^2-Z)*(v^4*N^2*Z-1)/(N^2*Z*v*(v^2-1)^2)) *
      (-(v^2*N^2-Z)/(N^2*Z*v*(v^2-1)^2*(v^6*N^4-1))) = normalizedB0 v N Z
  unfold normalizedB0
  simp only [div_mul_div_comm]
  have hd : (((v^2*Z-1)^2*(N^2-Z)*(v^4*N^2*Z-1)) *
      (N^2*Z*v*(v^2-1)^2)) *
      (N^2*Z*v*(v^2-1)^2*(v^6*N^4-1)) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.v_ne |
      exact h.N_ne | exact h.x3_ne | exact h.quantum | exact h.color3 |
      exact h.self | exact h.mixed | exact h.interior
  have hn : v^2*N^2*(v^2*Z-1)^2*(N^2-Z)*(v^6*N^4-1) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.v_ne |
      exact h.N_ne | exact h.self | exact h.interior | exact h.color3
  exact (div_eq_div_iff hd hn).2 (by ring)

theorem actual_selected36 (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y 36 11 = 1/(Y-1/v^2) := by
  change ThirdSourceMoments811.literalShape v N Y 2 =
    ThirdSourceMoments811.nestedShape v N Y 2
  exact (ThirdSourceMoments811.nested_fraction_binding v N Y hv hN 2).symm

def normalizedWeight11 (v N Y : K) : K :=
  (v^4*N^2-1)*(Y-v^2*N^2)/(v^4*N^4*(v^2*Y-1))

/-- Literal nested numerator/denominator in the retained family20/column11
zero-primitive recipe; the scalar units and inverse nodes are explicit. -/
def portableWeight11 (v N Y : K) : K :=
  ((1-v^4*N^2)/(v^4*N^2)+(v^4*N^2-1)/(v^6*N^4)*Y) / (Y-1/v^2)

theorem portable_weight11_binding (v N Y : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hself : v^2*Y-1 ≠ 0) :
    portableWeight11 v N Y = normalizedWeight11 v N Y := by
  have hy : Y-1/v^2 ≠ 0 := by
    intro he
    apply hself
    rw [sub_eq_zero.mp he]
    simp [pow_ne_zero 2 hv]
  unfold portableWeight11 normalizedWeight11
  field_simp [hv,hN,hself,hy] <;> ring

theorem actual_weight11 (v N Y Z : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0)
    (hS : v^2-1 ≠ 0) (hself : v^2*Y-1 ≠ 0)
    (hmixed : v^4*N^2*Y-1 ≠ 0) :
    coreWeight 1 v N Y Z 11 11 = normalizedWeight11 v N Y := by
  change
    (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
      (-v*(v^2*Y-1)*(v^2*Y-v^4*N^2)/(Y*(v^2-1)^2*(v^4*N^2))) *
      ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) -
      (1/Y-1/(v^2*N^2)) = normalizedWeight11 v N Y
  have hd : ((v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1)) *
      (Y*(v^2-1)^2*(v^4*N^2))) *
      (N^2*Y*v*(v^2-1)^2) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hv | exact hN | exact hY | exact hS | exact hself | exact hmixed
  have hn : v^4*N^4*Y*(v^2*Y-1) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hv | exact hN | exact hY | exact hself
  have hp :
      (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))) *
        (-v*(v^2*Y-1)*(v^2*Y-v^4*N^2)/(Y*(v^2-1)^2*(v^4*N^2))) *
        ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) =
          -(Y-v^2*N^2)^2/(v^4*N^4*Y*(v^2*Y-1)) := by
    simp only [div_mul_div_comm]
    exact (div_eq_div_iff hd hn).2 (by ring)
  rw [hp]
  unfold normalizedWeight11
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  have he : Y*(v^2*N^2) ≠ 0 := mul_ne_zero hY hc
  rw [div_sub_div 1 1 hY hc,div_sub_div _ _ hn he]
  have hr : v^4*N^4*(v^2*Y-1) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hv | exact hN | exact hself
  exact (div_eq_div_iff (mul_ne_zero hn he) hr).2 (by ring)

#print axioms actual_weight11
#print axioms portable_b0_binding
#print axioms actual_b0_binding
#print axioms actual_selected36
#print axioms actual_selected_other_column

theorem actual_portable_weight11 (v N Y Z : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0)
    (hS : v^2-1 ≠ 0) (hself : v^2*Y-1 ≠ 0)
    (hmixed : v^4*N^2*Y-1 ≠ 0) :
    coreWeight 1 v N Y Z 11 11 = portableWeight11 v N Y := by
  rw [portable_weight11_binding v N Y hv hN hself]
  exact actual_weight11 _ _ _ _ hv hN hY hS hself hmixed

/-- Factored auxiliary certificate coefficients, used directly by the
consumer rather than assuming equality to a legacy scalar alias. -/
def selectedCoefficient20_11 (v N Z : K) : K :=
  normalizedB0 v N Z*(v^4*N^2-1)/v^2
def zeroCoefficient20_11 (v N Z : K) : K :=
  normalizedB0 v N Z*(v^6*N^4)/(v^4*N^2-1)

/-- One concrete actual coefficient of the missing-unit5 source family.
The target and both source matrices are the actual formalized definitions.
Only explicit source-domain guards are premises; no source-zero or Ann premise.
-/
theorem actual_coefficient20_11 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hColor2 : v^4*N^2-1 ≠ 0) :
    selectedCoefficient20_11 v N Z *
        ThirdSourceTensorSelectedBinding811.coreSelected v N Y 36 11 +
      zeroCoefficient20_11 v N Z * coreWeight 1 v N Y Z 11 11 =
        ThirdSourceTensorNodeAffine811.b0 v N Z := by
  rw [actual_selected36 v N Y hOuter.v_ne hOuter.N_ne,
    actual_weight11 v N Y Z hOuter.v_ne hOuter.N_ne hY hOuter.quantum
      hMoment.self hMoment.mixed,
    actual_b0_binding v N Z hOuter,portable_b0_binding]
  have hy : Y-1/v^2 ≠ 0 := by
    intro he
    apply hMoment.self
    rw [sub_eq_zero.mp he]
    simp [pow_ne_zero 2 hOuter.v_ne]
  unfold selectedCoefficient20_11 zeroCoefficient20_11 normalizedB0 normalizedWeight11
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.self,hOuter.interior,hOuter.color3,
    hMoment.self,hColor2,hy] <;> ring

#print axioms actual_coefficient20_11

#print axioms portable_weight11_binding
#print axioms actual_portable_weight11

/-- In particular the original closed upper face k2=n is covered. -/
theorem actual_weight11_at (v : K) [Ore.QGeneric v] (n k2 : ℕ) (Z : K) :
    coreWeight 1 v (v^n) ((v^k2)^2) Z 11 11 =
      normalizedWeight11 v (v^n) ((v^k2)^2) := by
  have h := ThirdSourceMoments811.regular_at v n k2
  exact actual_weight11 _ _ _ _ h.v_ne h.N_ne
    (pow_ne_zero _ (pow_ne_zero _ h.v_ne))
    (QSeries.RacahNewton.power_minus_ne v 2 (by omega)) h.self h.mixed

theorem actual_coefficient20_11_at (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (hk3 : k3 < n) :
    selectedCoefficient20_11 v (v^n) ((v^k3)^2) *
        ThirdSourceTensorSelectedBinding811.coreSelected v (v^n) ((v^k2)^2) 36 11 +
      zeroCoefficient20_11 v (v^n) ((v^k3)^2) *
        coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 11 11 =
        ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) := by
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k3 hk3
  have hc : v^4*(v^n)^2-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using
      QSeries.RacahNewton.power_minus_ne v (4+n*2) (by omega)
  exact actual_coefficient20_11 _ _ _ _ ho (ThirdSourceMoments811.regular_at v n k2)
    (pow_ne_zero _ (pow_ne_zero _ ho.v_ne)) hc

#print axioms actual_weight11_at
#print axioms actual_coefficient20_11_at
end
end JonesRec.Holonomic.ThirdSourceTensorWeightPilot811
