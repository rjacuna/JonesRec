import JonesRec.Holonomic.PhysicalReductionOffset1Coordinate2
import JonesRec.Holonomic.PhysicalFirstLiteral811
import JonesRec.Holonomic.ThirdSourceGuard811

/-! Literal certificate witnesses for original saved offset1 coordinate2.
The witness coefficients are supplied data. The exact reduction is kernel
checked; identifying the input with the actual color matrix is separate. -/
namespace JonesRec.Holonomic.PhysicalReductionOffset1Coordinate2Witness811
open PhysicalReductionOffset1Coordinate2
noncomputable section
variable {K : Type*} [Field K]

def xs (v N Z : K) : Fin 3 → K := ![v,N,Z]
def outputCoefficient2 (v N Z : K) : K := Recon.RationalCircuit.eval (xs v N Z) node10
def outputCoefficient176 (v N Z : K) : K := Recon.RationalCircuit.eval (xs v N Z) node13
def originalInput2 (v N Z : K) : K := Recon.RationalCircuit.eval (xs v N Z) node22

/-- The supplied input is exactly the already defined original first-color
linear numerator coefficient, retaining its original denominator. -/
theorem original_input_binding (v N Z : K) :
    originalInput2 v N Z = PhysicalFirstLiteral811.numerator1_1 v N Z /
      PhysicalFirstLiteral811.denominator1_1 v N Z := by
  unfold originalInput2 node22 xs PhysicalFirstLiteral811.numerator1_1 PhysicalFirstLiteral811.denominator1_1
  simp [Recon.RationalCircuit.eval,xs,div_eq_mul_inv]
  congr 1 <;> ring

theorem original_expression_regular (v N Z : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hColor2 : v^4*N^2-1 ≠ 0)
    (hMixed : v^4*N^2*Z-1 ≠ 0) :
    Recon.RationalCircuit.Regular (xs v N Z) output := by
  have hd10 : v^22*N^14-v^18*N^12 ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (pow_ne_zero 18 hv) (pow_ne_zero 12 hN)) hColor2 using 1 <;> ring
  have hd13 : v^26*N^16-v^22*N^14 ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (pow_ne_zero 22 hv) (pow_ne_zero 14 hN)) hColor2 using 1 <;> ring
  have hd22 : v^22*N^14*Z-v^18*N^12*Z-v^18*N^12+v^14*N^10 ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 14 hv) (pow_ne_zero 10 hN)) hColor2) hMixed using 1 <;> ring
  simpa [output,node26,node25,node24,node23,node22,node15,node14,node13,node12,node11,node10,
    Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,xs,sub_eq_add_neg] using
    And.intro hd22 (And.intro hd10 (And.intro hd13 hMixed))

theorem moment1_binding (v N Z : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    Recon.RationalCircuit.eval (xs v N Z) node14 = 1/(Z-1/(v^4*N^2)) := by
  have hunit : v^4*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hv) (pow_ne_zero 2 hN)
  have he : Z-(v^4*N^2)⁻¹=(v^4*N^2*Z-1)/(v^4*N^2) := by
    field_simp <;> ring
  have hc : (v^4*N^2)*(v^4*N^2*Z-1)⁻¹=(Z-(v^4*N^2)⁻¹)⁻¹ := by
    rw [he]
    simp [div_eq_mul_inv,mul_comm]
  simpa [node14,Recon.RationalCircuit.eval,xs,sub_eq_add_neg,div_eq_mul_inv] using hc

theorem literal_reduction (v N Z : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hColor2 : v^4*N^2-1 ≠ 0)
    (hMixed : v^4*N^2*Z-1 ≠ 0) :
    originalInput2 v N Z = outputCoefficient2 v N Z +
      outputCoefficient176 v N Z * (1/(Z-1/(v^4*N^2))) := by
  have h := rational_output_zero (xs v N Z) (original_expression_regular v N Z hv hN hColor2 hMixed)
  change Recon.RationalCircuit.eval (xs v N Z) node22 +
    Recon.RationalCircuit.eval (xs v N Z) node23 *
      (Recon.RationalCircuit.eval (xs v N Z) node10 * Recon.RationalCircuit.eval (xs v N Z) node11 +
      Recon.RationalCircuit.eval (xs v N Z) node13 * Recon.RationalCircuit.eval (xs v N Z) node14)=0 at h
  have hneg : Recon.RationalCircuit.eval (xs v N Z) node23 = -1 := by simp [node23,Recon.RationalCircuit.eval]
  have hone : Recon.RationalCircuit.eval (xs v N Z) node11 = 1 := by simp [node11,Recon.RationalCircuit.eval]
  rw [hneg,hone,moment1_binding v N Z hv hN] at h
  change originalInput2 v N Z + (-1)*(outputCoefficient2 v N Z * 1 +
    outputCoefficient176 v N Z * (1/(Z-1/(v^4*N^2))))=0 at h
  linear_combination h

/-- Concrete original first-color coefficient, with no producer or zero-source premise. -/
theorem actual_original_coefficient_reduction (v N Z : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hColor2 : v^4*N^2-1 ≠ 0)
    (hMixed : v^4*N^2*Z-1 ≠ 0) :
    PhysicalFirstLiteral811.numerator1_1 v N Z / PhysicalFirstLiteral811.denominator1_1 v N Z =
      outputCoefficient2 v N Z + outputCoefficient176 v N Z * (1/(Z-1/(v^4*N^2))) := by
  rw [← original_input_binding]
  exact literal_reduction v N Z hv hN hColor2 hMixed

/-- This particular scalar identity has no endpoint pole; all natural indices
are allowed. Other source coordinates retain their own original pole guards. -/
theorem actual_original_coefficient_reduction_at [Algebra ℚ K]
    (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    PhysicalFirstLiteral811.numerator1_1 v (v^n) (v^(2*k)) /
      PhysicalFirstLiteral811.denominator1_1 v (v^n) (v^(2*k)) =
      outputCoefficient2 v (v^n) (v^(2*k)) + outputCoefficient176 v (v^n) (v^(2*k)) *
        (1/(v^(2*k)-1/(v^4*(v^n)^2))) := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have hc : v^4*(v^n)^2-1 ≠ 0 := by
    convert mul_ne_zero hp.color2Minus hp.color2Plus using 1 <;> ring
  have hm : v^4*(v^n)^2*v^(2*k)-1 ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg] using
      ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  exact actual_original_coefficient_reduction v (v^n) (v^(2*k)) hp.v_ne hp.N_ne hc hm

#print axioms actual_original_coefficient_reduction
#print axioms actual_original_coefficient_reduction_at

#print axioms original_input_binding
#print axioms original_expression_regular
#print axioms moment1_binding
#print axioms literal_reduction
end
end JonesRec.Holonomic.PhysicalReductionOffset1Coordinate2Witness811
