import JonesRec.Skein.K811PhysicalOffset1LiteralGuards
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
import JonesRec.Holonomic.PhysicalCoupledRow174811
namespace JonesRec.Skein.K811PhysicalColorLowerSlot2
open K811PhysicalOffset1Literals K811PhysicalOffset1LiteralGuards
open Holonomic.PhysicalSecondPrimitiveData811 Holonomic.PhysicalCoupledRow174811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K

theorem lower_slot2 (v N Z : K) :
    lowerRow32 v N (originalPrimitiveRow v N 1 Z) 2 = -originalPrimitive0 v N 1 Z := by
  norm_num [lowerRow32,Matrix.vecMul,dotProduct,Holonomic.SecondSourceLower811.serializedLowerMatrix,
    Holonomic.SecondSourceLower811.lowerMatrix,Holonomic.SecondSourceLower811.lowerIncidentMatrix,
    originalPrimitiveRow,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat]

theorem original_primitive0_literal (v N Z : K) (h : OriginalRegular v N Z) :
    -originalPrimitive0 v N 1 Z = Recon.RationalCircuit.eval ![v,N,Z] fraction21 := by
  have hd1 : coefficientDenominator1 v N 1 Z ≠ 0 := by
    convert denominator_nonzero_21 v N Z h using 1 <;>
      simp [coefficientDenominator1,denominator21,Recon.RationalCircuit.eval,
        Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd0 : coefficientDenominator0 v N 1 Z ≠ 0 := by
    have hx := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 8 (by simpa using h.f1))
      (pow_ne_zero 6 (by simpa using h.f0))) (mul_ne_zero h.f2 h.f3)) h.f4
    convert hx using 1 <;> simp [coefficientDenominator0] <;> ring
  have hd21 := denominator_nonzero_21 v N Z h
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,
    originalCoefficient0,originalCoefficient1,originalCoefficient2,
    coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  simp only [fraction21,Recon.RationalCircuit.eval]
  simp only [numerator21,denominator21,Recon.RationalCircuit.eval,
    Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hd21 ⊢
  simp only [coefficientNumerator0,coefficientNumerator1,coefficientDenominator0,coefficientDenominator1] at hd0 hd1 ⊢
  field_simp [hd0,hd1,hd21]
  ring

theorem actual_lower_slot2_literal (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    lowerRow32 v (v^n) (originalPrimitiveRow v (v^n) 1 (v^(2*k3))) 2 =
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k3)] (originalInput 132) := by
  rw [lower_slot2,original_primitive0_literal _ _ _ (original_regular_at v hv n k3)]
  rfl
#print axioms lower_slot2
#print axioms actual_lower_slot2_literal
end
end JonesRec.Skein.K811PhysicalColorLowerSlot2
