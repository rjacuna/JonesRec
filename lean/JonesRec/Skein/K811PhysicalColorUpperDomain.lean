import JonesRec.Skein.K811PhysicalColorUpperSharedFractions
import JonesRec.Skein.K811PhysicalColorLowerDomain
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811
namespace JonesRec.Skein.K811PhysicalColorUpperDomain
open K811PhysicalColorUpperSharedFractions
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem upper_regular_at (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) : UpperRegular v (v^n) (v^(2*k3)) := by
  have hl := K811PhysicalColorLowerDomain.lower_regular_at v hv n k3
  constructor
  · have hh := hl.f0
    convert hh using 1 <;> simp only [factor0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f1
    convert hh using 1 <;> simp only [factor1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f2
    convert hh using 1 <;> simp only [factor2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f3
    convert hh using 1 <;> simp only [factor3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f4
    convert hh using 1 <;> simp only [factor4,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f5
    convert hh using 1 <;> simp only [factor5,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f6
    convert hh using 1 <;> simp only [factor6,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f7
    convert hh using 1 <;> simp only [factor7,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f8
    convert hh using 1 <;> simp only [factor8,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f9
    convert hh using 1 <;> simp only [factor9,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f10
    convert hh using 1 <;> simp only [factor10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f11
    convert hh using 1 <;> simp only [factor11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := hl.f12
    convert hh using 1 <;> simp only [factor12,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := (Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 1 0 0 (by decide) (-1) n (2*k3))
    convert hh using 1 <;> simp only [factor13,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := (Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 1 0 0 (by decide) (1) n (2*k3))
    convert hh using 1 <;> simp only [factor14,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := (Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 2 2 0 (by decide) (1) n (2*k3))
    convert hh using 1 <;> simp only [factor15,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
  · have hh := (Holonomic.RankFourPrimitiveBinding811.lower_pole_ne v n k3 hk)
    convert hh using 1 <;> simp only [factor16,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,← pow_mul,Nat.mul_comm] <;> ring
#print axioms upper_regular_at
end
end JonesRec.Skein.K811PhysicalColorUpperDomain
