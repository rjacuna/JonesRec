import JonesRec.Skein.K811PhysicalOffset1Literals
import JonesRec.Holonomic.ThirdSourceGuard811
namespace JonesRec.Skein.K811PhysicalOffset1LiteralGuards
open K811PhysicalOffset1Literals
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
structure OriginalRegular (v N Z : K) : Prop where
  f0 : (((1 : K)*N^1)) ≠ 0
  f1 : (((1 : K)*v^1)) ≠ 0
  f2 : ((-1 : K) + (((1 : K)*v^2)*N^1)) ≠ 0
  f3 : ((1 : K) + (((1 : K)*v^2)*N^1)) ≠ 0
  f4 : ((-1 : K) + ((((1 : K)*v^4)*N^2)*Z^1)) ≠ 0
  f5 : ((-1 : K) + ((2 : K)*Z^1)) ≠ 0
  f6 : ((-1 : K) + (((1 : K)*v^3)*N^2)) ≠ 0
  f7 : ((1 : K) + (((1 : K)*v^3)*N^2)) ≠ 0
  f8 : ((1 : K) + ((-1 : K)*v^2) + (((1 : K)*v^4)*N^2)) ≠ 0
  f9 : ((1 : K) + ((-1 : K)*N^2) + (((-1 : K)*v^2)*N^2) + (((1 : K)*v^4)*N^4)) ≠ 0
  f10 : ((-2 : K) + (((1 : K)*v^4)*N^2)) ≠ 0
theorem original_regular_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) : OriginalRegular v (v^n) (v^(2*k)) := by
  have hp := Holonomic.ThirdSourceGuard811.projection_regular_at v hv n k
  have h_f0 : (((1 : K)*(v^n)^1)) ≠ 0 := by
    simpa using hp.N_ne
  have h_f1 : (((1 : K)*v^1)) ≠ 0 := by
    simpa using hp.v_ne
  have h_f2 : ((-1 : K) + (((1 : K)*v^2)*(v^n)^1)) ≠ 0 := by
    simpa [mul_comm,add_comm] using Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (-1) n k
  have h_f3 : ((1 : K) + (((1 : K)*v^2)*(v^n)^1)) ≠ 0 := by
    simpa [mul_comm,add_comm] using Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (1) n k
  have h_f4 : ((-1 : K) + ((((1 : K)*v^4)*(v^n)^2)*(v^(2*k))^1)) ≠ 0 := by
    simpa [mul_comm,add_comm,pow_mul,Nat.mul_comm] using Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  have h_f5 : ((-1 : K) + ((2 : K)*(v^(2*k))^1)) ≠ 0 := by
    simpa [mul_comm,sub_eq_add_neg,add_comm] using hp.frame
  have h_f6 : ((-1 : K) + (((1 : K)*v^3)*(v^n)^2)) ≠ 0 := by
    simpa [mul_comm,add_comm] using Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (-1) n k
  have h_f7 : ((1 : K) + (((1 : K)*v^3)*(v^n)^2)) ≠ 0 := by
    simpa [mul_comm,add_comm] using Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (1) n k
  have h_f8 : ((1 : K) + ((-1 : K)*v^2) + (((1 : K)*v^4)*(v^n)^2)) ≠ 0 := by
    have h := Holonomic.DominantExponentCone.value_ne_zero v hv (((4,2),0),1) [(((0,0),0),1), (((2,0),0),-1)] (by decide) n k
    convert h using 1 <;> simp [Holonomic.DominantExponentCone.value] <;> ring
  have h_f9 : ((1 : K) + ((-1 : K)*(v^n)^2) + (((-1 : K)*v^2)*(v^n)^2) + (((1 : K)*v^4)*(v^n)^4)) ≠ 0 := by
    have h := Holonomic.DominantExponentCone.value_ne_zero v hv (((4,4),0),1) [(((0,0),0),1), (((0,2),0),-1), (((2,2),0),-1)] (by decide) n k
    convert h using 1 <;> simp [Holonomic.DominantExponentCone.value] <;> ring
  have h_f10 : ((-2 : K) + (((1 : K)*v^4)*(v^n)^2)) ≠ 0 := by
    simpa [mul_comm,add_comm] using Holonomic.ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) (-2) n k
  exact ⟨h_f0,h_f1,h_f2,h_f3,h_f4,h_f5,h_f6,h_f7,h_f8,h_f9,h_f10⟩
theorem denominator_nonzero_0 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator0 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator0,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_0 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction0 := by
  simpa [fraction0,numerator0,denominator0,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_0 v N Z h
theorem denominator_nonzero_1 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator1 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator1,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_1 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction1 := by
  simpa [fraction1,numerator1,denominator1,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_1 v N Z h
theorem denominator_nonzero_2 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator2 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator2,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_2 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction2 := by
  simpa [fraction2,numerator2,denominator2,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_2 v N Z h
theorem denominator_nonzero_3 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator3 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 9 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator3,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_3 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction3 := by
  simpa [fraction3,numerator3,denominator3,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_3 v N Z h
theorem denominator_nonzero_4 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator4 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator4,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_4 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction4 := by
  simpa [fraction4,numerator4,denominator4,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_4 v N Z h
theorem denominator_nonzero_5 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator5 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 20 h.f1)) (pow_ne_zero 1 h.f4))
  simp only [denominator5,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_5 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction5 := by
  simpa [fraction5,numerator5,denominator5,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_5 v N Z h
theorem denominator_nonzero_6 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator6 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 8 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator6,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_6 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction6 := by
  simpa [fraction6,numerator6,denominator6,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_6 v N Z h
theorem denominator_nonzero_7 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator7 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator7,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_7 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction7 := by
  simpa [fraction7,numerator7,denominator7,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_7 v N Z h
theorem denominator_nonzero_8 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator8 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator8,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_8 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction8 := by
  simpa [fraction8,numerator8,denominator8,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_8 v N Z h
theorem denominator_nonzero_9 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator9 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) / (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator9,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_9 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction9 := by
  simpa [fraction9,numerator9,denominator9,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_9 v N Z h
theorem denominator_nonzero_10 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator10 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 4 h.f0)) (pow_ne_zero 7 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator10,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_10 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction10 := by
  simpa [fraction10,numerator10,denominator10,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_10 v N Z h
theorem denominator_nonzero_11 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator11 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4))
  simp only [denominator11,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_11 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction11 := by
  simpa [fraction11,numerator11,denominator11,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_11 v N Z h
theorem denominator_nonzero_12 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator12 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 22 h.f1)) (pow_ne_zero 1 h.f4))
  simp only [denominator12,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_12 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction12 := by
  simpa [fraction12,numerator12,denominator12,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_12 v N Z h
theorem denominator_nonzero_13 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator13 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 8 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4))
  simp only [denominator13,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_13 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction13 := by
  simpa [fraction13,numerator13,denominator13,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_13 v N Z h
theorem denominator_nonzero_14 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator14 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4))
  simp only [denominator14,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_14 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction14 := by
  simpa [fraction14,numerator14,denominator14,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_14 v N Z h
theorem denominator_nonzero_15 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator15 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4))
  simp only [denominator15,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_15 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction15 := by
  simpa [fraction15,numerator15,denominator15,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_15 v N Z h
theorem denominator_nonzero_16 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator16 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4))
  simp only [denominator16,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_16 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction16 := by
  simpa [fraction16,numerator16,denominator16,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_16 v N Z h
theorem denominator_nonzero_17 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator17 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator17,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_17 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction17 := by
  simpa [fraction17,numerator17,denominator17,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_17 v N Z h
theorem denominator_nonzero_18 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator18 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator18,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_18 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction18 := by
  simpa [fraction18,numerator18,denominator18,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_18 v N Z h
theorem denominator_nonzero_19 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator19 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 4 h.f0)) (pow_ne_zero 9 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator19,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_19 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction19 := by
  simpa [fraction19,numerator19,denominator19,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_19 v N Z h
theorem denominator_nonzero_20 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator20 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 9 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator20,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_20 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction20 := by
  simpa [fraction20,numerator20,denominator20,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_20 v N Z h
theorem denominator_nonzero_21 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator21 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator21,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_21 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction21 := by
  simpa [fraction21,numerator21,denominator21,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_21 v N Z h
theorem denominator_nonzero_22 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator22 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 10 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator22,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_22 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction22 := by
  simpa [fraction22,numerator22,denominator22,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_22 v N Z h
theorem denominator_nonzero_23 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator23 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
  simp only [denominator23,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_23 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction23 := by
  simpa [fraction23,numerator23,denominator23,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_23 v N Z h
theorem denominator_nonzero_24 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator24 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator24,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_24 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction24 := by
  simpa [fraction24,numerator24,denominator24,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_24 v N Z h
theorem denominator_nonzero_25 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator25 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) / (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator25,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_25 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction25 := by
  simpa [fraction25,numerator25,denominator25,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_25 v N Z h
theorem denominator_nonzero_26 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator26 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 3 h.f1)) (pow_ne_zero 4 h.f0)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator26,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_26 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction26 := by
  simpa [fraction26,numerator26,denominator26,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_26 v N Z h
theorem denominator_nonzero_27 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator27 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f5)) (pow_ne_zero 3 h.f1)) (pow_ne_zero 4 h.f0)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 2 h.f6)) (pow_ne_zero 2 h.f7)) (pow_ne_zero 1 h.f4))
  simp only [denominator27,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_27 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction27 := by
  simpa [fraction27,numerator27,denominator27,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_27 v N Z h
theorem denominator_nonzero_28 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator28 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f4))
  simp only [denominator28,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_28 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction28 := by
  simpa [fraction28,numerator28,denominator28,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_28 v N Z h
theorem denominator_nonzero_29 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator29 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 2 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9))
  simp only [denominator29,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_29 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction29 := by
  simpa [fraction29,numerator29,denominator29,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_29 v N Z h
theorem denominator_nonzero_30 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator30 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 1 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9))
  simp only [denominator30,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_30 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction30 := by
  simpa [fraction30,numerator30,denominator30,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_30 v N Z h
theorem denominator_nonzero_31 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator31 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator31,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_31 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction31 := by
  simpa [fraction31,numerator31,denominator31,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_31 v N Z h
theorem denominator_nonzero_32 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator32 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator32,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_32 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction32 := by
  simpa [fraction32,numerator32,denominator32,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_32 v N Z h
theorem denominator_nonzero_33 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator33 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 22 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator33,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_33 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction33 := by
  simpa [fraction33,numerator33,denominator33,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_33 v N Z h
theorem denominator_nonzero_34 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator34 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 13 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator34,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_34 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction34 := by
  simpa [fraction34,numerator34,denominator34,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_34 v N Z h
theorem denominator_nonzero_35 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator35 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 20 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator35,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_35 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction35 := by
  simpa [fraction35,numerator35,denominator35,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_35 v N Z h
theorem denominator_nonzero_36 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator36 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 24 h.f1))
  simp only [denominator36,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_36 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction36 := by
  simpa [fraction36,numerator36,denominator36,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_36 v N Z h
theorem denominator_nonzero_37 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator37 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator37,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_37 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction37 := by
  simpa [fraction37,numerator37,denominator37,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_37 v N Z h
theorem denominator_nonzero_38 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator38 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 20 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator38,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_38 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction38 := by
  simpa [fraction38,numerator38,denominator38,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_38 v N Z h
theorem denominator_nonzero_39 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator39 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 20 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator39,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_39 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction39 := by
  simpa [fraction39,numerator39,denominator39,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_39 v N Z h
theorem denominator_nonzero_40 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator40 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator40,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_40 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction40 := by
  simpa [fraction40,numerator40,denominator40,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_40 v N Z h
theorem denominator_nonzero_41 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator41 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 11 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator41,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_41 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction41 := by
  simpa [fraction41,numerator41,denominator41,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_41 v N Z h
theorem denominator_nonzero_42 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator42 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 22 h.f1))
  simp only [denominator42,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_42 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction42 := by
  simpa [fraction42,numerator42,denominator42,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_42 v N Z h
theorem denominator_nonzero_43 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator43 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 26 h.f1))
  simp only [denominator43,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_43 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction43 := by
  simpa [fraction43,numerator43,denominator43,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_43 v N Z h
theorem denominator_nonzero_44 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator44 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1))
  simp only [denominator44,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_44 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction44 := by
  simpa [fraction44,numerator44,denominator44,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_44 v N Z h
theorem denominator_nonzero_45 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator45 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1))
  simp only [denominator45,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_45 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction45 := by
  simpa [fraction45,numerator45,denominator45,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_45 v N Z h
theorem denominator_nonzero_46 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator46 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 22 h.f1))
  simp only [denominator46,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_46 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction46 := by
  simpa [fraction46,numerator46,denominator46,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_46 v N Z h
theorem denominator_nonzero_47 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator47 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 22 h.f1))
  simp only [denominator47,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_47 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction47 := by
  simpa [fraction47,numerator47,denominator47,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_47 v N Z h
theorem denominator_nonzero_48 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator48 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 22 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator48,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_48 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction48 := by
  simpa [fraction48,numerator48,denominator48,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_48 v N Z h
theorem denominator_nonzero_49 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator49 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator49,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_49 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction49 := by
  simpa [fraction49,numerator49,denominator49,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_49 v N Z h
theorem denominator_nonzero_50 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator50 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 13 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator50,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_50 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction50 := by
  simpa [fraction50,numerator50,denominator50,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_50 v N Z h
theorem denominator_nonzero_51 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator51 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 13 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator51,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_51 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction51 := by
  simpa [fraction51,numerator51,denominator51,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_51 v N Z h
theorem denominator_nonzero_52 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator52 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator52,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_52 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction52 := by
  simpa [fraction52,numerator52,denominator52,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_52 v N Z h
theorem denominator_nonzero_53 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator53 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator53,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_53 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction53 := by
  simpa [fraction53,numerator53,denominator53,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_53 v N Z h
theorem denominator_nonzero_54 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator54 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator54,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_54 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction54 := by
  simpa [fraction54,numerator54,denominator54,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_54 v N Z h
theorem denominator_nonzero_55 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator55 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator55,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_55 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction55 := by
  simpa [fraction55,numerator55,denominator55,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_55 v N Z h
theorem denominator_nonzero_56 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator56 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator56,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_56 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction56 := by
  simpa [fraction56,numerator56,denominator56,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_56 v N Z h
theorem denominator_nonzero_57 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator57 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 7 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
  simp only [denominator57,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_57 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction57 := by
  simpa [fraction57,numerator57,denominator57,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_57 v N Z h
theorem denominator_nonzero_58 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator58 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) / (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 7 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 2 h.f6)) (pow_ne_zero 2 h.f7))
  simp only [denominator58,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_58 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction58 := by
  simpa [fraction58,numerator58,denominator58,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_58 v N Z h
theorem denominator_nonzero_59 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator59 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f8))
  simp only [denominator59,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_59 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction59 := by
  simpa [fraction59,numerator59,denominator59,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_59 v N Z h
theorem denominator_nonzero_60 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator60 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 4 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
  simp only [denominator60,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_60 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction60 := by
  simpa [fraction60,numerator60,denominator60,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_60 v N Z h
theorem denominator_nonzero_61 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator61 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 3 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
  simp only [denominator61,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_61 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction61 := by
  simpa [fraction61,numerator61,denominator61,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_61 v N Z h
theorem denominator_nonzero_62 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator62 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 16 h.f0)) (pow_ne_zero 26 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator62,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_62 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction62 := by
  simpa [fraction62,numerator62,denominator62,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_62 v N Z h
theorem denominator_nonzero_63 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator63 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 17 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator63,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_63 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction63 := by
  simpa [fraction63,numerator63,denominator63,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_63 v N Z h
theorem denominator_nonzero_64 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator64 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 24 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator64,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_64 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction64 := by
  simpa [fraction64,numerator64,denominator64,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_64 v N Z h
theorem denominator_nonzero_65 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator65 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 16 h.f0)) (pow_ne_zero 28 h.f1))
  simp only [denominator65,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_65 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction65 := by
  simpa [fraction65,numerator65,denominator65,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_65 v N Z h
theorem denominator_nonzero_66 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator66 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 20 h.f1)) (pow_ne_zero 1 h.f10))
  simp only [denominator66,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_66 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction66 := by
  simpa [fraction66,numerator66,denominator66,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_66 v N Z h
theorem denominator_nonzero_67 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator67 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 24 h.f1)) (pow_ne_zero 1 h.f10))
  simp only [denominator67,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_67 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction67 := by
  simpa [fraction67,numerator67,denominator67,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_67 v N Z h
theorem denominator_nonzero_68 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator68 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 24 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator68,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_68 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction68 := by
  simpa [fraction68,numerator68,denominator68,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_68 v N Z h
theorem denominator_nonzero_69 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator69 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 20 h.f1))
  simp only [denominator69,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_69 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction69 := by
  simpa [fraction69,numerator69,denominator69,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_69 v N Z h
theorem denominator_nonzero_70 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator70 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 15 h.f1)) (pow_ne_zero 1 h.f10))
  simp only [denominator70,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_70 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction70 := by
  simpa [fraction70,numerator70,denominator70,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_70 v N Z h
theorem denominator_nonzero_71 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator71 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 26 h.f1))
  simp only [denominator71,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_71 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction71 := by
  simpa [fraction71,numerator71,denominator71,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_71 v N Z h
theorem denominator_nonzero_72 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator72 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 16 h.f0)) (pow_ne_zero 30 h.f1))
  simp only [denominator72,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_72 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction72 := by
  simpa [fraction72,numerator72,denominator72,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_72 v N Z h
theorem denominator_nonzero_73 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator73 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 22 h.f1)) (pow_ne_zero 1 h.f10))
  simp only [denominator73,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_73 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction73 := by
  simpa [fraction73,numerator73,denominator73,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_73 v N Z h
theorem denominator_nonzero_74 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator74 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 26 h.f1)) (pow_ne_zero 1 h.f10))
  simp only [denominator74,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_74 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction74 := by
  simpa [fraction74,numerator74,denominator74,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_74 v N Z h
theorem denominator_nonzero_75 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator75 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 26 h.f1))
  simp only [denominator75,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_75 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction75 := by
  simpa [fraction75,numerator75,denominator75,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_75 v N Z h
theorem denominator_nonzero_76 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator76 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 26 h.f1))
  simp only [denominator76,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_76 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction76 := by
  simpa [fraction76,numerator76,denominator76,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_76 v N Z h
theorem denominator_nonzero_77 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator77 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 22 h.f1))
  simp only [denominator77,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_77 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction77 := by
  simpa [fraction77,numerator77,denominator77,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_77 v N Z h
theorem denominator_nonzero_78 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator78 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 17 h.f1)) (pow_ne_zero 1 h.f10))
  simp only [denominator78,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_78 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction78 := by
  simpa [fraction78,numerator78,denominator78,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_78 v N Z h
theorem denominator_nonzero_79 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator79 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 17 h.f1))
  simp only [denominator79,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_79 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction79 := by
  simpa [fraction79,numerator79,denominator79,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_79 v N Z h
theorem denominator_nonzero_80 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator80 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator80,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_80 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction80 := by
  simpa [fraction80,numerator80,denominator80,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_80 v N Z h
theorem denominator_nonzero_81 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator81 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 20 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f10))
  simp only [denominator81,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_81 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction81 := by
  simpa [fraction81,numerator81,denominator81,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_81 v N Z h
theorem denominator_nonzero_82 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator82 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : K) / (1 : K) ≠ 0) (pow_ne_zero 14 h.f0)) (pow_ne_zero 22 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f10))
  simp only [denominator82,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_82 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction82 := by
  simpa [fraction82,numerator82,denominator82,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_82 v N Z h
theorem denominator_nonzero_83 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator83 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3))
  simp only [denominator83,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_83 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction83 := by
  simpa [fraction83,numerator83,denominator83,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_83 v N Z h
theorem denominator_nonzero_84 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator84 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 16 h.f1))
  simp only [denominator84,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_84 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction84 := by
  simpa [fraction84,numerator84,denominator84,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_84 v N Z h
theorem denominator_nonzero_85 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator85 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 11 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f10))
  simp only [denominator85,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_85 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction85 := by
  simpa [fraction85,numerator85,denominator85,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_85 v N Z h
theorem denominator_nonzero_86 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator86 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 11 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f10))
  simp only [denominator86,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_86 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction86 := by
  simpa [fraction86,numerator86,denominator86,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_86 v N Z h
theorem denominator_nonzero_87 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator87 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f8))
  simp only [denominator87,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_87 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction87 := by
  simpa [fraction87,numerator87,denominator87,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_87 v N Z h
theorem denominator_nonzero_88 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator88 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
  simp only [denominator88,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_88 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction88 := by
  simpa [fraction88,numerator88,denominator88,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_88 v N Z h
theorem denominator_nonzero_89 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator89 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) / (1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 7 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9))
  simp only [denominator89,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_89 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction89 := by
  simpa [fraction89,numerator89,denominator89,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_89 v N Z h
theorem denominator_nonzero_90 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator90 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f10))
  simp only [denominator90,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_90 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction90 := by
  simpa [fraction90,numerator90,denominator90,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_90 v N Z h
theorem denominator_nonzero_91 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator91 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f10))
  simp only [denominator91,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_91 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction91 := by
  simpa [fraction91,numerator91,denominator91,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_91 v N Z h
theorem denominator_nonzero_92 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator92 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 7 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f10))
  simp only [denominator92,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_92 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction92 := by
  simpa [fraction92,numerator92,denominator92,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_92 v N Z h
theorem denominator_nonzero_93 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator93 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f10))
  simp only [denominator93,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_93 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction93 := by
  simpa [fraction93,numerator93,denominator93,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_93 v N Z h
theorem denominator_nonzero_94 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator94 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f10))
  simp only [denominator94,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_94 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction94 := by
  simpa [fraction94,numerator94,denominator94,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_94 v N Z h
theorem denominator_nonzero_95 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator95 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 9 h.f1)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f10))
  simp only [denominator95,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_95 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction95 := by
  simpa [fraction95,numerator95,denominator95,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_95 v N Z h
theorem denominator_nonzero_96 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator96 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f10))
  simp only [denominator96,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_96 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction96 := by
  simpa [fraction96,numerator96,denominator96,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_96 v N Z h
theorem denominator_nonzero_97 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator97 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f10))
  simp only [denominator97,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_97 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction97 := by
  simpa [fraction97,numerator97,denominator97,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_97 v N Z h
theorem denominator_nonzero_98 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator98 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) / (1 : K) ≠ 0) (pow_ne_zero 3 h.f1)) (pow_ne_zero 4 h.f0)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f10))
  simp only [denominator98,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_98 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction98 := by
  simpa [fraction98,numerator98,denominator98,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_98 v N Z h
theorem denominator_nonzero_99 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator99 ≠ 0 := by
  have hn := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (8 : K) / (1 : K) ≠ 0) (pow_ne_zero 3 h.f1)) (pow_ne_zero 4 h.f0)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 2 h.f6)) (pow_ne_zero 2 h.f7)) (pow_ne_zero 1 h.f10))
  simp only [denominator99,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  convert hn using 1 <;> ring
theorem fraction_regular_99 (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction99 := by
  simpa [fraction99,numerator99,denominator99,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_99 v N Z h
#print axioms original_regular_at
#print axioms fraction_regular_99
end
end JonesRec.Skein.K811PhysicalOffset1LiteralGuards
