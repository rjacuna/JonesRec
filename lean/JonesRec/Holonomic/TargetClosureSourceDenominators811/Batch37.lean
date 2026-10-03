import JonesRec.Holonomic.TargetClosureSourceDenominators811.Atoms
/-! Exact factors of the242-row source coefficient bank. Primitive and
source semantics are separate obligations. Inventory SHA256: c43ff2f2378d858d641d6c7581b9a7d6f78fba20f3a12e54a5aaf097d40482f8 -/
namespace JonesRec.Holonomic.TargetClosureSourceDenominators811
open Recon.PolynomialCircuit TargetClosureKernelGuards811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D296
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.pow (.var 1) 6)) (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.pow (.var 1) 10))) (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.pow (.var 1) 10))) (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.pow (.var 1) 10))) (.mul (.mul (.int (-4)) (.pow (.var 0) 11)) (.pow (.var 1) 12))) (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.pow (.var 1) 12))) (.mul (.mul (.int (-2)) (.pow (.var 0) 13)) (.pow (.var 1) 14))) (.mul (.mul (.int (-1)) (.pow (.var 0) 15)) (.pow (.var 1) 12))) (.mul (.mul (.int (2)) (.pow (.var 0) 15)) (.pow (.var 1) 14))) (.mul (.mul (.int (-1)) (.pow (.var 0) 17)) (.pow (.var 1) 14))) (.mul (.mul (.int (2)) (.pow (.var 0) 17)) (.pow (.var 1) 16)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 5)) (.pow P1 6)) (.pow P6 1)) (.pow P7 1)) (.pow P8 1)) (.pow P9 1)) (.pow P11 1)) (.pow P14 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 18 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P0)^5)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P14)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 5 (P0_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn
theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)
    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply mul_ne_zero _ (denominator_ne v N X h)
  exact_mod_cast hu
theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    eval ![v,v^n,(0 : K)] original ≠ 0 :=
  denominator_ne _ _ _ (source_regular_at v hv n)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms scaled_denominator_ne
#print axioms actual_denominator_ne
end D296
namespace D297
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 1)) (.pow (.var 1) 4)) (.mul (.mul (.int (2)) (.pow (.var 0) 1)) (.pow (.var 1) 6))) (.mul (.mul (.int (3)) (.pow (.var 0) 5)) (.pow (.var 1) 6))) (.mul (.mul (.int (-5)) (.pow (.var 0) 5)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.pow (.var 1) 10))) (.mul (.mul (.int (-3)) (.pow (.var 0) 9)) (.pow (.var 1) 8))) (.mul (.mul (.int (3)) (.pow (.var 0) 9)) (.pow (.var 1) 10))) (.mul (.mul (.int (6)) (.pow (.var 0) 9)) (.pow (.var 1) 12))) (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.pow (.var 1) 10))) (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.pow (.var 1) 12))) (.mul (.mul (.int (-6)) (.pow (.var 0) 13)) (.pow (.var 1) 14))) (.mul (.mul (.int (-1)) (.pow (.var 0) 17)) (.pow (.var 1) 14))) (.mul (.mul (.int (2)) (.pow (.var 0) 17)) (.pow (.var 1) 16)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 1)) (.pow P1 4)) (.pow P4 1)) (.pow P5 1)) (.pow P6 3)) (.pow P7 3)) (.pow P11 1)) (.pow P14 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 18 2048 [2048] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P0)^1)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P14)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn
theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)
    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply mul_ne_zero _ (denominator_ne v N X h)
  exact_mod_cast hu
theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    eval ![v,v^n,(0 : K)] original ≠ 0 :=
  denominator_ne _ _ _ (source_regular_at v hv n)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms scaled_denominator_ne
#print axioms actual_denominator_ne
end D297
namespace D298
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 1) 4)) (.mul (.int (-2)) (.pow (.var 1) 6))) (.mul (.mul (.int (-3)) (.pow (.var 0) 4)) (.pow (.var 1) 6))) (.mul (.mul (.int (5)) (.pow (.var 0) 4)) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 10))) (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 10))) (.mul (.mul (.int (-6)) (.pow (.var 0) 8)) (.pow (.var 1) 12))) (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 10))) (.mul (.mul (.int (-5)) (.pow (.var 0) 10)) (.pow (.var 1) 12))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 14))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 12))) (.mul (.mul (.int (6)) (.pow (.var 0) 12)) (.pow (.var 1) 14))) (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.pow (.var 1) 14))) (.mul (.mul (.int (6)) (.pow (.var 0) 14)) (.pow (.var 1) 16))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 14))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 16))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 16))) (.mul (.mul (.int (-6)) (.pow (.var 0) 18)) (.pow (.var 1) 18))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 18))) (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 20)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P1 4)) (.pow P4 1)) (.pow P5 1)) (.pow P6 3)) (.pow P7 3)) (.pow P8 1)) (.pow P9 1)) (.pow P11 1)) (.pow P14 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 8192 [8192] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P14)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn
theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)
    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply mul_ne_zero _ (denominator_ne v N X h)
  exact_mod_cast hu
theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    eval ![v,v^n,(0 : K)] original ≠ 0 :=
  denominator_ne _ _ _ (source_regular_at v hv n)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms scaled_denominator_ne
#print axioms actual_denominator_ne
end D298
namespace D299
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.int (1)) (.mul (.mul (.int (-3)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 6))) (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P4 1)) (.pow P5 1)) (.pow P6 3)) (.pow P7 3)) (.pow P14 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P14)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn
theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)
    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply mul_ne_zero _ (denominator_ne v N X h)
  exact_mod_cast hu
theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    eval ![v,v^n,(0 : K)] original ≠ 0 :=
  denominator_ne _ _ _ (source_regular_at v hv n)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms scaled_denominator_ne
#print axioms actual_denominator_ne
end D299
namespace D300
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.mul (.int (-3)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 6))) (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P1 2)) (.pow P4 1)) (.pow P5 1)) (.pow P6 3)) (.pow P7 3)) (.pow P14 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P14)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn
theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)
    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply mul_ne_zero _ (denominator_ne v N X h)
  exact_mod_cast hu
theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    eval ![v,v^n,(0 : K)] original ≠ 0 :=
  denominator_ne _ _ _ (source_regular_at v hv n)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms scaled_denominator_ne
#print axioms actual_denominator_ne
end D300
namespace D301
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.pow (.var 1) 4))) (.mul (.mul (.int (-3)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.int (5)) (.pow (.var 0) 4)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 8))) (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.int (-6)) (.pow (.var 0) 8)) (.pow (.var 1) 10))) (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.int (-5)) (.pow (.var 0) 10)) (.pow (.var 1) 10))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 12))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.int (6)) (.pow (.var 0) 12)) (.pow (.var 1) 12))) (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.int (6)) (.pow (.var 0) 14)) (.pow (.var 1) 14))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 14))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.int (-6)) (.pow (.var 0) 18)) (.pow (.var 1) 16))) (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 18)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P1 2)) (.pow P4 1)) (.pow P5 1)) (.pow P6 3)) (.pow P7 3)) (.pow P8 1)) (.pow P9 1)) (.pow P11 1)) (.pow P14 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 8192 [8192] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P14)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn
theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)
    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply mul_ne_zero _ (denominator_ne v N X h)
  exact_mod_cast hu
theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    eval ![v,v^n,(0 : K)] original ≠ 0 :=
  denominator_ne _ _ _ (source_regular_at v hv n)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms scaled_denominator_ne
#print axioms actual_denominator_ne
end D301
namespace D302
def original : Expr 3 := (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4))
def factored : Expr 3 := (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 4))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 4 [4] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^4) ≠ 0 := (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn
theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)
    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply mul_ne_zero _ (denominator_ne v N X h)
  exact_mod_cast hu
theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    eval ![v,v^n,(0 : K)] original ≠ 0 :=
  denominator_ne _ _ _ (source_regular_at v hv n)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms scaled_denominator_ne
#print axioms actual_denominator_ne
end D302
namespace D303
def original : Expr 3 := (.add (.add (.int (1)) (.mul (.mul (.int (-4)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.pow (.var 1) 4)))
def factored : Expr 3 := (.mul (.int (1)) (.pow P10 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 5 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((1 : K)*(eval ![v,N,X] P10)^2) ≠ 0 := (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P10_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn
theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)
    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply mul_ne_zero _ (denominator_ne v N X h)
  exact_mod_cast hu
theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    eval ![v,v^n,(0 : K)] original ≠ 0 :=
  denominator_ne _ _ _ (source_regular_at v hv n)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms scaled_denominator_ne
#print axioms actual_denominator_ne
end D303
end
end JonesRec.Holonomic.TargetClosureSourceDenominators811
