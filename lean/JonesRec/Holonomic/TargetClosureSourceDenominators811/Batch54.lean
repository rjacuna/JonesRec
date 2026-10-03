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
namespace D432
def original : Expr 3 := (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 14)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 14)) (.pow P1 4)) (.pow P4 1)) (.pow P5 1)) (.pow P8 2)) (.pow P9 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 29 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P0)^14)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P9)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 14 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P9_ne v N X h)))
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
end D432
namespace D433
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.pow (.var 1) 2)) (.mul (.mul (.int (4)) (.pow (.var 0) 16)) (.pow (.var 1) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 16)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 4))) (.mul (.mul (.int (8)) (.pow (.var 0) 20)) (.pow (.var 1) 6))) (.mul (.mul (.int (-8)) (.pow (.var 0) 22)) (.pow (.var 1) 6))) (.mul (.mul (.int (-8)) (.pow (.var 0) 22)) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 6))) (.mul (.mul (.int (8)) (.pow (.var 0) 24)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 8))) (.mul (.mul (.int (-4)) (.pow (.var 0) 26)) (.pow (.var 1) 10))) (.mul (.mul (.int (4)) (.pow (.var 0) 28)) (.pow (.var 1) 10))) (.mul (.mul (.int (4)) (.pow (.var 0) 28)) (.pow (.var 1) 12))) (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 10))) (.mul (.mul (.int (-4)) (.pow (.var 0) 30)) (.pow (.var 1) 12))) (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 12)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 14)) (.pow P1 2)) (.pow P4 1)) (.pow P5 1)) (.pow P8 2)) (.pow P9 2)) (.pow P12 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 33 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^14)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P4)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P9)^2)*(eval ![v,N,X] P12)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 14 (P0_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P9_ne v N X h))) (pow_ne_zero 2 (P12_ne v N X h)))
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
end D433
namespace D434
def original : Expr 3 := (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 6)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P0 12)) (.pow P1 6)) (.pow P12 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P0)^12)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P12)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 12 (P0_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 2 (P12_ne v N X h)))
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
end D434
namespace D435
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.mul (.mul (.int (4)) (.pow (.var 0) 16)) (.pow (.var 1) 6))) (.mul (.mul (.int (8)) (.pow (.var 0) 16)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 6))) (.mul (.mul (.int (-8)) (.pow (.var 0) 18)) (.pow (.var 1) 8))) (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.pow (.var 1) 10))) (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 8))) (.mul (.mul (.int (8)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.int (-5)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.mul (.mul (.int (-8)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 10))) (.mul (.mul (.int (8)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.int (4)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.int (-4)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 14)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 14)) (.pow P1 6)) (.pow P4 2)) (.pow P5 2)) (.pow P8 1)) (.pow P9 1)) (.pow P12 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 29 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^14)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P4)^2)*(eval ![v,N,X] P5)^2)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P12)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 14 (P0_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 2 (P4_ne v N X h))) (pow_ne_zero 2 (P5_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P12_ne v N X h)))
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
end D435
namespace D436
def original : Expr 3 := (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 4)) (.pow P8 2)) (.pow P9 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P9)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P9_ne v N X h)))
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
end D436
namespace D437
def original : Expr 3 := (.add (.add (.add (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 4))) (.mul (.mul (.int (4)) (.pow (.var 0) 16)) (.pow (.var 1) 8))) (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 8)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 4)) (.pow P8 1)) (.pow P9 1)) (.pow P12 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 21 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P12)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P12_ne v N X h)))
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
end D437
namespace D438
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.pow (.var 1) 4))) (.mul (.mul (.int (-8)) (.pow (.var 0) 12)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 4))) (.mul (.mul (.int (8)) (.pow (.var 0) 14)) (.pow (.var 1) 6))) (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 6))) (.mul (.mul (.int (-12)) (.pow (.var 0) 16)) (.pow (.var 1) 8))) (.mul (.mul (.int (9)) (.pow (.var 0) 18)) (.pow (.var 1) 8))) (.mul (.mul (.int (16)) (.pow (.var 0) 18)) (.pow (.var 1) 10))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 8))) (.mul (.mul (.int (-16)) (.pow (.var 0) 20)) (.pow (.var 1) 10))) (.mul (.mul (.int (-8)) (.pow (.var 0) 20)) (.pow (.var 1) 12))) (.mul (.mul (.int (4)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.mul (.mul (.int (12)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.mul (.mul (.int (-6)) (.pow (.var 0) 24)) (.pow (.var 1) 12))) (.mul (.mul (.int (-8)) (.pow (.var 0) 24)) (.pow (.var 1) 14))) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.mul (.mul (.int (8)) (.pow (.var 0) 26)) (.pow (.var 1) 14))) (.mul (.mul (.int (4)) (.pow (.var 0) 26)) (.pow (.var 1) 16))) (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 14))) (.mul (.mul (.int (-4)) (.pow (.var 0) 28)) (.pow (.var 1) 16))) (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 16)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 10)) (.pow P1 4)) (.pow P4 2)) (.pow P5 2)) (.pow P8 2)) (.pow P9 2)) (.pow P12 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 31 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^10)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P4)^2)*(eval ![v,N,X] P5)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P9)^2)*(eval ![v,N,X] P12)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 10 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 2 (P4_ne v N X h))) (pow_ne_zero 2 (P5_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P9_ne v N X h))) (pow_ne_zero 2 (P12_ne v N X h)))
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
end D438
namespace D439
def original : Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.mul (.int (3)) (.pow (.var 0) 9)) (.pow (.var 1) 4))) (.mul (.mul (.int (-3)) (.pow (.var 0) 15)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 21)) (.pow (.var 1) 12)))
def factored : Expr 3 := (.mul (.mul (.mul (.int (1)) (.pow P0 3)) (.pow P8 3)) (.pow P9 3))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original = eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 22 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : SourceRegular v N) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((1 : K)*(eval ![v,N,X] P0)^3)*(eval ![v,N,X] P8)^3)*(eval ![v,N,X] P9)^3) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 3 (P0_ne v N X h))) (pow_ne_zero 3 (P8_ne v N X h))) (pow_ne_zero 3 (P9_ne v N X h)))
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
end D439
end
end JonesRec.Holonomic.TargetClosureSourceDenominators811
