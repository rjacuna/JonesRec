import JonesRec.Holonomic.ThirdColorDenominatorFactors811
/-! Original denominators 112..127, before any cancellation.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdColorDenominators811.B7
open Recon.PolynomialCircuit ThirdColorDenominatorFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D112
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 12)) (.pow P6 1)) (.pow P7 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 27 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D112
namespace D113
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P12 1)) (.pow P0 8)) (.pow P1 12)) (.pow P13 1)) (.pow P14 1)) (.pow P6 1)) (.pow P7 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 29 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^12)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 12 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D113
namespace D114
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P5 1)) (.pow P1 2)) (.pow P6 2)) (.pow P7 2)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D114
namespace D115
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P1 2)) (.pow P13 1)) (.pow P14 1)) (.pow P6 2)) (.pow P7 2)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D115
namespace D116
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P12 1)) (.pow P1 2)) (.pow P13 1)) (.pow P14 1)) (.pow P6 2)) (.pow P7 2)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D116
namespace D117
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 15)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 15)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 15)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 19)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 19)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 21)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 21)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 21)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 23)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 23)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 25)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 25)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 27)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 27)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 29)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 29)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 33)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 33)) (.pow (.var 1) 20)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 2)) (.pow P1 3)) (.pow P2 1)) (.pow P3 1)) (.pow P6 3)) (.pow P7 3)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 34 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^3)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 3 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D117
namespace D118
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 5)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 7)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 11)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 11)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 15)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 15)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 17)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 17)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 19)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 19)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 21)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 21)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 23)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 23)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 25)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 25)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 27)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 27)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 29)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 31)) (.pow (.var 1) 20)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P0 2)) (.pow P1 3)) (.pow P13 1)) (.pow P14 1)) (.pow P6 3)) (.pow P7 3)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 32 2048 [2048] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^3)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P6)^3)*(eval ![v,N,X] P7)^3)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 3 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h))) (pow_ne_zero 3 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D118
namespace D119
def original : Expr 3 := (.add (.add (.add (.mul (.int (-1)) (.pow (.var 1) 4)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 4)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 9 16 [16] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((-1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D119
namespace D120
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 8)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P1 6)) (.pow P0 8)) (.pow P2 1)) (.pow P3 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D120
namespace D121
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 8)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D121
namespace D122
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 1) 4)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 4)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P0)^4)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P0_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D122
namespace D123
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 6)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 1)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 4)) (.pow P0 6)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P0)^6)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 6 (P0_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D123
namespace D124
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 8)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P5 1)) (.pow P1 6)) (.pow P0 8)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D124
namespace D125
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 16)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 20)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 26)) (.pow (.var 1) 18)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 20)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 28)) (.pow (.var 1) 20)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 28)) (.pow (.var 1) 20)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 22)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 30)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 32)) (.pow (.var 1) 22)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 22)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 24)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 34)) (.pow (.var 1) 24)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 8)) (.pow P1 8)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 2)) (.pow P7 2)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 35 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((((((1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^8)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 8 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D125
namespace D126
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.mul (.int (2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P5 1)) (.pow P0 2)) (.pow P2 1)) (.pow P3 1)) (.pow P6 1)) (.pow P7 1)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((-1 : K)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D126
namespace D127
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 18)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P12 1)) (.pow P5 1)) (.pow P0 2)) (.pow P1 2)) (.pow P13 1)) (.pow P14 1)) (.pow P2 1)) (.pow P3 1)) (.pow P6 2)) (.pow P7 2)) (.pow P11 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 29 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdColorGuard811.Regular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((((((-1 : K)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P13)^1)*(eval ![v,N,X] P14)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^1)*(eval ![v,N,X] P6)^2)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h))) (pow_ne_zero 1 (P14_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P3_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdColorGuard811.regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D127
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((2,118),112),((2,119),112),((2,120),113),((2,121),113),((2,122),114),((2,123),114),((2,124),115),((2,125),116),((2,126),117),((2,127),117),((2,128),118),((2,129),118),((2,130),119),((2,131),119),((2,134),120),((2,135),120),((2,136),121),((2,137),121),((2,142),122),((2,143),122),((2,144),123),((2,145),123),((2,146),124),((2,147),124),((2,148),125),((2,149),125),((2,150),126),((2,151),126),((2,152),127),((2,153),127),((6,83),127),((134,146),123),((134,147),123),((134,148),123),((134,149),123)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<174 ∧ x.1.2<174 ∧ 112≤x.2 ∧ x.2<128))=true := by decide
#print axioms coordinate_checks
end
end JonesRec.Holonomic.ThirdColorDenominators811.B7
