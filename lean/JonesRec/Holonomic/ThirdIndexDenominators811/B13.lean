import JonesRec.Holonomic.ThirdIndexDenominatorFactors811
/-! Original denominators 208..223, before any cancellation.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdIndexDenominators811.B13
open Recon.PolynomialCircuit ThirdIndexDenominatorFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D208
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 2)) (.pow P1 2)) (.pow P2 1)) (.pow P10 1)) (.pow P11 1)) (.pow P3 2)) (.pow P5 2)) (.pow P6 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 23 1024 [1024] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^2)*(eval ![v,N,X] P6)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 2 (P5_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D208
namespace D209
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 2)) (.pow P2 1)) (.pow P3 2)) (.pow P5 2)) (.pow P6 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^2)*(eval ![v,N,X] P6)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 2 (P5_ne v N X h))) (pow_ne_zero 2 (P6_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D209
namespace D210
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-3)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 16)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P2 1)) (.pow P10 1)) (.pow P11 1)) (.pow P3 2)) (.pow P5 3)) (.pow P6 3))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 27 4096 [4096] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^3)*(eval ![v,N,X] P6)^3) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 3 (P5_ne v N X h))) (pow_ne_zero 3 (P6_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D210
namespace D211
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 2)) (.pow P1 2)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P10 1)) (.pow P11 1)) (.pow P3 2)) (.pow P12 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P12)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P12_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D211
namespace D212
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 2)) (.pow P1 4)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P10 1)) (.pow P11 1)) (.pow P3 2)) (.pow P12 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 21 2048 [2048] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P12)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P12_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D212
namespace D213
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.int (4)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.int (-8)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-12)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.int (9)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (8)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (10)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-13)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-5)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.int (7)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (9)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (10)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.int (-7)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (10)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.pow (.var 1) 14))) (.mul (.mul (.mul (.int (7)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-7)) (.pow (.var 0) 20)) (.pow (.var 1) 14)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 16))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 14)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 16)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 16)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 2)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P5 1)) (.pow P6 1)) (.pow P12 1)) (.pow P13 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 8192 [8192] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((-1 : K)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P12)^1)*(eval ![v,N,X] P13)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P12_ne v N X h))) (pow_ne_zero 1 (P13_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D213
namespace D214
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (1)) (.pow P1 2)) (.pow P2 1)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((1 : K)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D214
namespace D215
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 4)) (.pow P2 1)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 13 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((-1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D215
namespace D216
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 2)) (.pow P1 6)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D216
namespace D217
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 2)) (.pow P1 6)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 19 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D217
namespace D218
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P0 2)) (.pow P1 8)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 21 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^8)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 8 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D218
namespace D219
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 1)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 5)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P1 1)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 14 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P1)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D219
namespace D220
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 1)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 5)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.pow (.var 1) 8)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 1)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 14 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((-1 : K)*(eval ![v,N,X] P1)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D220
namespace D221
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P1 2)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D221
namespace D222
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P1 6)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P5 1)) (.pow P6 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 25 2048 [2048] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D222
namespace D223
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 4)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((-1 : K)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D223
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((3,145),208),((3,153),209),((3,161),210),((3,163),211),((3,167),212),((3,169),213),((4,4),214),((4,8),215),((4,26),216),((4,28),217),((4,34),218),((4,38),217),((4,40),216),((4,50),219),((4,52),220),((4,66),221),((4,68),222),((4,74),223),((4,116),222),((10,58),223),((10,70),223),((10,100),218),((10,120),218),((26,28),221),((26,36),223),((26,38),221),((26,46),223),((26,48),223),((54,58),217),((54,70),217),((65,167),211),((66,8),214),((66,34),216),((66,36),217),((66,46),217),((66,48),217),((66,74),221)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<174 ∧ x.1.2<174 ∧ 208≤x.2 ∧ x.2<224))=true := by decide
#print axioms coordinate_checks
end
end JonesRec.Holonomic.ThirdIndexDenominators811.B13
