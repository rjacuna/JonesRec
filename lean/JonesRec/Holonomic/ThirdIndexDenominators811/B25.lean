import JonesRec.Holonomic.ThirdIndexDenominatorFactors811
/-! Original denominators 400..415, before any cancellation.
Source SHA256: 06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce -/
namespace JonesRec.Holonomic.ThirdIndexDenominators811.B25
open Recon.PolynomialCircuit ThirdIndexDenominatorFactors811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
namespace D400
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P1 2)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P3 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 9 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P3)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D400
namespace D401
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P0 2)) (.pow P1 4)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P3 2)) (.pow P5 1)) (.pow P6 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D401
namespace D402
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-2)) (.pow (.var 2) 2))) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P9 1)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P3 2)) (.pow P5 1)) (.pow P6 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 13 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D402
namespace D403
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P9 1)) (.pow P0 2)) (.pow P1 4)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P3 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^4)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P3)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 4 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D403
namespace D404
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P9 1)) (.pow P1 2)) (.pow P2 1)) (.pow P3 2)) (.pow P5 1)) (.pow P6 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 13 256 [256] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D404
namespace D405
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P9 1)) (.pow P0 2)) (.pow P1 6)) (.pow P2 1)) (.pow P3 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P1)^6)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 6 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D405
namespace D406
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-2)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.int (-1)) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 2)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (1)) (.pow P9 1)) (.pow P0 2)) (.pow P2 1)) (.pow P3 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 5 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D406
namespace D407
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 1) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-2)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.int (-1)) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P9 1)) (.pow P0 2)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P3 2)) (.pow P5 1)) (.pow P6 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 13 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((((((1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P0)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P0_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D407
namespace D408
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P10 1)) (.pow P11 1)) (.pow P3 2)) (.pow P12 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P12)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P12_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D408
namespace D409
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-5)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P2 1)) (.pow P7 2)) (.pow P8 2)) (.pow P10 1)) (.pow P11 1)) (.pow P3 2)) (.pow P12 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 17 2048 [2048] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((-1 : K)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^2)*(eval ![v,N,X] P8)^2)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P12)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P7_ne v N X h))) (pow_ne_zero 2 (P8_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P12_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D409
namespace D410
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-2)) (.pow (.var 2) 2))) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 5))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 4)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (-1)) (.pow P9 1)) (.pow P2 1)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 9 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((-1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D410
namespace D411
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 2)) (.pow (.var 2) 5))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 4)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.int (-1)) (.pow P9 1)) (.pow P1 2)) (.pow P2 1)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 11 128 [128] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((-1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D411
namespace D412
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P10 1)) (.pow P11 1)) (.pow P3 2)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 15 512 [512] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((1 : K)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D412
namespace D413
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 2)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 12)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 12)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.int (1)) (.pow P2 1)) (.pow P7 1)) (.pow P8 1)) (.pow P10 1)) (.pow P11 1)) (.pow P3 2)) (.pow P5 1)) (.pow P6 1)) (.pow P4 1))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 21 2048 [2048] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : ((((((((((1 : K)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P7)^1)*(eval ![v,N,X] P8)^1)*(eval ![v,N,X] P10)^1)*(eval ![v,N,X] P11)^1)*(eval ![v,N,X] P3)^2)*(eval ![v,N,X] P5)^1)*(eval ![v,N,X] P6)^1)*(eval ![v,N,X] P4)^1) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 1 (P7_ne v N X h))) (pow_ne_zero 1 (P8_ne v N X h))) (pow_ne_zero 1 (P10_ne v N X h))) (pow_ne_zero 1 (P11_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h))) (pow_ne_zero 1 (P5_ne v N X h))) (pow_ne_zero 1 (P6_ne v N X h))) (pow_ne_zero 1 (P4_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D413
namespace D414
def original : Expr 3 := (.add (.add (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2)))
def factored : Expr 3 := (.mul (.mul (.int (-1)) (.pow P2 1)) (.pow P3 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 5 32 [32] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((-1 : K)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D414
namespace D415
def original : Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 2) 2))) (.mul (.mul (.int (-4)) (.pow (.var 0) 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.pow (.var 2) 3)))
def factored : Expr 3 := (.mul (.mul (.mul (.mul (.int (-1)) (.pow P9 1)) (.pow P1 2)) (.pow P2 1)) (.pow P3 2))
def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)
theorem factor_binding (v N X : K) :
    eval ![v,N,X] original=eval ![v,N,X] factored := by
  apply sub_eq_zero.mp
  have hc := check_sound crossCircuit 7 64 [64] 0 (by decide) ![v,N,X]
  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc
theorem denominator_ne (v N X : K) (h : ThirdSourceGuard811.TransportRegular v N X) :
    eval ![v,N,X] original ≠ 0 := by
  rw [factor_binding]
  have hn : (((((-1 : K)*(eval ![v,N,X] P9)^1)*(eval ![v,N,X] P1)^2)*(eval ![v,N,X] P2)^1)*(eval ![v,N,X] P3)^2) ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 1 (P9_ne v N X h))) (pow_ne_zero 2 (P1_ne v N X h))) (pow_ne_zero 1 (P2_ne v N X h))) (pow_ne_zero 2 (P3_ne v N X h)))
  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn
theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] original ≠ 0 :=
  denominator_ne _ _ _ (ThirdSourceGuard811.transport_regular_at v hv n k hk)
#print axioms factor_binding
#print axioms denominator_ne
#print axioms actual_denominator_ne
end D415
def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [((15,59),400),((15,61),401),((15,63),402),((15,65),403),((15,95),404),((15,99),405),((15,135),406),((15,137),407),((15,163),408),((15,167),409),((18,62),410),((18,94),411),((18,164),412),((18,165),413),((19,19),414),((19,63),415),((22,64),410),((22,98),411),((23,23),414),((23,65),415),((23,167),408),((26,150),410),((27,5),414),((27,127),402),((31,71),400),((31,73),401),((31,79),402),((31,81),403),((31,115),404),((31,119),405),((31,147),406),((31,149),407),((34,150),410),((35,79),402),((35,115),404),((38,78),410),((38,114),411),((38,170),412),((38,171),413),((39,39),414),((39,79),415),((42,80),410),((42,118),411),((42,166),412),((42,167),413),((42,170),413),((43,43),414),((43,81),415),((46,82),410),((46,122),411),((47,47),414),((47,83),415),((50,84),410),((50,126),411),((50,172),412),((50,173),413),((51,51),414),((51,85),415),((62,62),411),((62,164),412),((62,165),413),((63,139),406),((64,64),411),((64,164),413),((65,135),406),((75,75),400),((75,77),401),((78,78),411),((78,170),412),((78,171),413),((79,155),406),((80,80),411),((80,166),412),((80,167),413),((80,170),413),((81,147),406),((82,82),411),((84,84),411),((84,172),412),((84,173),413),((85,159),406),((91,63),407),((94,62),410),((94,94),411),((95,139),406),((98,64),410),((98,98),411),((99,135),406),((103,103),400),((103,105),401),((103,127),402),((107,79),407),((111,79),407),((111,125),401),((114,78),410),((114,114),411),((115,155),406),((118,80),410),((118,118),411),((119,147),406),((122,82),410),((122,122),411),((126,84),410),((126,126),411),((127,159),406)]
theorem coordinate_checks : coordinateDenominators.all (fun x =>
    decide (x.1.1<174 ∧ x.1.2<174 ∧ 400≤x.2 ∧ x.2<416))=true := by decide
#print axioms coordinate_checks
end
end JonesRec.Holonomic.ThirdIndexDenominators811.B25
