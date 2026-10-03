import JonesRec.Holonomic.ThirdSourceGuard811
import JonesRec.Recon.PolynomialCircuit
/-! Literal derived source factor inventory. Original preproducts and source
denominator factorizations remain separate proof obligations.
Producer input SHA256: b472a3dcf979fe7ea013d52675e5ac4effe0580e3909ddf08d2af440791ec78a -/
namespace JonesRec.Holonomic.ThirdSourceGuardFactors811
open Recon.PolynomialCircuit ThirdSourceGuard811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
namespace F0
def factor : Expr 3 := (.add (.int (-1)) (.mul (.int (2)) (.pow (.var 2) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.frame using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F0
namespace F1
def factor : Expr 3 := (.mul (.int (1)) (.pow (.var 1) 1))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.N_ne using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F1
namespace F2
def factor : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 1))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.v_ne using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F2
namespace F3
def factor : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.colorPlus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F3
namespace F4
def factor : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.colorMinus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F4
namespace F5
def factor : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.color2Plus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F5
namespace F6
def factor : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.color2Minus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F6
namespace F7
def factor : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.oddPlus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F7
namespace F8
def factor : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : ProjectionRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.oddMinus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (projection_regular_at v hv n k)
#print axioms factor_ne
#print axioms actual_ne
end F8
namespace F9
def factor : Expr 3 := (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.pow (.var 1) 2)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.endpoint using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F9
namespace F10
def factor : Expr 3 := (.add (.int (-1)) (.mul (.int (2)) (.pow (.var 2) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.frame using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F10
namespace F11
def factor : Expr 3 := (.mul (.int (1)) (.pow (.var 1) 1))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.N_ne using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F11
namespace F12
def factor : Expr 3 := (.mul (.int (1)) (.pow (.var 0) 1))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.v_ne using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F12
namespace F13
def factor : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.colorPlus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F13
namespace F14
def factor : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 1)) (.pow (.var 1) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.colorMinus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F14
namespace F15
def factor : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.color2Plus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F15
namespace F16
def factor : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.color2Minus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F16
namespace F17
def factor : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 2) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.self using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F17
namespace F18
def factor : Expr 3 := (.add (.int (1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.oddPlus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F18
namespace F19
def factor : Expr 3 := (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 3)) (.pow (.var 1) 2)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.oddMinus using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F19
namespace F20
def factor : Expr 3 := (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 0) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.extra using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F20
namespace F21
def factor : Expr 3 := (.add (.int (-1)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.mixed using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F21
namespace F22
def factor : Expr 3 := (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)))
omit [Algebra ℚ K] in
theorem factor_ne (v N X : K) (h : TransportRegular v N X) :
    eval ![v,N,X] factor ≠ 0 := by
  convert h.extra2 using 1 <;>
    simp only [factor,eval,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Int.cast_one,
      Int.cast_neg,Int.cast_ofNat] <;> ring
theorem actual_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k < n) :
    eval ![v,v^n,v^(2*k)] factor ≠ 0 :=
  factor_ne _ _ _ (transport_regular_at v hv n k hk)
#print axioms factor_ne
#print axioms actual_ne
end F22
end
end JonesRec.Holonomic.ThirdSourceGuardFactors811
