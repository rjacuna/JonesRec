import JonesRec.Holonomic.Born23Color811

/-! All-offset transport of the actual joint-born finite source.
The full four-coordinate source includes its created child. Unlike an interior
box readout, this transport needs no support restriction. It binds arbitrary
operator coefficients to the actual shifted finite sources, without asserting
that a target row or a sequence residual vanishes. -/
namespace JonesRec.Holonomic.Born23ColorTarget811
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
abbrev Coordinate := Fin 4

/-- Column states advance by multiplication on the left. -/
def transport (v N : K) : ℕ → Matrix Coordinate Coordinate K
  | 0 => 1
  | r+1 => Born23Color811.colorMatrixAt v (v^r*N)*transport v N r

theorem actual_transport (v : K) [Ore.QGeneric v] (n r : ℕ) :
    Born23State811.source v (n+r)=
      (transport v (v^n) r).mulVec (Born23State811.source v n) := by
  induction r with
  | zero => simp [transport]
  | succ r ih =>
    have hn : v^(n+r)=v^r*v^n := by rw [pow_add,mul_comm]
    rw [Nat.add_succ,Born23Color811.actual_color_at v (n+r),hn,ih,
      Matrix.mulVec_mulVec]
    rfl

def matrices (v N : K) (r : ℕ) : List (Matrix Coordinate Coordinate K) :=
  ((List.range r).reverse).map (fun j => Born23Color811.colorMatrixAt v (v^j*N))

def orderedProduct (v N : K) (r : ℕ) : Matrix Coordinate Coordinate K :=
  (matrices v N r).prod

theorem product_succ (v N : K) (r : ℕ) :
    orderedProduct v N (r+1)=Born23Color811.colorMatrixAt v (v^r*N)*orderedProduct v N r := by
  simp [orderedProduct,matrices,List.range_succ,List.reverse_append]

theorem product_eq_transport (v N : K) (r : ℕ) :
    orderedProduct v N r=transport v N r := by
  induction r with
  | zero => simp [orderedProduct,matrices,transport]
  | succ r ih => rw [product_succ,transport,ih]

/-- The whole preceding product is used for a new readout. -/
def readout (v N : K) (r : ℕ) (c : Coordinate) : Coordinate → K :=
  orderedProduct v N r c

theorem readout_succ (v N : K) (r : ℕ) (c : Coordinate) :
    readout v N (r+1) c=
      Matrix.vecMul (Born23Color811.colorMatrixAt v (v^r*N) c) (orderedProduct v N r) := by
  unfold readout
  rw [product_succ]
  rfl

theorem actual_readout (v : K) [Ore.QGeneric v] (n r : ℕ) (c : Coordinate) :
    Born23State811.source v (n+r) c=
      dotProduct (readout v (v^n) r c) (Born23State811.source v n) := by
  rw [actual_transport v n r,← product_eq_transport]
  rfl

def targetRow (v N : K) (order : ℕ) (a : Fin (order+1) → K) (c : Coordinate) :
    Coordinate → K := ∑ r, a r • readout v N r.val c

/-- Exact reduction of an operator target to the actual finite source at n.
This equality does not claim that either side is zero. -/
theorem actual_target_terms (v : K) [Ore.QGeneric v] (n order : ℕ)
    (a : Fin (order+1) → K) (c : Coordinate) :
    (∑ r : Fin (order+1), a r * Born23State811.source v (n+r.val) c)=
      dotProduct (targetRow v (v^n) order a c) (Born23State811.source v n) := by
  simp only [targetRow,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [actual_readout v n r.val c]

#print axioms actual_transport
#print axioms product_succ
#print axioms product_eq_transport
#print axioms readout_succ
#print axioms actual_readout
#print axioms actual_target_terms
end
end JonesRec.Holonomic.Born23ColorTarget811
