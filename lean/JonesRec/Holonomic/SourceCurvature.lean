import Mathlib.Data.Matrix.Mul

/-! Compatibility of independently verified source transports supplies actual
source relations. No independence of the coordinates or annihilation premise
is needed. Applications must discharge all four shift-domain conditions. -/
namespace JonesRec.Holonomic.SourceCurvature
open Matrix
variable {K ι κ : Type*} [Ring K] [Fintype ι]

/-- Two paths to the same shifted source force their matrix difference to
annihilate the current source vector. The matrices need not be equal. -/
theorem square_zero (M U UAfterFirst MAfterSecond : Matrix ι ι K)
    (s sFirst sSecond sBoth : ι → K)
    (hfirst : sFirst = M *ᵥ s) (hsecond : sSecond = U *ᵥ s)
    (hfirst_second : sBoth = UAfterFirst *ᵥ sFirst)
    (hsecond_first : sBoth = MAfterSecond *ᵥ sSecond) :
    (UAfterFirst * M - MAfterSecond * U) *ᵥ s = 0 := by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← hfirst, ← hsecond, ← hfirst_second, ← hsecond_first, sub_self]

/-- Every checked linear combination of the curvature rows is an actual
source constraint. This does not claim that these constraints are complete. -/
theorem row_constraints (C : Matrix ι ι K) (L : Matrix κ ι K) (s : ι → K)
    (h : C *ᵥ s = 0) : (L * C) *ᵥ s = 0 := by
  rw [← mulVec_mulVec, h, mulVec_zero]

/-- A checked factorization of a relation matrix transfers the constraint
without assigning arbitrary values to the physical source coordinates. -/
theorem constraints_of_binding (C : Matrix ι ι K) (L R : Matrix κ ι K)
    (s : ι → K) (hsource : C *ᵥ s = 0) (hbinding : R = L * C) :
    R *ᵥ s = 0 := by
  rw [hbinding]
  exact row_constraints C L s hsource

#print axioms square_zero
#print axioms row_constraints
#print axioms constraints_of_binding
end JonesRec.Holonomic.SourceCurvature
