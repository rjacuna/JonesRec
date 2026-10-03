import JonesRec.Holonomic.PhysicalSecondScalarAssembly811
import JonesRec.Holonomic.SecondSourceLower811

/-! Assemble an actual174-coordinate physical color row, preserving the
negative lower flux and combining the canonical upper flux with the genuine
new second face. This does not identify the externally stored row until its
literal coefficient comparisons have been proved. -/
namespace JonesRec.Holonomic.PhysicalCoupledRow174811
open PhysicalSecondScalarAssembly811 ThirdCoupledSource811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def lowerRow32 (v N : K) (f : Fin 44 → K) : Fin 32 → K :=
  -(Matrix.vecMul f (SecondSourceLower811.serializedLowerMatrix v N))

def upperRow12 (v : K) (n k3 : ℕ) (u : Fin 12 → K) : Fin 12 → K :=
  u + PhysicalSecondCreatedRational811.rationalFaceCoefficient v (v^n) ((v^k3)^2) •
    Matrix.vecMul (PhysicalSecondCreated811.serializedTerminalRow16 v n)
      (TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n))

def colorRow174 (v : K) (n k3 : ℕ) (q : Fin 130 → K)
    (f : Fin 44 → K) (u : Fin 12 → K) : Fin 174 → K :=
  Fin.append q (Fin.append (lowerRow32 v (v^n) f) (upperRow12 v n k3 u))

theorem append_dotProduct {m l : ℕ} (a x : Fin m → K) (b y : Fin l → K) :
    dotProduct (Fin.append a b) (Fin.append x y)=dotProduct a x+dotProduct b y := by
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem actual_lower_readout (v : K) [Ore.QGeneric v] (n k3 : ℕ) (f : Fin 44 → K) :
    dotProduct (lowerRow32 v (v^n) f) (actualLowerFamily32 v n k3) =
      -dotProduct f (serializedSource44 v n 0 k3) := by
  rw [SecondSourceLower811.actual_lower_family]
  unfold lowerRow32
  rw [neg_dotProduct,Matrix.dotProduct_mulVec]

theorem upper_readout (v : K) (n k3 : ℕ) (u : Fin 12 → K) :
    dotProduct (upperRow12 v n k3 u) (actualTerminalFamily12 v n k3) =
      dotProduct u (actualTerminalFamily12 v n k3) +
      PhysicalSecondCreatedRational811.rationalFaceCoefficient v (v^n) ((v^k3)^2)*
        dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 v n)
          ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
            (actualTerminalFamily12 v n k3)) := by
  unfold upperRow12
  rw [add_dotProduct,smul_dotProduct,← Matrix.dotProduct_mulVec]
  rfl

theorem actual_row_readout (v : K) [Ore.QGeneric v] (n k3 : ℕ)
    (q : Fin 130 → K) (f : Fin 44 → K) (u : Fin 12 → K) :
    dotProduct (colorRow174 v n k3 q f u) (actualCoupled174 v n k3) =
      dotProduct q (actualQuotient130 v n k3) +
        (dotProduct u (actualTerminalFamily12 v n k3) -
          dotProduct f (serializedSource44 v n 0 k3)) +
      PhysicalSecondCreatedRational811.rationalFaceCoefficient v (v^n) ((v^k3)^2)*
        dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 v n)
          ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
            (actualTerminalFamily12 v n k3)) := by
  unfold colorRow174 actualCoupled174
  rw [append_dotProduct,append_dotProduct,actual_lower_readout,upper_readout]
  abel

/-- Scalar-only interior and terminal certificates yield the genuine physical
color pullback in precisely the retained174-coordinate source layout. -/
theorem actual_color_row (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n)
    (q : Fin 130 → K) (f : ℕ → Fin 44 → K) (u : Fin 12 → K)
    (hi : InteriorCoefficient v n k3 q f) (ht : TerminalCoefficient v n k3 q f u) :
    actualCoupled174 v (n+1) k3 0 =
      dotProduct (colorRow174 v n k3 q (f 0) u) (actualCoupled174 v n k3) := by
  rw [actual_row_readout]
  exact actual_color v hv n k3 h3 q f u hi ht

/-- The actual formal Jones specialization has no algebraic parameter
assumption; the two remaining inputs are explicit scalar certificates. -/
theorem actual_formal_color_row (n k3 : ℕ) (h3 : k3≤n)
    (q : Fin 130 → RatFunc ℚ) (f : ℕ → Fin 44 → RatFunc ℚ) (u : Fin 12 → RatFunc ℚ)
    (hi : InteriorCoefficient formalV n k3 q f) (ht : TerminalCoefficient formalV n k3 q f u) :
    actualCoupled174 formalV (n+1) k3 0 =
      dotProduct (colorRow174 formalV n k3 q (f 0) u) (actualCoupled174 formalV n k3) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_color_row formalV TerminalFirstFormalSource811.parameter_transcendental
    n k3 h3 q f u hi ht

#print axioms actual_formal_color_row
#print axioms append_dotProduct
#print axioms actual_lower_readout
#print axioms upper_readout
#print axioms actual_row_readout
#print axioms actual_color_row
end
end JonesRec.Holonomic.PhysicalCoupledRow174811
