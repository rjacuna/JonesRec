import JonesRec.Holonomic.PhysicalCoupledColorDecomposition811
import JonesRec.Holonomic.SecondSourceAssembly811
import JonesRec.Holonomic.SelectedMomentAssembly

/-! The original physical color pullback reduces to pure local44 and
contracted terminal12 coefficient identities. Actual index shifts, terminal
recovery and genuine new-color face are independently proved from channels.
No source recurrence, source vanishing or Ann assertion is an input. -/
namespace JonesRec.Holonomic.PhysicalSecondScalarAssembly811
open ThirdEndpointSource811 ThirdCoupledSource811 ThirdSourceMoments811
open PhysicalCoupledColorDecomposition811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def momentRow (v N Y : K) (q : Fin 130 → K) : Fin 44 → K :=
  Matrix.vecMul q (selectedMatrix130 v N Y)

def endpointMatrix (v : K) (n k3 : ℕ) : Matrix (Fin 44) (Fin 12) K :=
  TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)

/-- Pure strict-interior coefficient identities in the original44 layout. -/
def InteriorCoefficient (v : K) (n k3 : ℕ) (q : Fin 130 → K)
    (f : ℕ → Fin 44 → K) : Prop :=
  ∀ k < n, originalFirstRow44 v (v^n) ((v^k)^2) ((v^k3)^2) =
    momentRow v (v^n) ((v^k)^2) q +
      Matrix.vecMul (f (k+1)) (SecondSourceAssembly811.serializedMatrix v n k k3) - f k

/-- Pure terminal comparison after contraction to actual retained12. This
never evaluates the singular old index matrix at k=n. -/
def TerminalCoefficient (v : K) (n k3 : ℕ) (q : Fin 130 → K)
    (f : ℕ → Fin 44 → K) (u : Fin 12 → K) : Prop :=
  Matrix.vecMul (originalFirstRow44 v (v^n) ((v^n)^2) ((v^k3)^2))
      (endpointMatrix v n k3) =
    Matrix.vecMul (momentRow v (v^n) ((v^n)^2) q) (endpointMatrix v n k3) +
      u - Matrix.vecMul (f n) (endpointMatrix v n k3)

theorem actual_local (v : K) [Ore.QGeneric v] (n k3 : ℕ)
    (q : Fin 130 → K) (f : ℕ → Fin 44 → K)
    (hc : InteriorCoefficient v n k3 q f) (k : ℕ) (hk : k<n) :
    dotProduct (originalFirstRow44 v (v^n) ((v^k)^2) ((v^k3)^2))
        (serializedSource44 v n k k3) =
      dotProduct (momentRow v (v^n) ((v^k)^2) q) (serializedSource44 v n k k3) +
        (dotProduct (f (k+1)) (serializedSource44 v n (k+1) k3) -
          dotProduct (f k) (serializedSource44 v n k k3)) := by
  rw [hc k hk,sub_dotProduct,add_dotProduct,← Matrix.dotProduct_mulVec,
    ← SecondSourceAssembly811.actual_serialized_k2 v n k k3 hk]
  abel

theorem actual_terminal (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n)
    (q : Fin 130 → K) (f : ℕ → Fin 44 → K) (u : Fin 12 → K)
    (hc : TerminalCoefficient v n k3 q f u) :
    dotProduct (originalFirstRow44 v (v^n) ((v^n)^2) ((v^k3)^2))
        (serializedSource44 v n n k3) =
      dotProduct (momentRow v (v^n) ((v^n)^2) q) (serializedSource44 v n n k3) +
        (dotProduct u (actualTerminalFamily12 v n k3) -
          dotProduct (f n) (serializedSource44 v n n k3)) := by
  simp_rw [TerminalOriginalBinding811.actual_original_terminal v hv n k3 h3,
    Matrix.dotProduct_mulVec]
  change dotProduct _ (actualTerminalFamily12 v n k3) = _
  dsimp only [TerminalCoefficient,endpointMatrix] at hc
  rw [hc,sub_dotProduct,add_dotProduct]
  abel

theorem actual_moment_sum (v : K) (n k3 : ℕ) (q : Fin 130 → K) :
    (∑ k ∈ Finset.range (n+1), dotProduct (momentRow v (v^n) ((v^k)^2) q)
      (serializedSource44 v n k k3)) = dotProduct q (actualQuotient130 v n k3) := by
  simp only [momentRow,← Matrix.dotProduct_mulVec,actualQuotient130,dotProduct_sum]

theorem actual_old_box (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n)
    (q : Fin 130 → K) (f : ℕ → Fin 44 → K) (u : Fin 12 → K)
    (hi : InteriorCoefficient v n k3 q f) (ht : TerminalCoefficient v n k3 q f u) :
    (∑ k ∈ Finset.range (n+1), dotProduct
      (originalFirstRow44 v (v^n) ((v^k)^2) ((v^k3)^2)) (serializedSource44 v n k k3)) =
      dotProduct q (actualQuotient130 v n k3) +
        (dotProduct u (actualTerminalFamily12 v n k3) -
          dotProduct (f 0) (serializedSource44 v n 0 k3)) := by
  have h := SelectedMomentAssembly.contracted_terminal (AddMonoidHom.id K)
    (fun k => dotProduct (momentRow v (v^n) ((v^k)^2) q) (serializedSource44 v n k k3))
    (fun k => dotProduct (originalFirstRow44 v (v^n) ((v^k)^2) ((v^k3)^2))
      (serializedSource44 v n k k3))
    (fun k => dotProduct (f k) (serializedSource44 v n k k3))
    (dotProduct u (actualTerminalFamily12 v n k3)) n
    (actual_local v n k3 q f hi) (actual_terminal v hv n k3 h3 q f u ht)
  simpa only [AddMonoidHom.id_apply,actual_moment_sum] using h

/-- Actual complete physical color law from scalar-only certificate checks.
The independently derived new second face is retained after both flux faces. -/
theorem actual_color (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n)
    (q : Fin 130 → K) (f : ℕ → Fin 44 → K) (u : Fin 12 → K)
    (hi : InteriorCoefficient v n k3 q f) (ht : TerminalCoefficient v n k3 q f u) :
    actualCoupled174 v (n+1) k3 0 =
      dotProduct q (actualQuotient130 v n k3) +
        (dotProduct u (actualTerminalFamily12 v n k3) -
          dotProduct (f 0) (serializedSource44 v n 0 k3)) +
      PhysicalSecondCreatedRational811.rationalFaceCoefficient v (v^n) ((v^k3)^2)*
        dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 v n)
          ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
            (actualTerminalFamily12 v n k3)) := by
  rw [actual_serialized_color_terminal12 v hv n k3 h3,
    actual_old_box v hv n k3 h3 q f u hi ht]

abbrev formalV : RatFunc ℚ := TerminalFirstFormalSource811.v

/-- At the actual Jones parameter, only scalar certificate comparisons and
the real finite-box bound remain. Genericity and transcendence are proved. -/
theorem actual_formal_color (n k3 : ℕ) (h3 : k3≤n)
    (q : Fin 130 → RatFunc ℚ) (f : ℕ → Fin 44 → RatFunc ℚ)
    (u : Fin 12 → RatFunc ℚ)
    (hi : InteriorCoefficient formalV n k3 q f)
    (ht : TerminalCoefficient formalV n k3 q f u) :
    actualCoupled174 formalV (n+1) k3 0 =
      dotProduct q (actualQuotient130 formalV n k3) +
        (dotProduct u (actualTerminalFamily12 formalV n k3) -
          dotProduct (f 0) (serializedSource44 formalV n 0 k3)) +
      PhysicalSecondCreatedRational811.rationalFaceCoefficient formalV (formalV^n) ((formalV^k3)^2)*
        dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 formalV n)
          ((TerminalFirstRecovery811.recoveryMatrix16x12 formalV (formalV^n)).mulVec
            (actualTerminalFamily12 formalV n k3)) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_color formalV TerminalFirstFormalSource811.parameter_transcendental
    n k3 h3 q f u hi ht

#print axioms actual_formal_color
#print axioms actual_local
#print axioms actual_terminal
#print axioms actual_moment_sum
#print axioms actual_old_box
#print axioms actual_color
end
end JonesRec.Holonomic.PhysicalSecondScalarAssembly811
