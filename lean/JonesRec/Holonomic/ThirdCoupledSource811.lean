import JonesRec.Holonomic.ThirdSourceMoments811

/-! The actual coupled174 source consists of the original selected130
finite moments, its genuine lower32 value and its genuine terminal12 value.
At k3=n all three parts bind to the separate real born3 k2 box. The sparse
selected moment and endpoint matrices remain as unexpanded products. -/
namespace JonesRec.Holonomic.ThirdCoupledSource811
open QSeries ThirdEndpointSource811 ThirdEndpointBinding811 ThirdSourceMoments811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def actualQuotient130 (v : K) (n k3 : ℕ) : Fin 130 → K :=
  ∑ k2 ∈ Finset.range (n+1),
    (selectedMatrix130 v (v^n) ((v^k2)^2)).mulVec (serializedSource44 v n k2 k3)

def actualLowerFamily32 (v : K) (n k3 : ℕ) (r : Fin 32) : K :=
  serializedSource44 v n 0 k3 (originalLowerRow r)
def actualTerminalFamily12 (v : K) (n k3 : ℕ) (r : Fin 12) : K :=
  serializedSource44 v n n k3 (originalTerminalRow r)

/-- Original coupled order: quotient130, negative-lower source32, terminal12.
The lower sign belongs to transport coefficients, not this actual source. -/
def actualCoupled174 (v : K) (n k3 : ℕ) : Fin 174 → K :=
  Fin.append (actualQuotient130 v n k3)
    (Fin.append (actualLowerFamily32 v n k3) (actualTerminalFamily12 v n k3))

def born3QuotientEndpoint130 (v : K) (n : ℕ) : Fin 130 → K :=
  ∑ k2 ∈ Finset.range (n+1),
    (selectedMatrix130 v (v^n) ((v^k2)^2)*
      originalEndpointMatrix v (v^n) ((v^k2)^2)).mulVec (born3Source v n k2)

def born3Endpoint174 (v : K) (n : ℕ) : Fin 174 → K :=
  Fin.append (born3QuotientEndpoint130 v n)
    (Fin.append ((originalLowerMatrix v (v^n)).mulVec (born3Source v n 0))
      ((originalTerminalMatrix v (v^n)).mulVec (born3Source v n n)))

theorem actual_quotient_component (v : K) (n k3 : ℕ) (r : Fin 130) :
    actualQuotient130 v n k3 r=
      ∑ k2 ∈ Finset.range (n+1),
        literalShape v (v^n) ((v^k2)^2) (momentCoordinates r).1*
          serializedSource44 v n k2 k3 (momentCoordinates r).2 := by
  simp only [actualQuotient130,Finset.sum_apply,selected_matrix_mulVec]

theorem actual_quotient_endpoint (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualQuotient130 v n n=born3QuotientEndpoint130 v n := by
  exact finite_actual_endpoint v n (fun k2 => selectedMatrix130 v (v^n) ((v^k2)^2))

theorem actual_lower_endpoint (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualLowerFamily32 v n n=
      (originalLowerMatrix v (v^n)).mulVec (born3Source v n 0) := by
  exact actual_lower32 v n

theorem actual_terminal_endpoint (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualTerminalFamily12 v n n=
      (originalTerminalMatrix v (v^n)).mulVec (born3Source v n n) := by
  exact actual_terminal12 v n

theorem actual_coupled_endpoint (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualCoupled174 v n n=born3Endpoint174 v n := by
  unfold actualCoupled174 born3Endpoint174
  rw [actual_quotient_endpoint v n,actual_lower_endpoint v n,actual_terminal_endpoint v n]

theorem actual_row_endpoint (v : K) [Ore.QGeneric v] (n : ℕ) (a : Fin 174 → K) :
    dotProduct a (actualCoupled174 v n n)=dotProduct a (born3Endpoint174 v n) := by
  rw [actual_coupled_endpoint v n]

theorem actual_projected_endpoint {m : ℕ} (v : K) [Ore.QGeneric v] (n : ℕ)
    (A : Matrix (Fin m) (Fin 174) K) :
    A.mulVec (actualCoupled174 v n n)=A.mulVec (born3Endpoint174 v n) := by
  rw [actual_coupled_endpoint v n]

theorem born3_quotient_component (v : K) (n : ℕ) (r : Fin 130) :
    born3QuotientEndpoint130 v n r=
      ∑ k2 ∈ Finset.range (n+1),
        literalShape v (v^n) ((v^k2)^2) (momentCoordinates r).1*
          (originalEndpointMatrix v (v^n) ((v^k2)^2)).mulVec
            (born3Source v n k2) (momentCoordinates r).2 := by
  simp only [born3QuotientEndpoint130,Finset.sum_apply,← Matrix.mulVec_mulVec,
    selected_matrix_mulVec]

#print axioms actual_quotient_component
#print axioms actual_quotient_endpoint
#print axioms actual_lower_endpoint
#print axioms actual_terminal_endpoint
#print axioms actual_coupled_endpoint
#print axioms actual_row_endpoint
#print axioms actual_projected_endpoint
#print axioms born3_quotient_component
end
end JonesRec.Holonomic.ThirdCoupledSource811
