import JonesRec.Holonomic.ThirdEndpointSource811
import JonesRec.Holonomic.ThirdEndpointRational811

/-! Literal characteristic-zero endpoint matrix applied to the actual source.
The matrix is the original sparse44-by11 bridge; finite second-index boxes
and both actual remaining-index faces are retained. -/
namespace JonesRec.Holonomic.ThirdEndpointBinding811
open QSeries ThirdEndpointSource811 ThirdEndpointRational811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def rowCoordinates (r : Fin 44) : Fin 11 × Fin 4 := finProdFinEquiv.symm r

def originalEndpointMatrix (v N X2 : K) : Matrix (Fin 44) (Fin 11) K :=
  fun r j => if j=(rowCoordinates r).1 then
    tailFraction v N X2 (rowCoordinates r).2 else 0

theorem original_endpoint_at (v : K) [Ore.QGeneric v] (n k2 : ℕ) :
    serializedEndpointMatrix v n k2=originalEndpointMatrix v (v^n) ((v^k2)^2) := by
  ext r j
  simp only [serializedEndpointMatrix,endpointMatrix,originalEndpointMatrix,rowCoordinates,original_tail_at]

theorem actual_source_at (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2 ≤ n) :
    serializedSource44 v n k2 n=
      (originalEndpointMatrix v (v^n) ((v^k2)^2)).mulVec (born3Source v n k2) := by
  rw [← original_endpoint_at]
  exact actual_serialized_source v n k2 h2

theorem original_endpoint_guards (v : K) [Ore.QGeneric v] (n k2 : ℕ) (r : Fin 44) :
    tailDenominator v (v^n) ((v^k2)^2) (rowCoordinates r).2 ≠ 0 :=
  tail_denominators_ne v (v^n) ((v^k2)^2) (regular_at v n k2) _

theorem actual_lower_at {m : ℕ} (v : K) [Ore.QGeneric v] (n : ℕ)
    (A : Matrix (Fin m) (Fin 44) K) :
    A.mulVec (serializedSource44 v n 0 n)=
      (A*originalEndpointMatrix v (v^n) 1).mulVec (born3Source v n 0) := by
  rw [actual_source_at v n 0 (by omega)]
  simp only [pow_zero,one_pow,Matrix.mulVec_mulVec]

theorem actual_terminal_at {m : ℕ} (v : K) [Ore.QGeneric v] (n : ℕ)
    (A : Matrix (Fin m) (Fin 44) K) :
    A.mulVec (serializedSource44 v n n n)=
      (A*originalEndpointMatrix v (v^n) ((v^n)^2)).mulVec (born3Source v n n) := by
  rw [actual_source_at v n n le_rfl,Matrix.mulVec_mulVec]

theorem finite_actual_endpoint {m : ℕ} (v : K) [Ore.QGeneric v] (n : ℕ)
    (A : ℕ → Matrix (Fin m) (Fin 44) K) :
    (∑ k2 ∈ Finset.range (n+1), (A k2).mulVec (serializedSource44 v n k2 n))=
      ∑ k2 ∈ Finset.range (n+1),
        (A k2*originalEndpointMatrix v (v^n) ((v^k2)^2)).mulVec (born3Source v n k2) := by
  rw [finite_endpoint]
  simp only [original_endpoint_at]

/-- Original retained lower32 rows: all four tails of these eight groups. -/
def originalLowerGroups : Fin 8 → Fin 11 := ![0,1,2,4,5,6,7,10]
def originalLowerRow (r : Fin 32) : Fin 44 :=
  let it : Fin 8 × Fin 4 := finProdFinEquiv.symm r
  finProdFinEquiv (originalLowerGroups it.1,it.2)

/-- Original retained terminal12 rows: tails0 and1 of these six groups. -/
def originalTerminalGroups : Fin 6 → Fin 11 := ![1,2,5,6,7,10]
def originalTerminalRow (r : Fin 12) : Fin 44 :=
  let it : Fin 6 × Fin 2 := finProdFinEquiv.symm r
  finProdFinEquiv (originalTerminalGroups it.1,Fin.castAdd 2 it.2)

def actualLower32 (v : K) (n : ℕ) (r : Fin 32) : K :=
  serializedSource44 v n 0 n (originalLowerRow r)
def actualTerminal12 (v : K) (n : ℕ) (r : Fin 12) : K :=
  serializedSource44 v n n n (originalTerminalRow r)
def originalLowerMatrix (v N : K) : Matrix (Fin 32) (Fin 11) K :=
  fun r j => originalEndpointMatrix v N 1 (originalLowerRow r) j
def originalTerminalMatrix (v N : K) : Matrix (Fin 12) (Fin 11) K :=
  fun r j => originalEndpointMatrix v N (N^2) (originalTerminalRow r) j

theorem actual_lower32 (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualLower32 v n=(originalLowerMatrix v (v^n)).mulVec (born3Source v n 0) := by
  funext r
  have h := congrFun (actual_source_at v n 0 (by omega)) (originalLowerRow r)
  simpa only [pow_zero,one_pow,actualLower32,originalLowerMatrix,Matrix.mulVec] using h

theorem actual_terminal12 (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualTerminal12 v n=(originalTerminalMatrix v (v^n)).mulVec (born3Source v n n) := by
  funext r
  exact congrFun (actual_source_at v n n le_rfl) (originalTerminalRow r)

#print axioms original_endpoint_at
#print axioms actual_source_at
#print axioms original_endpoint_guards
#print axioms actual_lower_at
#print axioms actual_terminal_at
#print axioms finite_actual_endpoint
#print axioms actual_lower32
#print axioms actual_terminal12
end
end JonesRec.Holonomic.ThirdEndpointBinding811
