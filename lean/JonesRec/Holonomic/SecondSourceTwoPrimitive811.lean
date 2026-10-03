import JonesRec.Holonomic.SecondSourceAssembly811
import JonesRec.Holonomic.QuotientRangeAssembly

/-! The two common primitive laws on the actual 44-coordinate second-axis
source. Their coefficient weights use the proved actual source matrix.
Matching these weights with serialized rational coefficient leaves is a
separate coefficient-binding obligation; no source-zero premise is supplied.
The strict finite sum keeps both flux faces, also for the empty interior. -/
namespace JonesRec.Holonomic.SecondSourceTwoPrimitive811
open ThirdEndpointSource811 SecondSourceAssembly811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def primitive (kind : Fin 2) (v N Y : K) : K :=
  ![Y-v^2*N^2,1/Y-1/(v^2*N^2)] kind

def actualPrimitive (kind : Fin 2) (v : K) (n k2 : ℕ) : K :=
  primitive kind v (v^n) ((v^k2)^2)

def weightRow (kind : Fin 2) (v : K) (n k2 k3 : ℕ) (r : Fin 44) : Fin 44 → K :=
  actualPrimitive kind v n (k2+1) • (serializedMatrix v n k2 k3 r) -
    Pi.single r (actualPrimitive kind v n k2)

def actualFlux (kind : Fin 2) (v : K) (n k2 k3 : ℕ) (r : Fin 44) : K :=
  actualPrimitive kind v n k2 * serializedSource44 v n k2 k3 r

theorem coefficient_readout (kind : Fin 2) (v : K) (n k2 k3 : ℕ)
    (r : Fin 44) (s : Fin 44 → K) :
    dotProduct (weightRow kind v n k2 k3 r) s =
      actualPrimitive kind v n (k2+1) * (serializedMatrix v n k2 k3).mulVec s r -
        actualPrimitive kind v n k2*s r := by
  simp [weightRow,Matrix.mulVec]

theorem actual_local (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2<n) (r : Fin 44) :
    dotProduct (weightRow kind v n k2 k3 r) (serializedSource44 v n k2 k3)=
      actualFlux kind v n (k2+1) k3 r-actualFlux kind v n k2 k3 r := by
  rw [coefficient_readout]
  rw [← actual_serialized_k2 v n k2 k3 h2]
  rfl

theorem actual_strict_finite (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (r : Fin 44) :
    (∑ k2 ∈ Finset.range n,
      dotProduct (weightRow kind v n k2 k3 r) (serializedSource44 v n k2 k3)) =
        actualFlux kind v n n k3 r-actualFlux kind v n 0 k3 r := by
  calc
    _ = ∑ k2 ∈ Finset.range n,
        (actualFlux kind v n (k2+1) k3 r-actualFlux kind v n k2 k3 r) := by
      apply Finset.sum_congr rfl
      intro k2 hk
      exact actual_local kind v n k2 k3 (Finset.mem_range.mp hk) r
    _ = _ := Finset.sum_range_sub (fun k2 => actualFlux kind v n k2 k3 r) n

#print axioms actual_local
#print axioms actual_strict_finite
end
end JonesRec.Holonomic.SecondSourceTwoPrimitive811
