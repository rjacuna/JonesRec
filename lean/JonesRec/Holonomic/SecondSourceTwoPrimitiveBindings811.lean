import JonesRec.Holonomic.SecondSourceOriginalConnection811
import JonesRec.Holonomic.SecondSourceTwoPrimitive811

/-! Generic coefficient weights specialized to the actual primitive laws.
This is the semantic boundary for replaying the literal common44 export.
The original symbolic matrix is bound to the actual matrix here, rather
than supplied as a source-law premise. -/
namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveBindings811
open ThirdEndpointSource811 SecondSourceTwoPrimitive811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def literalWeight (kind : Fin 2) (v N Y Z : K) (r : Fin 44) : Fin 44 → K :=
  primitive kind v N (v^2*Y) • (SecondSourceOriginalConnection811.originalConnection44 v N Y Z r) -
    Pi.single r (primitive kind v N Y)

theorem actual_weight_at (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2<n) (r : Fin 44) :
    literalWeight kind v (v^n) ((v^k2)^2) ((v^k3)^2) r=
      weightRow kind v n k2 k3 r := by
  have hp : (v^(k2+1))^2=v^2*(v^k2)^2 := by rw [pow_succ]; ring
  simp only [literalWeight,weightRow,actualPrimitive,hp,
    SecondSourceOriginalConnection811.actual_matrix_at v n k2 k3 h2]

theorem actual_literal_local (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2<n) (r : Fin 44) :
    dotProduct (literalWeight kind v (v^n) ((v^k2)^2) ((v^k3)^2) r)
      (serializedSource44 v n k2 k3) =
      actualFlux kind v n (k2+1) k3 r-actualFlux kind v n k2 k3 r := by
  rw [actual_weight_at kind v n k2 k3 h2 r]
  exact actual_local kind v n k2 k3 h2 r

#print axioms actual_weight_at
#print axioms actual_literal_local
end
end JonesRec.Holonomic.SecondSourceTwoPrimitiveBindings811
