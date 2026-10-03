import JonesRec.Holonomic.ThirdCoupledSource811
import JonesRec.Holonomic.ThirdSourceOriginalConnection811
import JonesRec.Holonomic.SecondSourceAssembly811
import JonesRec.Holonomic.SelectedMomentAssembly

/-! Assembly of a literal third-axis coefficient certificate on the actual
finite second-axis source. Both actual source shifts are established here from
the source presentation. The remaining premises are matrix coefficient
identities, including the already contracted upper coefficient matrix.
They do not assert source vanishing or annihilation. -/
namespace JonesRec.Holonomic.ThirdSourceFiniteTransport811
open ThirdEndpointSource811 ThirdSourceMoments811 ThirdCoupledSource811
open ThirdSourceOriginalConnection811 SecondSourceAssembly811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def matrixAddHom (T : Matrix (Fin 130) (Fin 130) K) :
    (Fin 130 → K) →+ (Fin 130 → K) where
  toFun := T.mulVec
  map_zero' := Matrix.mulVec_zero T
  map_add' := Matrix.mulVec_add T

theorem actual_quotient_shift (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3<n)
    (T : Matrix (Fin 130) (Fin 130) K)
    (F : ℕ → Matrix (Fin 130) (Fin 44) K)
    (U : Matrix (Fin 130) (Fin 44) K)
    (hlocal : ∀ k2<n,
      selectedMatrix130 v (v^n) ((v^k2)^2) *
          originalConnection44 v (v^n) ((v^k2)^2) ((v^k3)^2) =
        T * selectedMatrix130 v (v^n) ((v^k2)^2) +
          (F (k2+1) * serializedMatrix v n k2 k3 - F k2))
    (hterminal : selectedMatrix130 v (v^n) ((v^n)^2) *
          originalConnection44 v (v^n) ((v^n)^2) ((v^k3)^2) =
        T * selectedMatrix130 v (v^n) ((v^n)^2) + (U-F n)) :
    actualQuotient130 v n (k3+1) =
      T.mulVec (actualQuotient130 v n k3) +
        (U.mulVec (serializedSource44 v n n k3) -
          (F 0).mulVec (serializedSource44 v n 0 k3)) := by
  let old := fun k2 =>
    (selectedMatrix130 v (v^n) ((v^k2)^2)).mulVec (serializedSource44 v n k2 k3)
  let next := fun k2 =>
    (selectedMatrix130 v (v^n) ((v^k2)^2)).mulVec (serializedSource44 v n k2 (k3+1))
  let flux := fun k2 => (F k2).mulVec (serializedSource44 v n k2 k3)
  have hl (k2 : ℕ) (h2 : k2<n) :
      next k2=matrixAddHom T (old k2)+(flux (k2+1)-flux k2) := by
    exact SelectedMomentAssembly.local_source
      (selectedMatrix130 v (v^n) ((v^k2)^2))
      (selectedMatrix130 v (v^n) ((v^k2)^2)) (F k2) (F (k2+1))
      (originalConnection44 v (v^n) ((v^k2)^2) ((v^k3)^2))
      (serializedMatrix v n k2 k3) T
      (serializedSource44 v n k2 k3) (serializedSource44 v n k2 (k3+1))
      (serializedSource44 v n (k2+1) k3) (hlocal k2 h2)
      (actual_original_source_k3 v n k2 k3 h3)
      (actual_serialized_k2 v n k2 k3 h2)
  have ht : next n=matrixAddHom T (old n)+
      (U.mulVec (serializedSource44 v n n k3)-flux n) := by
    dsimp [next,old,flux,matrixAddHom]
    rw [actual_original_source_k3 v n n k3 h3,Matrix.mulVec_mulVec,hterminal]
    simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.mulVec_mulVec]
  exact SelectedMomentAssembly.contracted_terminal (matrixAddHom T) old next flux
    (U.mulVec (serializedSource44 v n n k3)) n hl ht

#print axioms actual_quotient_shift
end
end JonesRec.Holonomic.ThirdSourceFiniteTransport811
