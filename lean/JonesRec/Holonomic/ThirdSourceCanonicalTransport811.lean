import JonesRec.Holonomic.ThirdSourceCanonicalFlux811
import JonesRec.Holonomic.ThirdSourceFiniteTransport811

/-! Finite assembly for a coefficient certificate in the canonical primitive
span. The sole premise is a pointwise matrix coefficient equality on the
closed inner box. Actual source transport and both finite faces are derived.
The serialized coefficient gate must discharge that premise separately. -/
namespace JonesRec.Holonomic.ThirdSourceCanonicalTransport811
open ThirdEndpointSource811 ThirdSourceMoments811 ThirdCoupledSource811
open ThirdSourceOriginalConnection811 ThirdSourceCanonicalFlux811
open ThirdSourceFiniteTransport811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def weightMatrix (v N Y Z : K) (A B : Matrix (Fin 130) (Fin 44) K) :
    Matrix (Fin 130) (Fin 44) K := fun r => combinedWeight v N Y Z (A r) (B r)
def upperMatrix (v N Z : K) (A B : Matrix (Fin 130) (Fin 44) K) :
    Matrix (Fin 130) (Fin 44) K := fun r => combinedUpper v N Z (A r) (B r)
def lowerMatrix (v N : K) (A B : Matrix (Fin 130) (Fin 44) K) :
    Matrix (Fin 130) (Fin 44) K := fun r => combinedLower v N (A r) (B r)

theorem actual_quotient_shift (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3<n)
    (T : Matrix (Fin 130) (Fin 130) K) (A B : Matrix (Fin 130) (Fin 44) K)
    (hcoeff : ∀ k2≤n,
      selectedMatrix130 v (v^n) ((v^k2)^2) *
          originalConnection44 v (v^n) ((v^k2)^2) ((v^k3)^2) =
        T * selectedMatrix130 v (v^n) ((v^k2)^2) +
          weightMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) A B) :
    actualQuotient130 v n (k3+1) = T.mulVec (actualQuotient130 v n k3) +
      ((upperMatrix v (v^n) ((v^k3)^2) A B).mulVec
          (serializedSource44 v n n k3) -
        (lowerMatrix v (v^n) A B).mulVec (serializedSource44 v n 0 k3)) := by
  classical
  have hf : (∑ k2 ∈ Finset.range (n+1),
      (weightMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) A B).mulVec
        (serializedSource44 v n k2 k3)) =
      (upperMatrix v (v^n) ((v^k3)^2) A B).mulVec (serializedSource44 v n n k3) -
        (lowerMatrix v (v^n) A B).mulVec (serializedSource44 v n 0 k3) := by
    funext r
    simp only [Finset.sum_apply,Pi.sub_apply]
    exact actual_finite_flux v n k3 (A r) (B r)
  unfold actualQuotient130
  calc
    _ = ∑ k2 ∈ Finset.range (n+1),
        (matrixAddHom T ((selectedMatrix130 v (v^n) ((v^k2)^2)).mulVec
          (serializedSource44 v n k2 k3)) +
        (weightMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) A B).mulVec
          (serializedSource44 v n k2 k3)) := by
      apply Finset.sum_congr rfl
      intro k2 hk
      rw [actual_original_source_k3 v n k2 k3 h3,Matrix.mulVec_mulVec,
        hcoeff k2 (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      simp only [Matrix.add_mulVec,← Matrix.mulVec_mulVec]
      rfl
    _ = _ := by
      rw [Finset.sum_add_distrib,← map_sum,hf]
      rfl

#print axioms actual_quotient_shift
end
end JonesRec.Holonomic.ThirdSourceCanonicalTransport811
