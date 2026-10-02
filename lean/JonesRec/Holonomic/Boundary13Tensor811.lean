import JonesRec.Holonomic.Boundary13State811
import JonesRec.Holonomic.TensorQuotientLift

/-! Factorizations of the actual physical channel matrices before any quotient.
The incident pair is (positive leaf, negative middle); the spectator pair is
(positive middle, negative leaf). -/
namespace JonesRec.Holonomic.Boundary13Tensor811
noncomputable section
open scoped Kronecker
open ChannelLocalRational811
variable {K : Type*} [Field K]
abbrev Pair := Fin 2 × Fin 2

def coordinate (p : Pair × Pair) : Boundary13State811.Coordinate :=
  ![p.1.1,p.1.2,p.2.1,p.2.2]

theorem tensor_four (A B C D : Matrix (Fin 2) (Fin 2) K) :
    (ChannelTensorState.tensorMatrix ![A,B,C,D]).submatrix coordinate coordinate =
      (A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D) := by
  ext c d
  simp [ChannelTensorState.tensorMatrix,coordinate,Fin.prod_univ_succ,
    Matrix.kroneckerMap,mul_assoc]

def incidentK1 (v N V1 V2 : K) : Matrix Pair Pair K :=
  WeightedChannelRational811.indexRatio v N V1 •
    (leafKExpanded true v N V1 ⊗ₖ nodeKExpanded false v N V1 V2)

def incidentK2 (v N V1 V2 : K) : Matrix Pair Pair K :=
  WeightedChannelRational811.indexRatio v N V2 •
    ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ nodeKExpanded false v N V2 V1)

def tailK2 (v N V2 V3 : K) : Matrix Pair Pair K :=
  nodeKExpanded true v N V2 V3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K)

def incidentN (v N V1 V2 : K) : Matrix Pair Pair K :=
  leafNExpanded true v N V1 ⊗ₖ nodeNExpanded false v N V1 V2

def tailN (v N V2 V3 : K) : Matrix Pair Pair K :=
  nodeNExpanded true v N V2 V3 ⊗ₖ leafNExpanded false v N V3

theorem matrixK1_factor (v N V1 V2 V3 : K) :
    (WeightedChannelRational811.matrixK1 v N V1 V2 V3).submatrix coordinate coordinate =
      incidentK1 v N V1 V2 ⊗ₖ (1 : Matrix Pair Pair K) := by
  have ht := tensor_four (leafKExpanded true v N V1)
    (nodeKExpanded false v N V1 V2) (1 : Matrix (Fin 2) (Fin 2) K) 1
  rw [Matrix.one_kronecker_one] at ht
  ext c d
  have hc := congrFun (congrFun ht c) d
  change WeightedChannelRational811.indexRatio v N V1 *
    ChannelTensorState.tensorMatrix ![leafKExpanded true v N V1,
      nodeKExpanded false v N V1 V2,1,1] (coordinate c) (coordinate d) = _
  simp only [Matrix.submatrix_apply] at hc
  rw [hc]
  simp [incidentK1,Matrix.kroneckerMap,mul_assoc]

theorem matrixK2_factor (v N V1 V2 V3 : K) :
    (WeightedChannelRational811.matrixK2 v N V1 V2 V3).submatrix coordinate coordinate =
      incidentK2 v N V1 V2 ⊗ₖ tailK2 v N V2 V3 := by
  ext c d
  simp [WeightedChannelRational811.matrixK2,incidentK2,tailK2,
    ChannelTensorState.tensorMatrix,coordinate,Fin.prod_univ_succ,
    Matrix.kroneckerMap,mul_assoc]

theorem matrixN_factor (v N V1 V2 V3 : K) :
    (WeightedChannelRational811.matrixN v N V1 V2 V3).submatrix coordinate coordinate =
      WeightedChannelRational811.colorRatio v N V1 V2 V3 •
        (incidentN v N V1 V2 ⊗ₖ tailN v N V2 V3) := by
  ext c d
  simp [WeightedChannelRational811.matrixN,incidentN,tailN,
    ChannelTensorState.tensorMatrix,coordinate,Fin.prod_univ_succ,
    Matrix.kroneckerMap,mul_assoc]

/-- The serialization's coordinate map uses precisely this incident/tail order. -/
theorem basis_coordinate (i : Fin 13) (t : Fin 4) :
    Boundary13State811.coordinate i t =
      coordinate (Boundary13State811.incident i,Boundary13State811.tailBits t) := rfl

theorem coordinate_injective : Function.Injective coordinate := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [coordinate,Matrix.cons_val_zero,Matrix.cons_val_one] at h0 h1 h2 h3
  exact Prod.ext (Prod.ext h0 h1) (Prod.ext h2 h3)

def basis (v N X : K) : Matrix (Fin 13) Pair K := fun i p =>
  if p = Boundary13State811.incident i then Boundary13State811.shape v N X i else 0

/-- The literal sparse physical basis is the Kronecker basis, including tail order. -/
theorem physicalBasis_factor (v N X : K) (i : Fin 13) (t : Fin 4) (p : Pair × Pair) :
    Boundary13State811.physicalBasis v N X (i,t) (coordinate p) =
      (basis v N X ⊗ₖ (1 : Matrix Pair Pair K))
        (i,Boundary13State811.tailBits t) p := by
  rcases p with ⟨p,q⟩
  simp only [Boundary13State811.physicalBasis,basis_coordinate,
    coordinate_injective.eq_iff,Prod.mk.injEq,basis,Matrix.kroneckerMap,
    Matrix.of_apply,Matrix.one_apply]
  by_cases h1 : p = Boundary13State811.incident i
  · by_cases h2 : Boundary13State811.tailBits t = q
    · simp [h1,h2]
    · simp [h1,h2,Ne.symm h2]
  · simp [h1]

/-- Move precisely the producer's incident gauge into its local color matrix.
The nonzero premise is retained because dividing out a zero gauge is invalid. -/
theorem matrixN_gauged (v N V1 V2 V3 g : K) (hg : g ≠ 0) :
    (WeightedChannelRational811.matrixN v N V1 V2 V3).submatrix coordinate coordinate =
      (WeightedChannelRational811.colorRatio v N V1 V2 V3 / g) •
        ((g • incidentN v N V1 V2) ⊗ₖ tailN v N V2 V3) := by
  rw [matrixN_factor]
  ext c d
  simp only [Matrix.kroneckerMap,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [hg]


theorem actual_matrixK1_factor (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h : k1 < n) :
    (WeightedChannelState811.matrixK1 v n k1 k2 k3).submatrix coordinate coordinate =
      incidentK1 v (v^n) (v^k1) (v^k2) ⊗ₖ (1 : Matrix Pair Pair K) := by
  rw [WeightedChannelRational811.matrixK1_at v n k1 k2 k3 h,matrixK1_factor]

theorem actual_matrixK2_factor (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h : k2 < n) :
    (WeightedChannelState811.matrixK2 v n k1 k2 k3).submatrix coordinate coordinate =
      incidentK2 v (v^n) (v^k1) (v^k2) ⊗ₖ tailK2 v (v^n) (v^k2) (v^k3) := by
  rw [WeightedChannelRational811.matrixK2_at v n k1 k2 k3 h,matrixK2_factor]

theorem actual_matrixN_factor (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (WeightedChannelState811.matrixN v n k1 k2 k3).submatrix coordinate coordinate =
      WeightedChannelRational811.colorRatio v (v^n) (v^k1) (v^k2) (v^k3) •
        (incidentN v (v^n) (v^k1) (v^k2) ⊗ₖ tailN v (v^n) (v^k2) (v^k3)) := by
  rw [WeightedChannelRational811.matrixN_at v n k1 k2 k3 h1 h2 h3,matrixN_factor]

#print axioms physicalBasis_factor
#print axioms actual_matrixK1_factor
#print axioms actual_matrixK2_factor
#print axioms actual_matrixN_factor
#print axioms matrixN_gauged
end
end JonesRec.Holonomic.Boundary13Tensor811
