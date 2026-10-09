import JonesRec.Character.RegularSpecialization
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Lifting a cyclic basis at q=1

The finite-free case of basis lifting over a local ring is proved by the
determinant criterion. A reduced basis has nonzero determinant, so its
lift has unit determinant and is a basis over the local ring. This is the
precise Nakayama step; no particular knot or Jones module is assumed.
-/
namespace JonesRec.Character.BoundaryOrder
open Module Matrix
noncomputable section
variable {R : Type*} [CommRing R] [IsLocalRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unit_det_of_residue_basis (P : Matrix ι ι R)
    (hP : (P.map (IsLocalRing.residue R)).det ≠ 0) : IsUnit P.det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [(IsLocalRing.residue R).map_det]
  exact hP

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- The columns of the lifted coordinate matrix form an actual local basis. -/
def liftedBasis (b : Basis ι R V) (P : Matrix ι ι R)
    (hP : (P.map (IsLocalRing.residue R)).det ≠ 0) : Basis ι R V :=
  b.map (P.toLinearEquiv b (unit_det_of_residue_basis P hP))

theorem liftedBasis_apply (b : Basis ι R V) (P : Matrix ι ι R)
    (hP : (P.map (IsLocalRing.residue R)).det ≠ 0) (i : ι) :
    liftedBasis b P hP i = ∑ j, P j i • b j := by
  simp [liftedBasis, Matrix.toLinearEquiv_apply, Matrix.toLin_apply, Finsupp.single_eq_pi_single]

/-- A chosen orbit family lifts to a basis whenever its reduced coordinate
matrix is a basis. In applications `v i = L^i • 1`, for `i < deg g`. -/
def liftOrbitBasis (b : Basis ι R V) (v : ι → V)
    (hv : (Matrix.map (fun j i => b.repr (v i) j : Matrix ι ι R)
      (IsLocalRing.residue R)).det ≠ 0) : Basis ι R V :=
  liftedBasis b (fun j i => b.repr (v i) j) hv

theorem liftOrbitBasis_apply (b : Basis ι R V) (v : ι → V)
    (hv : (Matrix.map (fun j i => b.repr (v i) j : Matrix ι ι R)
      (IsLocalRing.residue R)).det ≠ 0) (i : ι) :
    liftOrbitBasis b v hv i = v i := by
  rw [liftOrbitBasis, liftedBasis_apply]
  exact b.sum_repr (v i)

/-- Once lifted, the same orbit family is a basis over the generic field. -/
theorem generic_orbit_basis {F : Type*} [CommRing F] [Algebra R F]
    (b : Basis ι R V) (v : ι → V)
    (hv : (Matrix.map (fun j i => b.repr (v i) j : Matrix ι ι R)
      (IsLocalRing.residue R)).det ≠ 0) (i : ι) :
    (liftOrbitBasis b v hv).baseChange F i =
      TensorProduct.tmul R (1 : F) (v i) := by
  rw [Basis.baseChange_apply, liftOrbitBasis_apply]

end
end JonesRec.Character.BoundaryOrder
#print axioms JonesRec.Character.BoundaryOrder.liftOrbitBasis
#print axioms JonesRec.Character.BoundaryOrder.generic_orbit_basis
