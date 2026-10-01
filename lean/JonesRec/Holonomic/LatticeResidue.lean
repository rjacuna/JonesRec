import JonesRec.Holonomic.AffineResidue
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact finite residue decomposition of integer-lattice sources. -/
namespace JonesRec.Holonomic

def latticeResidueEquiv (r s : ℕ) [NeZero s] :
    Index r ≃ (Fin r → Fin s) × Index r :=
  (Equiv.piCongrRight fun _ : Fin r => Int.divModEquiv s).trans
    ((Equiv.arrowProdEquivProdArrow (Fin r) (fun _ => ℤ) (fun _ => Fin s)).trans
      (Equiv.prodComm _ _))

theorem latticeResidueEquiv_symm (r s : ℕ) [NeZero s]
    (ρ : Fin r → Fin s) (n : Index r) :
    (latticeResidueEquiv r s).symm (ρ,n) =
      AffineIndex.residuePoint (s : ℤ) (fun i => (ρ i : ℤ)) n := by
  funext i
  simp [latticeResidueEquiv, AffineIndex.residuePoint, mul_comm, add_comm]

/-- Partition a finite-support source into s^r residue classes. Each class
is still an integer lattice of the same dimension. -/
theorem finsum_lattice_residues {K : Type*} [AddCommMonoid K]
    (r s : ℕ) [NeZero s] (f : Index r → K)
    (hf : Function.HasFiniteSupport f) :
    (∑ᶠ n, f n) = ∑ ρ : Fin r → Fin s, ∑ᶠ n : Index r,
      f (AffineIndex.residuePoint (s : ℤ) (fun i => (ρ i : ℤ)) n) := by
  classical
  rw [← finsum_comp_equiv (latticeResidueEquiv r s).symm]
  rw [finsum_curry _ (hf.fun_comp_of_injective (latticeResidueEquiv r s).symm.injective)]
  rw [finsum_eq_sum_of_fintype]
  simp only [latticeResidueEquiv_symm]

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.finsum_lattice_residues
