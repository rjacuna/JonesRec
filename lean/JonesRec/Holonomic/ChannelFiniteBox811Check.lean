import JonesRec.Holonomic.ChannelFiniteBox811

namespace JonesRec.Holonomic.ChannelFiniteBox811Check
open ChannelFiniteBox811

def affineFlux (i _j _k : ℕ) : ℤ := i+2

/-- Both upper and lower faces matter: 16−8=8, not zero. -/
theorem affine_faces_nonzero :
    faces 2 affineFlux (fun _ _ _ => 0) (fun _ _ _ => 0) = 8 := by
  norm_num [faces, affineFlux, Finset.sum_range_succ]

theorem affine_divergence_nonzero :
    boxSum 2 (fun i j k => affineFlux (i+1) j k-affineFlux i j k) = 8 := by
  norm_num [boxSum, affineFlux, Finset.sum_range_succ]

/-- A finitely supported flux can have a nonzero Nat lower-boundary term. -/
def lowerFlux (i j k : ℕ) : ℤ := if i=0 ∧ j=0 ∧ k=0 then 1 else 0

theorem lower_boundary_survives :
    faces 2 lowerFlux (fun _ _ _ => 0) (fun _ _ _ => 0) = -1 := by
  norm_num [faces, lowerFlux, Finset.sum_range_succ]

theorem lowerFlux_finiteSupport : Function.HasFiniteSupport (fun p : ℕ × ℕ × ℕ =>
    lowerFlux p.1 p.2.1 p.2.2) := by
  apply (Set.finite_singleton (0,0,0)).subset
  intro p hp
  simp only [Function.mem_support] at hp
  simp only [Set.mem_singleton_iff]
  by_contra h
  apply hp
  simp only [lowerFlux]
  split_ifs with hz
  · exact (h (by rcases p with ⟨i,j,k⟩; simp_all)).elim
  · rfl

/-- Discarding a newly exposed shell would discard seven genuine terms. -/
theorem shell_survives : shell 1 2 (fun _ _ _ => (1 : ℤ)) = 7 := by
  norm_num [shell, Finset.sum_range_succ, Finset.sum_Ico_succ_top]

end JonesRec.Holonomic.ChannelFiniteBox811Check
