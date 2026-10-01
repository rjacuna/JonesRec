import Mathlib

/-! A coefficient-space dimension argument must produce a relation with a
nonzero output part, not merely a nonzero certificate-only relation. The
theorems here prove that distinction directly by rank-nullity. -/
namespace JonesRec.Holonomic

variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- If the space of relations is larger than the space of certificate-only
vectors, some exact relation has nonzero output projection. -/
theorem exists_kernel_nonzero_projection
    (equations : V →ₗ[K] W) (output : V →ₗ[K] U)
    (h : Module.finrank K (LinearMap.range equations) +
      Module.finrank K (LinearMap.ker output) < Module.finrank K V) :
    ∃ v, equations v = 0 ∧ output v ≠ 0 := by
  by_contra hn
  have hle : LinearMap.ker equations ≤ LinearMap.ker output := by
    intro v hv
    change output v = 0
    by_contra ho
    exact hn ⟨v, hv, ho⟩
  have hd := Submodule.finrank_mono hle
  have he := equations.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional K V] in
/-- The exact obstruction: failure of nonzero output projection means every
equation-kernel vector lies in the output kernel. -/
theorem no_output_relation_iff
    (equations : V →ₗ[K] W) (output : V →ₗ[K] U) :
    (¬ ∃ v, equations v = 0 ∧ output v ≠ 0) ↔
      LinearMap.ker equations ≤ LinearMap.ker output := by
  constructor
  · intro hn v hv
    change output v = 0
    by_contra ho
    exact hn ⟨v, hv, ho⟩
  · intro h ⟨v, hv, ho⟩
    exact ho (h hv)

end JonesRec.Holonomic
