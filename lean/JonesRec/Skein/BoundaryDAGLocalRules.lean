import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic

/-! Four noncommutative local substitution maps for the boundary word DAG.
This is only algebraic assembly. Its premises are intended to be discharged
by the actual restricted TL conjugacy, naturality and half-twist theorems.
No vacuum relation or candidate annihilation relation is imposed. -/
namespace JonesRec.Skein
universe u v
variable {K : Type u} [Field K] {R : Type v} [Ring R] [Algebra K R]

theorem boundary_inverse_first_formula (C : R ≃ₐ[K] R) (X Y : R)
    (v m : K) (hv : v ≠ 0) (hX : C X = X)
    (hhalf : C (C Y) = v⁻¹ • (X * C Y) - (v⁻¹ ^ 2) • Y -
      (2 * v⁻¹ * m ^ 2) • (1 : R)) :
    C.symm Y = v • (X * Y) - (v ^ 2) • C Y - (2 * v * m ^ 2) • (1 : R) := by
  have hXi : C.symm X = X := by
    calc C.symm X = C.symm (C X) := congrArg C.symm hX.symm
         _ = X := C.symm_apply_apply X
  have h := congrArg C.symm hhalf
  simp only [map_sub, map_smul, map_mul, map_one, C.symm_apply_apply, hXi] at h
  have hs : v ^ 2 • C Y = v • (X * Y) - C.symm Y - (2 * v * m ^ 2) • (1 : R) := by
    calc
      _ = v ^ 2 • (v⁻¹ • (X * Y) - (v⁻¹ ^ 2) • C.symm Y -
          (2 * v⁻¹ * m ^ 2) • (1 : R)) := congrArg (fun z => v ^ 2 • z) h
      _ = _ := by
        simp only [smul_sub, smul_smul]
        match_scalars <;> field_simp [hv] <;> ring
  rw [hs]
  module

/-- The exact four local maps, with the same quantum stacking order as
the compact producer. In particular the final inverse rule uses Z*Y. -/
theorem boundary_dag_local_rules (C₁ C₂ : R ≃ₐ[K] R) (X Y : R)
    (v m : K) (hv : v ≠ 0) (hX : C₁ X = X) (hY : C₂ Y = Y)
    (hmix : C₁ Y = C₂.symm X) (hmi : C₁.symm Y = C₂ X)
    (hhalf : C₁ (C₁ Y) = v⁻¹ • (X * C₁ Y) - (v⁻¹ ^ 2) • Y -
      (2 * v⁻¹ * m ^ 2) • (1 : R)) :
    let Z := C₁ Y
    (C₁ X = X ∧ C₁ Y = Z ∧
      C₁ Z = v⁻¹ • (X * Z) - (v⁻¹ ^ 2) • Y - (2 * v⁻¹ * m ^ 2) • (1 : R)) ∧
    (C₁.symm X = X ∧
      C₁.symm Y = v • (X * Y) - (v ^ 2) • Z - (2 * v * m ^ 2) • (1 : R) ∧
      C₁.symm Z = Y) ∧
    (C₂ X = v • (X * Y) - (v ^ 2) • Z - (2 * v * m ^ 2) • (1 : R) ∧
      C₂ Y = Y ∧ C₂ Z = X) ∧
    (C₂.symm X = Z ∧ C₂.symm Y = Y ∧
      C₂.symm Z = v⁻¹ • (Z * Y) - (v⁻¹ ^ 2) • X -
        (2 * v⁻¹ * m ^ 2) • (1 : R)) := by
  dsimp only
  have hXi : C₁.symm X = X := by
    calc C₁.symm X = C₁.symm (C₁ X) := congrArg C₁.symm hX.symm
         _ = X := C₁.symm_apply_apply X
  have hYi : C₂.symm Y = Y := by
    calc C₂.symm Y = C₂.symm (C₂ Y) := congrArg C₂.symm hY.symm
         _ = Y := C₂.symm_apply_apply Y
  have hi := boundary_inverse_first_formula C₁ X Y v m hv hX hhalf
  have h₂ : C₂ X = v • (X * Y) - (v ^ 2) • C₁ Y - (2 * v * m ^ 2) • (1 : R) :=
    hmi ▸ hi
  have hz : C₂ (C₁ Y) = X := by rw [hmix, C₂.apply_symm_apply]
  have hzInv : C₂.symm (C₁ Y) = v⁻¹ • (C₁ Y * Y) - (v⁻¹ ^ 2) • X -
      (2 * v⁻¹ * m ^ 2) • (1 : R) := by
    have h := congrArg C₂.symm h₂
    simp only [map_sub, map_smul, map_mul, map_one, C₂.symm_apply_apply,
      ← hmix, hYi] at h
    have hs : (v⁻¹ ^ 2) • X = v⁻¹ • (C₁ Y * Y) - C₂.symm (C₁ Y) -
        (2 * v⁻¹ * m ^ 2) • (1 : R) := by
      calc
        _ = (v⁻¹ ^ 2) • (v • (C₁ Y * Y) - (v ^ 2) • C₂.symm (C₁ Y) -
            (2 * v * m ^ 2) • (1 : R)) := congrArg (fun z => (v⁻¹ ^ 2) • z) h
        _ = _ := by
          simp only [smul_sub, smul_smul]
          match_scalars <;> field_simp [hv] <;> ring
    rw [hs]
    module
  exact ⟨⟨hX, rfl, hhalf⟩, ⟨hXi, hi, C₁.symm_apply_apply Y⟩,
    ⟨h₂, hY, hz⟩, ⟨hmix.symm, hYi, hzInv⟩⟩

#print axioms boundary_dag_local_rules
end JonesRec.Skein
