import JonesRec.Holonomic.ThirdSourceTensorMomentFractions811

/-! Exact scalar assembly for all four actual moment classes. Substituting each
coordinate basis value produces the upper-node source rows; only the small
residue and missing-column certificate families remain to be reflected. -/
namespace JonesRec.Holonomic.ThirdSourceTensorMomentAssembly811
open ThirdSourceMoments811 ThirdSourceTensorMomentFractions811
noncomputable section
variable {K : Type*} [Field K]

theorem actual_moment_assembly (v N Y a₀ a₁ b₀ b₁ x z : K)
    (h : Regular v N Y) (hY : Y ≠ 0) (s : Fin 4) :
    literalShape v N Y s*((a₀+a₁/Y)*x+(b₀+b₁/Y)*z) =
      ![a₀*x+b₀*z+(a₁*x+b₁*z)/Y,
        (a₀+v^4*N^2*a₁)*literalShape v N Y 1*x+
          (b₀+v^4*N^2*b₁)*literalShape v N Y 1*z-v^4*N^2*(a₁*x+b₁*z)/Y,
        (a₀+v^2*a₁)*literalShape v N Y 2*x+
          (b₀+v^2*b₁)*literalShape v N Y 2*z-v^2*(a₁*x+b₁*z)/Y,
        (a₀+v^2*a₁)*literalShape v N Y 3*x+
          (b₀+v^2*b₁)*literalShape v N Y 3*z-
          v^4*literalShape v N Y 2*(a₁*x+b₁*z)+v^4*(a₁*x+b₁*z)/Y] s := by
  calc
    _ = literalShape v N Y s*(a₀*x+b₀*z)+
        (literalShape v N Y s/Y)*(a₁*x+b₁*z) := by ring
    _ = _ := by
      rw [actual_shape_division v N Y h hY]
      fin_cases s <;> simp [literalShape,literalNumerator,literalDenominator] <;> ring

#print axioms actual_moment_assembly
end
end JonesRec.Holonomic.ThirdSourceTensorMomentAssembly811
