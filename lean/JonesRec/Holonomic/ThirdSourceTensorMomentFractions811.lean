import JonesRec.Holonomic.ThirdSourceMoments811

/-! Four scalar identities generate all selected moment-shape divisions.
They retain the actual literal shapes and their QGeneric specialization guards. -/
namespace JonesRec.Holonomic.ThirdSourceTensorMomentFractions811
open ThirdSourceMoments811
noncomputable section
variable {K : Type*} [Field K]

theorem actual_shape_division (v N Y : K) (h : Regular v N Y) (hY : Y ≠ 0)
    (s : Fin 4) :
    literalShape v N Y s/Y =
      ![1/Y,
        -v^4*N^2/Y+v^4*N^2*literalShape v N Y 1,
        -v^2/Y+v^2*literalShape v N Y 2,
        v^4/Y-v^4*literalShape v N Y 2+v^2*literalShape v N Y 3] s := by
  have h3 : v^4*Y^2-2*v^2*Y+1 ≠ 0 := by
    simpa [literalDenominator] using literal_denominators_ne v N Y h 3
  have h3n : 1-v^2*Y*2+v^4*Y^2 ≠ 0 := by
    convert h3 using 1 <;> ring
  fin_cases s <;> simp [literalShape,literalNumerator,literalDenominator]
  all_goals field_simp [hY,h.mixed,h.self,h3,h3n] <;> ring
  all_goals field_simp [h3n] <;> ring

theorem actual_shape_division_at (v : K) [Ore.QGeneric v] (n k : ℕ) (s : Fin 4) :
    literalShape v (v^n) ((v^k)^2) s/((v^k)^2) =
      ![1/((v^k)^2),
        -v^4*(v^n)^2/((v^k)^2)+v^4*(v^n)^2*literalShape v (v^n) ((v^k)^2) 1,
        -v^2/((v^k)^2)+v^2*literalShape v (v^n) ((v^k)^2) 2,
        v^4/((v^k)^2)-v^4*literalShape v (v^n) ((v^k)^2) 2+
          v^2*literalShape v (v^n) ((v^k)^2) 3] s :=
  actual_shape_division v (v^n) ((v^k)^2) (regular_at v n k)
    (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)) s

#print axioms actual_shape_division
#print axioms actual_shape_division_at
end
end JonesRec.Holonomic.ThirdSourceTensorMomentFractions811
