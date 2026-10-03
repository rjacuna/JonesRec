import JonesRec.Holonomic.TargetClosureBornDense811.GuardSupport
import JonesRec.Holonomic.ActualMomentSource811

namespace JonesRec.Holonomic.TargetClosureBornDense811
open ActualMomentSource811 ThirdEndpointSource811
noncomputable section

theorem actual_born_regular (n k : ℕ) : BornRegular v (v^n) ((v^k)^2) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  have hc : TargetClosureKernelGuards811.SourceRegular v (v^n) :=
    TargetClosureKernelGuards811.actual_formal_source_regular n
  have hd := original_shape_denominators v n k
  exact ⟨hc,pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero),hd.2,hd.1⟩

theorem actual_born_interior (n k : ℕ) (hk : k<n) : (v^n)^2-(v^k)^2 ≠ 0 := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact (ThirdSourceIndex811.regular_at v n 0 k hk).interior

#print axioms actual_born_regular
#print axioms actual_born_interior
end
end JonesRec.Holonomic.TargetClosureBornDense811
