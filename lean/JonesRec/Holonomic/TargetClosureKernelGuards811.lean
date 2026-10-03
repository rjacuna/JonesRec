import JonesRec.Holonomic.ThirdSourceGuard811
import JonesRec.Holonomic.ChannelPoleRegularity

/-! Natural-index guards for all denominator factors of the four exact
raw-target source-kernel families. Coefficient reflection and actual finite
source identities remain separate obligations. -/
namespace JonesRec.Holonomic.TargetClosureKernelGuards811
variable {K : Type*} [Field K] [Algebra ℚ K]

structure Regular (v N : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  plus : v+1 ≠ 0
  minus : v-1 ≠ 0
  colorPlus : v*N+1 ≠ 0
  colorMinus : v*N-1 ≠ 0
  color2Plus : v^2*N+1 ≠ 0
  color2Minus : v^2*N-1 ≠ 0
  oddPlus : v^3*N^2+1 ≠ 0
  oddMinus : v^3*N^2-1 ≠ 0
  frame : 2*v^2*N^2-1 ≠ 0

/-- Every kernel-basis denominator remains nonzero at every natural color,
including zero. Transcendence covers the frame factor with rational constant. -/
theorem regular_at (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    Regular v (v^n) := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n (n+1)
  refine ⟨hp.v_ne,hp.N_ne,?_,?_,hp.colorPlus,hp.colorMinus,
    hp.color2Plus,hp.color2Minus,hp.oddPlus,hp.oddMinus,?_⟩
  · simpa using ThirdSourceGuard811.monomial_add_ne v hv 1 0 0 (by decide) 1 n 0
  · simpa [sub_eq_add_neg] using
      ThirdSourceGuard811.monomial_add_ne v hv 1 0 0 (by decide) (-1) n 0
  · simpa only [ChannelPoleRegularity.point_at_upper,
      ChannelPoleRegularity.upperPoint,mul_assoc] using hp.frame

/-- The actual Jones parameter discharges transcendence internally. -/
theorem actual_formal_regular (n : ℕ) :
    Regular ChannelFiniteBox811.formalParameter (ChannelFiniteBox811.formalParameter^n) :=
  regular_at _ ThirdSourceGuard811.formal_parameter_transcendental n

/-- Additional factors introduced by the original endpoint and born-axis
contractions. The inventory is checked separately by the certificate producer. -/
structure SourceRegular (v N : K) : Prop extends Regular v N where
  half : 2*N^2-1 ≠ 0
  indexHalf : v^2-2 ≠ 0
  mixedHalf : v^4*N^2-2 ≠ 0
  evenPlus : v^2*N^2+1 ≠ 0
  extra : v^4*N^2-v^2+1 ≠ 0
  extra2 : v^4*N^4-v^2*N^2-N^2+1 ≠ 0

theorem source_regular_at (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    SourceRegular v (v^n) := by
  refine ⟨regular_at v hv n,?_,?_,?_,?_,?_,?_⟩
  · simpa [pow_mul,Nat.mul_comm] using ChannelHalfPole811.factor_ne_zero v hv n
  · simpa [sub_eq_add_neg] using
      ThirdSourceGuard811.monomial_add_ne v hv 2 0 0 (by decide) (-2) n 0
  · simpa [sub_eq_add_neg] using
      ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) (-2) n 0
  · simpa using ThirdSourceGuard811.monomial_add_ne v hv 2 2 0 (by decide) 1 n 0
  · have h := DominantExponentCone.value_ne_zero v hv (((4,2),0),1)
      [(((2,0),0),-1),(((0,0),0),1)] (by decide) n 0
    simpa [DominantExponentCone.value,sub_eq_add_neg,add_assoc] using h
  · have h := DominantExponentCone.value_ne_zero v hv (((4,4),0),1)
      [(((2,2),0),-1),(((0,2),0),-1),(((0,0),0),1)] (by decide) n 0
    convert h using 1 <;> simp [DominantExponentCone.value] <;> ring

theorem actual_formal_source_regular (n : ℕ) :
    SourceRegular ChannelFiniteBox811.formalParameter
      (ChannelFiniteBox811.formalParameter^n) :=
  source_regular_at _ ThirdSourceGuard811.formal_parameter_transcendental n

#print axioms regular_at
#print axioms actual_formal_regular
#print axioms source_regular_at
#print axioms actual_formal_source_regular
end JonesRec.Holonomic.TargetClosureKernelGuards811
