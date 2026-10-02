import JonesRec.Holonomic.ChannelFluxFace811
import JonesRec.Holonomic.ChannelPoleRegularity

/-! The boundary13 normalization removes the actual first-index face defect:
joint-top coordinates have two upper zeros, all other coordinates have one.
The remaining lower-face flux is not asserted to vanish. -/
namespace JonesRec.Holonomic.Boundary13Face811
noncomputable section
open scoped Matrix Classical
variable {K : Type*} [Field K]
abbrev Coordinate := Fin 4 → Fin 2

def jointTop (c : Coordinate) : Prop := c 0 = 1 ∧ c 1 = 1

def normalized (X x0 : K) (f : Coordinate → K) (c : Coordinate) : K :=
  if jointTop c then (X-x0)^2*f c else (X-x0)*f c

def divided (X x0 : K) (f : Coordinate → K) (c : Coordinate) : K :=
  if jointTop c then (X-x0)*f c else f c

theorem normalized_factor (X x0 : K) (f : Coordinate → K) :
    normalized X x0 f = fun c => (X-x0)*divided X x0 f c := by
  ext c
  by_cases h : jointTop c <;> simp [normalized,divided,h] <;> ring

theorem divided_jointTop_zero (x0 : K) (f : Coordinate → K) (c : Coordinate)
    (hc : jointTop c) : divided x0 x0 f c = 0 := by simp [divided,hc]

/-- The mask is applied before tensor transport, to the divided flux row. -/
theorem actual_correction_zero (v : K) (n k2 k3 : ℕ) (u x0 : K)
    (f : Coordinate → K) :
    dotProduct (fun c => u*divided x0 x0 f c)
      (ChannelState811.tensor v n (n+1) k2 k3) = 0 := by
  apply ChannelFluxFace811.correction_k1_zero
  intro c hc
  by_contra h
  have h0 : c 0 = 1 := by have := (c 0).isLt; simp only [not_or] at h; omega
  have h1 : c 1 = 1 := by have := (c 1).isLt; simp only [not_or] at h; omega
  exact hc (by simp [divided,jointTop,h0,h1])

/-- Exact actual face law for a row with the boundary13 multiplicities.
The cleared pullback still appears explicitly; there is no rational evaluation
at the singular transport denominator. -/
theorem actual_face (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (u x0 : K) (f b : Coordinate → K) :
    dotProduct (normalized x0 x0 f)
        (WeightedChannelState811.state v n (n+1) k2 k3) -
      dotProduct b (WeightedChannelState811.state v n n k2 k3) =
    dotProduct ((-(fun c => u*divided x0 x0 f c)) ᵥ*
      ChannelTensorState.tensorMatrix (ChannelState811.matricesK1 v n n k2 k3) - b)
      (WeightedChannelState811.state v n n k2 k3) := by
  have hf : normalized x0 x0 f = fun c =>
      ChannelFluxFace811.indexDenominator v n n * (u*divided x0 x0 f c) := by
    ext c
    simp [normalized,ChannelFluxFace811.indexDenominator_face]
  rw [ChannelFluxFace811.actual_k1_face v n k2 k3 b _ _ hf,
    actual_correction_zero,mul_zero,add_zero]

/-- The actual k1 shift is X↦v²X. Removing exactly one factor X−N²
retains another zero in the joint-top coordinates. -/
def shiftedDivided (v N X : K) (f : K → Coordinate → K) (c : Coordinate) : K :=
  if jointTop c then v^4*(X-N^2)*f (v^2*X) c else v^2*f (v^2*X) c

theorem shifted_factor (v N X : K) (f : K → Coordinate → K) :
    normalized (v^2*X) (v^2*N^2) (f (v^2*X)) =
      fun c => (X-N^2)*shiftedDivided v N X f c := by
  ext c
  by_cases h : jointTop c <;> simp [normalized,shiftedDivided,h] <;> ring

theorem shiftedDivided_face (v N : K) (f : K → Coordinate → K) :
    shiftedDivided v N (N^2) f =
      fun c => v^2*divided (v^2*N^2) (v^2*N^2) (f (v^2*N^2)) c := by
  ext c
  by_cases h : jointTop c <;> simp [shiftedDivided,divided,h]

theorem actual_shifted_correction_zero (v : K) (n k2 k3 : ℕ) (u : K)
    (f : K → Coordinate → K) :
    dotProduct (fun c => u*shiftedDivided v (v^n) ((v^n)^2) f c)
      (ChannelState811.tensor v n (n+1) k2 k3) = 0 := by
  rw [shiftedDivided_face]
  simp only [← mul_assoc]
  exact actual_correction_zero v n k2 k3 (u*v^2) _ _

/-- The producer's double-normalized simple-pole shape has this exact factor. -/
theorem double_pole_factor (X x0 a : K) (hX : X-a ≠ 0) (h0 : x0-a ≠ 0) :
    1/(X-a)-1/(x0-a)+(X-x0)/(x0-a)^2 =
      (X-x0)^2/((X-a)*(x0-a)^2) := by
  field_simp
  ring

theorem double_pole_squared_factor (X x0 a : K) (hX : X-a ≠ 0) (h0 : x0-a ≠ 0) :
    1/(X-a)^2-1/(x0-a)^2+2*(X-x0)/(x0-a)^3 =
      (X-x0)^2*(2*X+x0-3*a)/((X-a)^2*(x0-a)^3) := by
  field_simp
  ring

/-- All self-pole basis entries are regular on the nonnegative source lattice. -/
theorem self_denominator_ne (v : K) [Ore.QGeneric v] (k : ℕ) :
    v^(2*k) - (v^2)⁻¹ ≠ 0 := by
  simpa using ChannelPoleRegularity.negative_denominator_ne v 0 k 1 (by omega)

theorem base_denominator_ne (v : K) [Ore.QGeneric v] (n k : ℕ) :
    v^(2*k) - (v^4*(v^n)^2)⁻¹ ≠ 0 := by
  simpa using ChannelPoleRegularity.negative_denominator_ne v n k 2 (by omega)

theorem upper_self_regular (v : K) [Ore.QGeneric v] (n : ℕ) :
    ChannelPoleRegularity.upperPoint v n - (v^2)⁻¹ ≠ 0 := by
  rw [← ChannelPoleRegularity.point_at_upper]
  exact self_denominator_ne v (n+1)

/-- Upper regularity of both factors in the double-normalized negative-pole
shapes. This includes self poles by taking n=0,j=1. -/
theorem upper_factor_regular (v : K) [Ore.QGeneric v] (n j : ℕ) (hj : 1 ≤ j) :
    (ChannelPoleRegularity.upperPoint v n - 1/(v^(2*j)*(v^n)^2))^3 ≠ 0 :=
  pow_ne_zero _ (ChannelPoleRegularity.upper_negative_denominator_ne v n j hj)

#print axioms shifted_factor
#print axioms actual_shifted_correction_zero
#print axioms actual_face
#print axioms double_pole_factor
#print axioms double_pole_squared_factor
#print axioms base_denominator_ne
end
end JonesRec.Holonomic.Boundary13Face811
