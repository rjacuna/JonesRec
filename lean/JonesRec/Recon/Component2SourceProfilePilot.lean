import JonesRec.Recon.SimplePoleProfile
import JonesRec.Holonomic.ChannelPoleRegularity

/-! Concrete color-one, coordinate-zero profile from the independently normalized
8_11 component-two source. The companion portable JSON retains original sparse
P,D and provenance. This file binds the profile to that explicit rational formula;
it does not identify the formula with the actual channel state or prove Ann. -/
namespace JonesRec.Recon.Component2SourceProfilePilot
open Polynomial
noncomputable section
variable {K : Type*} [Field K]
def slope (W H : K) := W^6*H^3
def root (W H : K) := (W^2*H)⁻¹
def constant (W H : K) := -(slope W H)⁻¹
def residue (W H : K) := (W*H-root W H)/(slope W H)
def P (W H : K) : K[X] := C (W*H)-X
def D (W H : K) : K[X] := C (slope W H)*X-C (W^4*H^2)
def original (W H Y : K) := (W*H-Y)/(W^6*H^3*Y-W^4*H^2)

theorem slope_ne (W H : K) (hW : W ≠ 0) (hH : H ≠ 0) : slope W H ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hW) (pow_ne_zero _ hH)

theorem root_slope (W H : K) (hW : W ≠ 0) (hH : H ≠ 0) :
    root W H*slope W H = W^4*H^2 := by
  dsimp [root,slope]
  field_simp

theorem quotient_identity (W H : K) (hW : W ≠ 0) (hH : H ≠ 0) :
    (X-C (root W H))*C (slope W H) = D W H := by
  rw [sub_mul, ← C_mul, root_slope W H hW hH]
  unfold D
  ring

theorem residue_local (W H : K) (hW : W ≠ 0) (hH : H ≠ 0) :
    (P W H).eval (root W H) = residue W H*(C (slope W H)).eval (root W H) := by
  simp [P, residue, div_mul_cancel₀ _ (slope_ne W H hW hH)]

/-- Only leading-degree cancellation is used for this bound; the remaining
constant is not assumed zero. Local evaluation will establish that separately. -/
theorem residual_degree (W H : K) (hW : W ≠ 0) (hH : H ≠ 0) :
    (P W H-SimplePoleProfile.numerator (D W H) (constant W H)
      (fun _ : Fin 1 => residue W H) (fun _ => C (slope W H))).natDegree <
      Fintype.card (Fin 1) := by
  have ha := slope_ne W H hW hH
  have hc : constant W H*slope W H = -1 := by simp [constant, ha]
  have he : P W H-SimplePoleProfile.numerator (D W H) (constant W H)
      (fun _ : Fin 1 => residue W H) (fun _ => C (slope W H)) =
      C (W*H+constant W H*(W^4*H^2)-residue W H*slope W H) := by
    simp only [P, D, SimplePoleProfile.numerator, Fin.sum_univ_one]
    have hcp : C (constant W H)*C (slope W H) = (-1 : K[X]) := by
      rw [← C_mul, hc]; simp
    calc
      _ = C (W*H)+C (constant W H)*C (W^4*H^2)-C (residue W H)*C (slope W H)
          -(1+C (constant W H)*C (slope W H))*X := by ring
      _ = _ := by rw [hcp]; simp only [map_add, map_sub, map_mul]; ring
  rw [he, natDegree_C]
  decide

theorem numerator_reconstructed (W H : K) (hW : W ≠ 0) (hH : H ≠ 0) :
    P W H = SimplePoleProfile.numerator (D W H) (constant W H)
      (fun _ : Fin 1 => residue W H) (fun _ => C (slope W H)) := by
  apply SimplePoleProfile.reconstruction (P W H) (D W H) (constant W H)
    (fun _ : Fin 1 => residue W H) (fun _ => root W H) (fun _ => C (slope W H))
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => quotient_identity W H hW hH)
    (fun _ => residue_local W H hW hH)
    (residual_degree W H hW hH)

/-- Binding to the explicit original normalized source fraction. -/
theorem original_profile (W H Y : K) (hW : W ≠ 0) (hH : H ≠ 0)
    (hD : W^6*H^3*Y-W^4*H^2 ≠ 0) :
    original W H Y = constant W H + residue W H/(Y-root W H) := by
  have he := SimplePoleProfile.eval_reconstruction (P W H) (D W H) (constant W H)
    (fun _ : Fin 1 => residue W H) (fun _ => root W H) (fun _ => C (slope W H))
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => quotient_identity W H hW hH)
    (fun _ => residue_local W H hW hH)
    (residual_degree W H hW hH) Y (by simpa [D,slope] using hD)
  simpa [original,P,D,slope] using he
/-- The negative-orbit pole is absent at every actual nonnegative lattice point.
This discharges this fraction's denominator only, not earlier normalization guards. -/
theorem lattice_profile (v : K) [Ore.QGeneric v] (n k : ℕ) :
    original (v^2) ((v^n)^2) (v^(2*k)) =
      constant (v^2) ((v^n)^2) +
        residue (v^2) ((v^n)^2)/(v^(2*k)-root (v^2) ((v^n)^2)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hW : v^2 ≠ 0 := pow_ne_zero _ hv
  have hH : (v^n)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hv)
  apply original_profile _ _ _ hW hH
  have hp := Holonomic.ChannelPoleRegularity.ne_negative_pole v n k 2 (by omega)
  have hr : v^(2*k)-root (v^2) ((v^n)^2) ≠ 0 := by
    apply sub_ne_zero.mpr
    have hv4 : (v^2)^2 = v^4 := by ring
    simpa [root, hv4, one_div] using hp
  have he := congrArg (fun p : K[X] => p.eval (v^(2*k)))
    (quotient_identity (v^2) ((v^n)^2) hW hH)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at he
  have hd : (D (v^2) ((v^n)^2)).eval (v^(2*k)) ≠ 0 := by
    rw [← he]
    exact mul_ne_zero hr (slope_ne _ _ hW hH)
  simpa [D,slope] using hd

end
end JonesRec.Recon.Component2SourceProfilePilot
