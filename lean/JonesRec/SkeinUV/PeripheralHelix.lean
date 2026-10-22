import JonesRec.SkeinUV.PeripheralTorus
import JonesRec.SkeinUV.Framing

/-! A localized meridional correction. Unlike an arbitrary curve with a
specified linking number, the curve here is constructed as a degree-one
section, with an explicit lift of its phase throughout the patch.

The square-patch coordinates and the spatial collar embedding must be
identified separately with this model; no such identification is an axiom
of this module. -/
namespace JonesRec.SkeinUV.PeripheralHelix
open PeripheralTorus
noncomputable section

structure Patch where
  lo : ℝ
  hi : ℝ
  nonneg : 0 ≤ lo
  ordered : lo < hi
  bounded : hi ≤ 1

def Patch.ramp (p : Patch) (x : ℝ) : ℝ :=
  max 0 (min 1 ((x-p.lo)/(p.hi-p.lo)))

theorem Patch.ramp_continuous (p : Patch) : Continuous p.ramp := by
  unfold Patch.ramp
  fun_prop

theorem Patch.ramp_before (p : Patch) {x : ℝ} (h : x ≤ p.lo) : p.ramp x=0 := by
  have hq : (x-p.lo)/(p.hi-p.lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by linarith) (by linarith [p.ordered])
  simp [Patch.ramp,min_eq_right (show (x-p.lo)/(p.hi-p.lo) ≤ 1 by linarith),
    max_eq_left hq]

theorem Patch.ramp_after (p : Patch) {x : ℝ} (h : p.hi ≤ x) : p.ramp x=1 := by
  have hq : 1 ≤ (x-p.lo)/(p.hi-p.lo) := (le_div_iff₀ (by linarith [p.ordered])).mpr (by linarith)
  simp [Patch.ramp,min_eq_left hq]

theorem Patch.ramp_inside (p : Patch) {x : ℝ} (h : p.lo ≤ x ∧ x ≤ p.hi) :
    p.ramp x=(x-p.lo)/(p.hi-p.lo) := by
  have hq : 0 ≤ (x-p.lo)/(p.hi-p.lo) := div_nonneg (by linarith [h.1]) (by linarith [p.ordered])
  have hq' : (x-p.lo)/(p.hi-p.lo) ≤ 1 := (div_le_iff₀ (by linarith [p.ordered])).mpr (by linarith [h.2])
  simp [Patch.ramp,min_eq_right hq',max_eq_right hq]

def Patch.residual (p : Patch) : C(Circle,ℝ) where
  toFun := AddCircle.liftIco 1 0 (fun x => p.ramp x-x)
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (by rw [p.ramp_before p.nonneg,p.ramp_after p.bounded]; norm_num)
    (p.ramp_continuous.sub continuous_id).continuousOn

theorem Patch.residual_at (p : Patch) (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    p.residual (x : Circle)=p.ramp x-x := by
  change AddCircle.liftIco 1 0 (fun y => p.ramp y-y) (x : Circle)=_
  exact AddCircle.liftIco_zero_coe_apply hx

/-- The patch changes the collar longitude by exactly `desired-initial`
meridians, with zero change outside the patch. -/
def curve (p : Patch) (initial desired : ℤ) : C(Circle,Torus) :=
  corrected initial desired 0 p.residual

theorem curve_isotopy (p : Patch) (initial desired : ℤ) :
    Nonempty (AmbientIsotopy (curve p initial desired) (standard desired)) :=
  corrected_isotopy initial desired 0 p.residual

/-- A real lift of the meridional coordinate in preferred coordinates. -/
def phase (p : Patch) (initial desired : ℤ) (x : ℝ) : ℝ :=
  (initial:ℝ)*x+((desired-initial:ℤ):ℝ)*p.ramp x

theorem phase_endpoints (p : Patch) (initial desired : ℤ) :
    phase p initial desired 0=0 ∧ phase p initial desired 1=desired := by
  simp [phase,p.ramp_before p.nonneg,p.ramp_after p.bounded]

theorem curve_phase (p : Patch) (initial desired : ℤ) (x : ℝ)
    (hx : x ∈ Set.Ico (0:ℝ) 1) :
    curve p initial desired (x : Circle)=((x:Circle),(phase p initial desired x:Circle)) := by
  have he : initial+(desired-initial)=desired := by omega
  ext
  · rfl
  · simp only [curve,corrected,graph,ContinuousMap.coe_mk,he,
      ContinuousMap.smul_apply,
      zero_add,p.residual_at x hx]
    rw [← AddCircle.coe_zsmul,← AddCircle.coe_add]
    congr 1
    simp only [zsmul_eq_mul,phase,Int.cast_sub]
    ring

/-- The literal source polygon has four edges for each full meridional turn. -/
def edges (turns : ℤ) : ℕ := 4*turns.natAbs

def direction (turns : ℤ) : ℤ := if 0 ≤ turns then 1 else -1

theorem direction_abs (turns : ℤ) : direction turns * (turns.natAbs:ℤ)=turns := by
  unfold direction
  split_ifs with h
  · simpa using Int.natAbs_of_nonneg h
  · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
    ring

/-- Unwrapped phase, measured in turns, along source segment j at parameter u.
This keeps the winding information lost by looking only at the endpoints. -/
def segmentPhase (turns : ℤ) (j : ℕ) (u : ℝ) : ℝ :=
  (direction turns:ℝ)*((j:ℝ)+u)/4

theorem terminal_phase (turns : ℤ) :
    segmentPhase turns (edges turns) 0=turns := by
  have h := congrArg (fun n : ℤ => (n:ℝ)) (direction_abs turns)
  simp only [Int.cast_mul,Int.cast_natCast] at h
  simp only [segmentPhase,edges,Nat.cast_mul,Nat.cast_ofNat,add_zero]
  nlinarith

theorem phase_contiguous (turns : ℤ) (j : ℕ) :
    segmentPhase turns j 1=segmentPhase turns (j+1) 0 := by
  simp [segmentPhase]

theorem phase_matches_height (turns : ℤ) (hne : turns≠0) (j : ℕ) (u : ℝ) :
    segmentPhase turns j u=(turns:ℝ)*(((j:ℝ)+u)/(edges turns:ℝ)) := by
  have habs : turns.natAbs≠0 := by simpa using hne
  have he : (edges turns:ℝ)≠0 := by
    exact_mod_cast (Nat.mul_ne_zero (by norm_num : (4:ℕ)≠0) habs)
  have h := congrArg (fun n : ℤ => (n:ℝ)) (direction_abs turns)
  simp only [Int.cast_mul,Int.cast_natCast] at h
  simp only [segmentPhase,edges,Nat.cast_mul,Nat.cast_ofNat]
  rw [← h]
  field_simp
  <;> ring

/-- Projection change is corrected back to the reference blackboard framing,
then the source's final factor sets the evaluator framing to minus the slope. -/
theorem framing_correction {K : Type*} [Field K] (A : Kˣ)
    (projectedWrithe referenceWrithe slope : ℤ) :
    Framing.factor A projectedWrithe *
      Framing.factor A (referenceWrithe-projectedWrithe) *
      Framing.factor A (-referenceWrithe-slope)=Framing.factor A (-slope) := by
  rw [← Framing.factor_add,← Framing.factor_add]
  congr 1
  omega

end
end JonesRec.SkeinUV.PeripheralHelix
#print axioms JonesRec.SkeinUV.PeripheralHelix.curve_isotopy
#print axioms JonesRec.SkeinUV.PeripheralHelix.curve_phase
