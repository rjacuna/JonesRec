import JonesRec.SkeinUV.PeripheralSquare

/-! Local-to-global peripheral identification. The chart hypotheses are
pointwise geometric coordinate equations, not an assumed peripheral isotopy.
Existence of a marked tubular chart and surface-linking facts are explicit
topology inputs. No polynomial, U/V matrix, or evaluated column is assumed. -/
namespace JonesRec.SkeinUV.PeripheralIdentification
open PeripheralTorus PeripheralHelix PeripheralSquare
noncomputable section

abbrev Space := ℝ × ℝ × ℝ

/-- Coordinates of the isolated vertical meridional patch. -/
structure Data where
  patch : Patch
  radius : ℝ
  positive : 0 < radius
  bottom : ℝ
  top : ℝ
  increasing : bottom < top
  base : C(Circle,Space)
  initialLinking : ℤ

def Data.position (d : Data) (x : ℝ) : ℝ :=
  (x-d.patch.lo)/(d.patch.hi-d.patch.lo)

def Data.inPatch (d : Data) (x : ℝ) : Prop := d.patch.lo ≤ x ∧ x ≤ d.patch.hi

def Data.patchPoint (d : Data) (x : ℝ) (phase : Circle) : Space :=
  (1+d.radius*(square phase).1,1+d.radius*(square phase).2,
   d.bottom+d.position x*(d.top-d.bottom))

/-- A marked tubular chart, extending the certified annulus. Its zero framing
is preferred; the annulus boundary therefore has phase initialLinking*theta.
The local equation fixes the orientation and exact polygonal patch chart. -/
structure Data.Chart (d : Data) where
  map : C(Torus,Space)
  embedding : Topology.IsEmbedding map
  base : ∀ θ, map (θ,d.initialLinking • θ)=d.base θ
  patch : ∀ x∈Set.Ico (0:ℝ) 1, d.inPatch x → ∀ angle : Circle,
    map ((x:Circle),d.initialLinking • (x:Circle)+angle)=d.patchPoint x angle

/-- The source's piecewise construction: unchanged base off the closing
patch, square helix in the patch. The representative lies in [0,1). -/
def Data.source (d : Data) (slope : ℤ) (θ : Circle) : Space := by
  classical
  let x := ((AddCircle.equivIco 1 0 θ).val : ℝ)
  exact if d.inPatch x then
    d.patchPoint x (((slope-d.initialLinking:ℤ):ℝ)*d.position x : Circle)
  else d.base θ

theorem coe_position (d : Data) (slope : ℤ) (x : ℝ)
    (hx : x∈Set.Ico (0:ℝ) 1) (hp : d.inPatch x) :
    (curve d.patch d.initialLinking slope (x:Circle)).2 =
      d.initialLinking • (x:Circle)+
        (((slope-d.initialLinking:ℤ):ℝ)*d.position x:Circle) := by
  rw [curve_phase _ _ _ _ hx]
  rw [phase,d.patch.ramp_inside hp,AddCircle.coe_add]
  simp only [Data.position,← zsmul_eq_mul,AddCircle.coe_zsmul]

theorem off_patch (d : Data) (slope : ℤ) (x : ℝ)
    (hx : x∈Set.Ico (0:ℝ) 1) (hp : ¬d.inPatch x) :
    curve d.patch d.initialLinking slope (x:Circle)=
      ((x:Circle),d.initialLinking • (x:Circle)) := by
  rw [curve_phase _ _ _ _ hx]
  ext
  · rfl
  · have hpos : x<d.patch.lo ∨ d.patch.hi<x := by
      unfold Data.inPatch at hp
      by_cases hl : d.patch.lo ≤ x
      · exact Or.inr (lt_of_not_ge (fun hh => hp ⟨hl,hh⟩))
      · exact Or.inl (lt_of_not_ge hl)
    rcases hpos with h|h
    · simp only [phase,d.patch.ramp_before h.le,mul_zero,add_zero]
      simpa only [zsmul_eq_mul] using (AddCircle.coe_zsmul (p:=(1:ℝ)) (n:=d.initialLinking) (x:=x))
    · rw [phase,d.patch.ramp_after h.le]
      simp only [mul_one,AddCircle.coe_add,coe_int_zero,add_zero]
      simpa only [zsmul_eq_mul] using (AddCircle.coe_zsmul (p:=(1:ℝ)) (n:=d.initialLinking) (x:=x))

/-- Whole-curve identification is derived from the unchanged base and the
local square chart. No global source-to-torus equality is an input. -/
theorem Data.source_eq_chart (d : Data) (chart : d.Chart) (slope : ℤ) (θ : Circle) :
    d.source slope θ=chart.map (curve d.patch d.initialLinking slope θ) := by
  classical
  let x := ((AddCircle.equivIco 1 0 θ).val : ℝ)
  have hx : x∈Set.Ico (0:ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 θ).property
  have hθ : (x:Circle)=θ := AddCircle.coe_equivIco
  change (if d.inPatch x then _ else _)=_
  by_cases hp : d.inPatch x
  · rw [if_pos hp]
    change d.patchPoint x _=_
    conv_rhs => rw [← hθ]
    have hcurve : curve d.patch d.initialLinking slope (x:Circle)=
        ((x:Circle),d.initialLinking • (x:Circle)+
          (((slope-d.initialLinking:ℤ):ℝ)*d.position x:Circle)) := by
      exact Prod.ext rfl (coe_position d slope x hx hp)
    rw [hcurve,chart.patch x hx hp]
  · rw [if_neg hp]
    conv_rhs => rw [← hθ,off_patch d slope x hx hp,chart.base]
    rw [hθ]

/-- When no correction turns are requested, the source retains the original
collar boundary, including its unchanged closing segment. -/
theorem Data.no_turns (d : Data) (chart : d.Chart) (θ : Circle) :
    d.source d.initialLinking θ=d.base θ := by
  rw [d.source_eq_chart chart]
  have hc : curve d.patch d.initialLinking d.initialLinking θ=
      (θ,d.initialLinking • θ) := by simp [curve,corrected,graph]
  rw [hc,chart.base]

def Data.sourceMap (d : Data) (chart : d.Chart) (slope : ℤ) : C(Circle,Space) :=
  chart.map.comp (curve d.patch d.initialLinking slope)

theorem Data.source_embedding (d : Data) (chart : d.Chart) (slope : ℤ) :
    Topology.IsEmbedding (d.source slope) := by
  have hc : Topology.IsEmbedding (curve d.patch d.initialLinking slope) :=
    graph_embedding _ _
  have he : d.source slope = fun θ => chart.map (curve d.patch d.initialLinking slope θ) :=
    funext (d.source_eq_chart chart slope)
  rw [he]
  exact chart.embedding.comp hc

structure SpatialIsotopy (source target : Circle → Space) where
  map : I → Circle → Space
  continuous : Continuous (fun p : I × Circle => map p.1 p.2)
  embedding : ∀ t, Topology.IsEmbedding (map t)
  starts : ∀ θ, map 0 θ=source θ
  finishes : ∀ θ, map 1 θ=target θ

/-- Transport the explicit torus motion through the marked collar chart.
Each intermediate curve is embedded; the longitudinal coordinate remains
unchanged throughout. Ambient extension is the usual relative isotopy-
extension literature input, separate from constructing this motion. -/
def Data.source_isotopy (d : Data) (chart : d.Chart) (slope : ℤ) :
    SpatialIsotopy (d.source slope) (fun θ => chart.map (standard slope θ)) := by
  let H := straighten slope ((slope-d.initialLinking) • d.patch.residual)
  have he : curve d.patch d.initialLinking slope =
      graph slope ((slope-d.initialLinking) • d.patch.residual) := by
    unfold curve corrected
    have hi : d.initialLinking+(slope-d.initialLinking)=slope := by omega
    simp only [hi,zero_add]
  let source := curve d.patch d.initialLinking slope
  have hc : Topology.IsEmbedding source := by
    change Topology.IsEmbedding (curve d.patch d.initialLinking slope)
    rw [he]
    exact graph_embedding _ _
  refine {
    map := fun t θ => chart.map (H.map t (source θ))
    continuous := chart.map.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (source.continuous.comp continuous_snd)))
    embedding := fun t => chart.embedding.comp ((H.map t).isEmbedding.comp hc)
    starts := ?_
    finishes := ?_
  }
  · intro θ
    rw [H.starts]
    exact (d.source_eq_chart chart slope θ).symm
  · intro θ
    change chart.map (H.map 1 (curve d.patch d.initialLinking slope θ))=_
    rw [he,H.finishes]

/-- At every source segment, the normalized height and the unwrapped
phase coincide with the actual quarter-turn polygon interpolation. -/
theorem Data.patch_segment (d : Data) (turns : ℤ) (hne : turns≠0)
    (j : ℕ) (u : ℝ) (hu : 0≤u ∧ u≤1) :
    d.patchPoint
      (d.patch.lo+(((j:ℝ)+u)/(edges turns:ℝ))*(d.patch.hi-d.patch.lo))
      ((turns:ℝ)*(((j:ℝ)+u)/(edges turns:ℝ)):Circle) =
    (1+d.radius*(signedQuarter turns j u).1,
     1+d.radius*(signedQuarter turns j u).2,
     d.bottom+(((j:ℝ)+u)/(edges turns:ℝ))*(d.top-d.bottom)) := by
  have hp : d.position
      (d.patch.lo+(((j:ℝ)+u)/(edges turns:ℝ))*(d.patch.hi-d.patch.lo)) =
      ((j:ℝ)+u)/(edges turns:ℝ) := by
    unfold Data.position
    have hd : d.patch.hi-d.patch.lo≠0 := ne_of_gt (sub_pos.mpr d.patch.ordered)
    rw [show d.patch.lo+(((j:ℝ)+u)/(edges turns:ℝ))*(d.patch.hi-d.patch.lo)-d.patch.lo=
      (((j:ℝ)+u)/(edges turns:ℝ))*(d.patch.hi-d.patch.lo) by ring]
    exact mul_div_cancel_right₀ _ hd
  have hphase := (phase_matches_height turns hne j u).symm
  rw [Data.patchPoint,hp,hphase]
  rw [square_signed_phase turns j u hu]

/-- Each emitted polygon segment belongs to the complete source curve, not
just to an unrelated model helix. The final endpoint is the closed-curve
seam; interiors use the unique [0,1) representative. -/
theorem Data.source_on_segment (d : Data) (chart : d.Chart) (slope : ℤ)
    (hne : slope-d.initialLinking≠0) (j : ℕ)
    (hj : j<edges (slope-d.initialLinking)) (u : ℝ) (hu : 0≤u ∧ u<1) :
    let turns := slope-d.initialLinking
    let x := d.patch.lo+(((j:ℝ)+u)/(edges turns:ℝ))*(d.patch.hi-d.patch.lo)
    d.source slope (x:Circle)=
      (1+d.radius*(signedQuarter turns j u).1,
       1+d.radius*(signedQuarter turns j u).2,
       d.bottom+(((j:ℝ)+u)/(edges turns:ℝ))*(d.top-d.bottom)) := by
  dsimp only
  let n := edges (slope-d.initialLinking)
  let q := ((j:ℝ)+u)/(n:ℝ)
  let x := d.patch.lo+q*(d.patch.hi-d.patch.lo)
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by dsimp [n,edges]; omega)
  have hj' : (j:ℝ)+1≤n := by exact_mod_cast (show j+1≤n from hj)
  have hq : 0≤q ∧ q<1 := by
    constructor
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg j) hu.1) hn.le
    · exact (div_lt_one hn).mpr (by linarith [hu.2])
  have hwidth : 0<d.patch.hi-d.patch.lo := sub_pos.mpr d.patch.ordered
  have hxpatch : d.inPatch x := by
    dsimp [Data.inPatch,x]
    constructor <;> nlinarith [hq.1,hq.2]
  have hx : x∈Set.Ico (0:ℝ) 1 := by
    dsimp [x]
    constructor <;> nlinarith [hq.1,hq.2,d.patch.nonneg,d.patch.bounded]
  rw [d.source_eq_chart chart]
  have hc : curve d.patch d.initialLinking slope (x:Circle)=
      ((x:Circle),d.initialLinking • (x:Circle)+
        (((slope-d.initialLinking:ℤ):ℝ)*d.position x:Circle)) :=
    Prod.ext rfl (coe_position d slope x hx hxpatch)
  rw [hc,chart.patch x hx hxpatch]
  have hp : d.position x=q := by
    dsimp [Data.position,x]
    rw [show d.patch.lo+q*(d.patch.hi-d.patch.lo)-d.patch.lo=q*(d.patch.hi-d.patch.lo) by ring]
    exact mul_div_cancel_right₀ _ (ne_of_gt hwidth)
  rw [hp]
  exact d.patch_segment (slope-d.initialLinking) hne j u ⟨hu.1,hu.2.le⟩

/-- Classical spatial self-linking, restricted to a particular marked
torus chart. The value is a function of the actual spatial curve. -/
structure SurfaceLinkingLaw (value : C(Circle,Space) → ℤ)
    (chart : C(Torus,Space)) : Prop where
  isotopy : ∀ {a b}, Nonempty (AmbientIsotopy a b) →
    value (chart.comp a)=value (chart.comp b)
  standard : ∀ s, value (chart.comp (PeripheralTorus.standard s))=s

theorem surface_linking (value : C(Circle,Space) → ℤ) (d : Data) (chart : d.Chart)
    (law : SurfaceLinkingLaw value chart.map) (slope : ℤ) :
    value (d.sourceMap chart slope)=slope := by
  change value (chart.map.comp (curve d.patch d.initialLinking slope))=slope
  rw [law.isotopy (curve_isotopy _ _ _),law.standard]

/-- This uses the actual three source framing factors, rather than assuming
that the final evaluated polynomial already has torus framing. -/
theorem surface_framing {K : Type*} [Field K] (A : Kˣ)
    (value : C(Circle,Space) → ℤ) (d : Data) (chart : d.Chart)
    (law : SurfaceLinkingLaw value chart.map)
    (slope projectedWrithe referenceWrithe : ℤ) :
    Framing.factor A projectedWrithe *
      Framing.factor A (referenceWrithe-projectedWrithe) *
      Framing.factor A (-referenceWrithe-slope) =
        Framing.factor A (-value (d.sourceMap chart slope)) := by
  rw [surface_linking value d chart law]
  exact framing_correction A projectedWrithe referenceWrithe slope

end
end JonesRec.SkeinUV.PeripheralIdentification
#print axioms JonesRec.SkeinUV.PeripheralIdentification.Data.source_eq_chart
#print axioms JonesRec.SkeinUV.PeripheralIdentification.surface_framing

#print axioms JonesRec.SkeinUV.PeripheralIdentification.Data.source_on_segment
#print axioms JonesRec.SkeinUV.PeripheralIdentification.Data.source_isotopy
