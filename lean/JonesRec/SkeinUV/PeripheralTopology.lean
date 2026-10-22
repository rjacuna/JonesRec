import JonesRec.SkeinUV.PeripheralIdentification
import JonesRec.SkeinUV.RelativeAmbient

/-! Explicit topological trust boundary for peripheral identification.
The assumed result is relative isotopy extension in a locally flat tubular
neighborhood, not equality of peripheral slopes or evaluated columns.
See `PERIPHERAL_SLOPE_ASSUMPTIONS.md`. -/
namespace JonesRec.SkeinUV.PeripheralIdentification
open PeripheralTorus PeripheralHelix
noncomputable section

/-- An open normal neighborhood witnesses that the embedded torus is tame.
This excludes arbitrary wild topological embeddings from the extension law. -/
structure NormalNeighborhood (chart : C(Torus,Space)) where
  map : C(Torus × Set.Ioo (-1:ℝ) 1,Space)
  openEmbedding : Topology.IsOpenEmbedding map
  central : ∀ p, map (p,⟨0,by norm_num⟩)=chart p

structure RelativeExtensionLiterature where
  extend : ∀ (chart : C(Torus,Space)), NormalNeighborhood chart →
    ∀ (fixed : Set Space), IsClosed fixed → Disjoint (Set.range chart) fixed →
    ∀ (a b : C(PeripheralTorus.Circle,Torus)), AmbientIsotopy a b →
      Projection.AmbientRel fixed (Set.range (fun θ => chart (a θ)))
        (Set.range (fun θ => chart (b θ)))

abbrev Linking := C(PeripheralTorus.Circle,Space) → C(PeripheralTorus.Circle,Space) → ℤ

/-- The same radial surface whose injectivity is proved in RadialCollar.
The fixed center is the production center, not a freely chosen framing. -/
def radialMap (core : C(PeripheralTorus.Circle,Space)) (width : ℝ) :
    C(PeripheralTorus.Circle × PeripheralTorus.I,Space) where
  toFun p :=
    ((1-width*p.2)* (core p.1).1+width*p.2*3,
     (1-width*p.2)* (core p.1).2.1+width*p.2,
     (1-width*p.2)* (core p.1).2.2+width*p.2/2)
  continuous_toFun := by fun_prop

/-- Geometric input to the regular-neighborhood theorem. All predicates
concern the original annulus and an empty meridional prism. None mentions
the corrected curve, its slope, or its evaluated skein polynomial. -/
structure CertifiedCollar (linking : Linking) (d : Data) where
  core : C(PeripheralTorus.Circle,Space)
  polygonal : ∃ (n : ℕ) (hn : 0<n) (v : Fin n → Space),
    ∀ (j : Fin n) (u : ℝ), 0≤u → u≤1 →
      core ((((j.val:ℝ)+u)/(n:ℝ)):PeripheralTorus.Circle)=
        ((1-u)*(v j).1+u*(v ⟨(j.val+1)%n,Nat.mod_lt _ hn⟩).1,
         (1-u)*(v j).2.1+u*(v ⟨(j.val+1)%n,Nat.mod_lt _ hn⟩).2.1,
         (1-u)*(v j).2.2+u*(v ⟨(j.val+1)%n,Nat.mod_lt _ hn⟩).2.2)
  width : ℝ
  width_pos : 0 < width
  width_lt_one : width < 1
  embedded : Topology.IsEmbedding (radialMap core width)
  boundary : ∀ θ, radialMap core width (θ,1)=d.base θ
  radius : d.radius=2*width
  bottom : d.bottom=width/2
  top : d.top=1-width/2
  closing : ∀ x∈Set.Ico (0:ℝ) 1, d.inPatch x →
    core (x:PeripheralTorus.Circle)=(1,1,d.position x)
  isolated : ∀ x∈Set.Ico (0:ℝ) 1, ¬d.inPatch x → ∀ t : PeripheralTorus.I,
    let p := radialMap core width ((x:PeripheralTorus.Circle),t)
    ¬(|p.1-1|≤d.radius ∧ |p.2.1-1|≤d.radius ∧ d.bottom<p.2.2 ∧ p.2.2<d.top)
  initial : linking core d.base=d.initialLinking

/-- Relative, marked PL regular-neighborhood existence. Its output specifies
only the annulus boundary and the standard local meridional chart; it does
not assert any property of the helix or of U/V. The supplied linking function
is the classical oriented linking number, not the evaluator's writhe. -/
structure CollarNeighborhoodLiterature (linking : Linking) where
  chart : ∀ (d : Data), CertifiedCollar linking d →
    ∃ c : d.Chart, Nonempty (NormalNeighborhood c.map)

theorem Data.source_relative (literature : RelativeExtensionLiterature)
    (d : Data) (chart : d.Chart) (normal : NormalNeighborhood chart.map)
    (fixed : Set Space) (closed : IsClosed fixed)
    (disjoint : Disjoint (Set.range chart.map) fixed) (slope : ℤ) :
    Projection.AmbientRel fixed (Set.range (d.source slope))
      (Set.range (fun θ => chart.map (standard slope θ))) := by
  obtain ⟨H⟩ := curve_isotopy d.patch d.initialLinking slope
  have h := literature.extend chart.map normal fixed closed disjoint
    (curve d.patch d.initialLinking slope) (standard slope) H
  have he : d.source slope = fun θ => chart.map (curve d.patch d.initialLinking slope θ) :=
    funext (d.source_eq_chart chart slope)
  rwa [← he] at h

/-- All slopes, including both signs and zero, use one construction and the
same projection-independent framing argument. Geometry/literature inputs
are explicit; no assumption gives the conclusion for the generated curve. -/
theorem Data.peripheral_identified {K : Type*} [Field K] (A : Kˣ)
    (literature : RelativeExtensionLiterature)
    (value : C(PeripheralTorus.Circle,Space) → ℤ) (d : Data) (chart : d.Chart)
    (surface : SurfaceLinkingLaw value chart.map) (normal : NormalNeighborhood chart.map)
    (fixed : Set Space) (closed : IsClosed fixed)
    (disjoint : Disjoint (Set.range chart.map) fixed)
    (slope projectedWrithe referenceWrithe : ℤ) :
    Projection.AmbientRel fixed (Set.range (d.source slope))
      (Set.range (fun θ => chart.map (standard slope θ))) ∧
    value (d.sourceMap chart slope)=slope ∧
    Framing.factor A projectedWrithe *
      Framing.factor A (referenceWrithe-projectedWrithe) *
      Framing.factor A (-referenceWrithe-slope) =
        Framing.factor A (-value (d.sourceMap chart slope)) := by
  exact ⟨d.source_relative literature chart normal fixed closed disjoint slope,
    surface_linking value d chart surface slope,
    surface_framing A value d chart surface slope projectedWrithe referenceWrithe⟩

/-- The chart is derived from the certified input and the explicit classical
regular-neighborhood theorem. A single chosen chart works for every slope,
both signs of the number of turns, and all projection writhes. -/
theorem certified_peripheral_identified {K : Type*} [Field K] (A : Kˣ)
    (linking : Linking) (neighborhood : CollarNeighborhoodLiterature linking)
    (extension : RelativeExtensionLiterature)
    (value : C(PeripheralTorus.Circle,Space) → ℤ)
    (d : Data) (certificate : CertifiedCollar linking d)
    (surface : ∀ chart : d.Chart, NormalNeighborhood chart.map →
      SurfaceLinkingLaw value chart.map) :
    ∃ chart : d.Chart, ∀ fixed : Set Space, IsClosed fixed →
      Disjoint (Set.range chart.map) fixed →
      ∀ slope projectedWrithe referenceWrithe : ℤ,
        Projection.AmbientRel fixed (Set.range (d.source slope))
          (Set.range (fun θ => chart.map (standard slope θ))) ∧
        value (d.sourceMap chart slope)=slope ∧
        Framing.factor A projectedWrithe *
          Framing.factor A (referenceWrithe-projectedWrithe) *
          Framing.factor A (-referenceWrithe-slope) =
            Framing.factor A (-value (d.sourceMap chart slope)) := by
  obtain ⟨chart,⟨normal⟩⟩ := neighborhood.chart d certificate
  exact ⟨chart,fun fixed closed disjoint slope projected reference =>
    d.peripheral_identified A extension value chart (surface chart normal) normal fixed closed disjoint
      slope projected reference⟩

end
end JonesRec.SkeinUV.PeripheralIdentification
#print axioms JonesRec.SkeinUV.PeripheralIdentification.Data.peripheral_identified
#print axioms JonesRec.SkeinUV.PeripheralIdentification.certified_peripheral_identified
