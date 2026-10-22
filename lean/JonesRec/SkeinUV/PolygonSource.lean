import JonesRec.SkeinUV.GeometricSource

/-! The sweep's edges are constructed from the actual closed vertex lists.
Only event windows and local geometric validity are supplied by a certificate;
there is no assumption that the compiled word has the desired source. -/
namespace JonesRec.SkeinUV.Projection
noncomputable section

abbrev PolygonLink := List (List SpatialPoint)

def linkEdges (curves : PolygonLink) : List Segment :=
  (curves.flatMap SlideClosure.cycle).map (fun e => ⟨e.1,e.2⟩)

def linkCarrier (curves : PolygonLink) : Set RealPoint :=
  {p | ∃ e∈linkEdges curves, ∃ t : ℝ, 0≤t ∧ t≤1 ∧ segmentPoint e t=p}

/-- Finite portions of the two fixed puncture strands surround the entire
height interval used by the sweep. -/
def punctureSegments (lower upper : ℚ) : List Segment :=
  [⟨(1,1,lower-1),(1,1,upper+1)⟩,⟨(5,1,lower-1),(5,1,upper+1)⟩]

def sourceSegments (curves : PolygonLink) (lower upper : ℚ) : List Segment :=
  punctureSegments lower upper ++ linkEdges curves

structure PolygonSweep (curves : PolygonLink) where
  lower : ℚ
  upper : ℚ
  windows : List (SweepWindow (sourceSegments curves lower upper).length)

def PolygonSweep.diagram {curves : PolygonLink} (d : PolygonSweep curves) :
    SweepDiagram (sourceSegments curves d.lower d.upper).length where
  segments i := (sourceSegments curves d.lower d.upper)[i.val]
  windows := d.windows
  lower := d.lower
  upper := d.upper
  leftPuncture := ⟨0,by simp [sourceSegments,punctureSegments]⟩
  rightPuncture := ⟨1,by simp [sourceSegments,punctureSegments]⟩

/-- The source binding is obtained from finite-list membership, including
both fixed strands. Every point of every complete edge is covered. -/
theorem PolygonSweep.carrier {curves : PolygonLink} (d : PolygonSweep curves) :
    polygonCarrier d.diagram.segments =
      {p | ∃ e∈sourceSegments curves d.lower d.upper,
        ∃ t : ℝ, 0≤t ∧ t≤1 ∧ segmentPoint e t=p} := by
  ext p
  constructor
  · rintro ⟨i,t,ht0,ht1,he⟩
    exact ⟨_,List.getElem_mem i.isLt,t,ht0,ht1,he⟩
  · rintro ⟨e,he,t,ht0,ht1,hp⟩
    obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨i,hi⟩,t,ht0,ht1,by simpa only [PolygonSweep.diagram,hei] using hp⟩

/-- Construct the marked producer input from this same polygon sweep. -/
def PolygonSweep.marked {curves : PolygonLink} (d : PolygonSweep curves)
    (split position size : ℕ) : MarkedSweep :=
  ⟨_,d.diagram,split,position,size⟩

/-- The physical source and its geometric presentation are tied by the
constructor, with no independently chosen event stream. -/
theorem PolygonSweep.word_relative {curves : PolygonLink} (d : PolygonSweep curves)
    (valid : d.diagram.Valid) (split position size : ℕ) :
    ∃ target,
      ElementaryWord d.diagram.segments d.lower d.windows d.diagram.boundary d.diagram.boundary
        (eraseMarkers (d.marked split position size).word) target ∧
      AmbientRel (fixedExterior d.lower d.upper)
        {p | (∃ e∈sourceSegments curves d.lower d.upper,
          ∃ t : ℝ, 0≤t ∧ t≤1 ∧ segmentPoint e t=p) ∧
          (d.lower:ℝ)≤p.2.2 ∧ p.2.2≤(d.upper:ℝ)} target := by
  obtain ⟨target,hw,ha⟩ := (d.marked split position size).source_relative valid
  refine ⟨target,hw,?_⟩
  change AmbientRel (fixedExterior d.lower d.upper)
    (spatialSlab d.diagram.segments d.lower d.upper) target at ha
  unfold spatialSlab at ha
  rw [d.carrier] at ha
  exact ha

end
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.PolygonSweep.carrier
#print axioms JonesRec.SkeinUV.Projection.PolygonSweep.word_relative
