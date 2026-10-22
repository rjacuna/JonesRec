import JonesRec.SkeinUV.PeripheralClosure

/-! Whole closed peripheral polygon, with its two joins. The boundary data
are local affine edge coordinates, not an assumed peripheral isotopy. -/
namespace JonesRec.SkeinUV.SharedGeometry
open PeripheralIdentification PeripheralTorus
noncomputable section

/-- Parameterization of the retained boundary vertices. The last unit interval
is the distinguished closing edge, precisely the meridional patch. -/
structure Peripheral.BoundaryCoordinates (p : Peripheral) (d : Data) where
  count : ℕ
  positive : 0<count
  vertex : ℕ → Point
  boundary : p.boundary=(List.range (count+1)).map vertex
  first : vertex 0=(1+p.radius,1,p.top)
  last : vertex count=(1+p.radius,1,p.bottom)
  lo : d.patch.lo=(count:ℝ)/(count+1)
  hi : d.patch.hi=1
  initial : d.initialLinking=p.initialLinking
  radius : d.radius=(p.radius:ℝ)
  bottom : d.bottom=(p.bottom:ℝ)
  top : d.top=(p.top:ℝ)
  edge : ∀ (j : ℕ), j<count → ∀ u : ℝ, 0≤u → u≤1 →
    d.base (((((j:ℝ)+u)/((count:ℝ)+1)):ℝ):PeripheralTorus.Circle)=interpolate (vertex j) (vertex (j+1)) u

/-- The coordinate record supplies the exact first and last vertices required
by the closed-edge theorem; no separate whole-polygon binding is assumed. -/
theorem Peripheral.BoundaryCoordinates.boundary_endpoints
    {p : Peripheral} {d : Data} (c : p.BoundaryCoordinates d) :
    ∃ middle : List Point,
      p.boundary=(1+p.radius,1,p.top)::middle++[(1+p.radius,1,p.bottom)] := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt c.positive)
  refine ⟨(List.range' 1 m).map c.vertex,?_⟩
  have hh : (List.range (c.count+1)).map c.vertex=
      c.vertex 0::((List.range' 1 m).map c.vertex++[c.vertex c.count]) := by
    calc
      (List.range (c.count+1)).map c.vertex =
          (List.range' 0 (c.count+1)).map c.vertex := by simp [List.range'_eq_map_range]
      _ = c.vertex 0::(List.range' 1 c.count).map c.vertex := by
        rw [List.range'_succ]; rfl
      _ = _ := by rw [hm,List.range'_1_concat]; simp [Nat.add_comm]
  rw [c.boundary,hh,c.first,c.last]
  rfl

/-- Full polygon edge list, including both attachment joins and the implicit
closing edge, is obtained from the same coordinate record. -/
theorem Peripheral.BoundaryCoordinates.closed_edges
    {p : Peripheral} {d : Data} (c : p.BoundaryCoordinates d)
    (slope : ℤ) (hn : p.turns slope≠0) :
    ∃ middle : List Point,
      SlideClosure.cycle (p.polygon slope)=
        SlideClosure.walk (1+p.radius,1,p.top) (middle++[(1+p.radius,1,p.bottom)])++
        (List.range (4*(p.turns slope).natAbs)).map
          (fun j => (p.vertex slope j,p.vertex slope (j+1))) := by
  obtain ⟨middle,h⟩ := c.boundary_endpoints
  exact ⟨middle,p.closed_edges slope hn middle h⟩

/-- Affine interpolation commutes with the exact radial constructor. -/
theorem interpolate_radial (w : ℚ) (a b : Point) (u : ℝ) :
    interpolate (radial w a) (radial w b) u=
      ((1-(w:ℝ))*(interpolate a b u).1+3*w,
       (1-(w:ℝ))*(interpolate a b u).2.1+w,
       (1-(w:ℝ))*(interpolate a b u).2.2+w/2) := by
  dsimp [interpolate,radial]
  push_cast
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

/-- Construct the complete boundary coordinates from the original polygon's
local edge parametrization and the literal radial map. No peripheral-curve
identification is an input to this constructor. -/
def Peripheral.BoundaryCoordinates.ofRadial
    (p : Peripheral) (d : Data) (n : ℕ) (hn : 0<n) (v : ℕ → Point)
    (core : PeripheralTorus.Circle → Space) (w : ℚ)
    (hboundary : p.boundary=(List.range (n+1)).map (fun j => radial w (v j)))
    (hfirst : radial w (v 0)=(1+p.radius,1,p.top))
    (hlast : radial w (v n)=(1+p.radius,1,p.bottom))
    (hlo : d.patch.lo=(n:ℝ)/((n:ℝ)+1)) (hhi : d.patch.hi=1)
    (hinitial : d.initialLinking=p.initialLinking)
    (hradius : d.radius=(p.radius:ℝ)) (hbottom : d.bottom=(p.bottom:ℝ))
    (htop : d.top=(p.top:ℝ))
    (hcore : ∀ j<n, ∀ u : ℝ, 0≤u → u≤1 →
      core (((((j:ℝ)+u)/((n:ℝ)+1)):ℝ):PeripheralTorus.Circle)=
        interpolate (v j) (v (j+1)) u)
    (hbase : ∀ θ, d.base θ=
      ((1-(w:ℝ))*(core θ).1+3*w,
       (1-(w:ℝ))*(core θ).2.1+w,
       (1-(w:ℝ))*(core θ).2.2+w/2)) : p.BoundaryCoordinates d where
  count := n
  positive := hn
  vertex j := radial w (v j)
  boundary := hboundary
  first := hfirst
  last := hlast
  lo := hlo
  hi := hhi
  initial := hinitial
  radius := hradius
  bottom := hbottom
  top := htop
  edge j hj u hu0 hu1 := by
    rw [hbase,hcore j hj u hu0 hu1]
    exact (interpolate_radial w (v j) (v (j+1)) u).symm

private theorem floor_parts (n : ℕ) (hn : 0<n) (x : ℝ) (hx : 0≤x ∧ x<1) :
    let j := Nat.floor (x*n)
    let u := x*n-j
    j<n ∧ 0≤u ∧ u<1 ∧ ((j:ℝ)+u)/(n:ℝ)=x := by
  dsimp only
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hnon : 0≤x*n := mul_nonneg hx.1 hn'.le
  refine ⟨(Nat.floor_lt hnon).mpr (by nlinarith),?_,?_,?_⟩
  · linarith [Nat.floor_le hnon]
  · linarith [Nat.lt_floor_add_one (x*n)]
  · field_simp
    ring

/-- The literal polygon traversal: unchanged boundary edges followed by
successive quarter-turn edges. The clock changes only the speed on edges. -/
def Peripheral.BoundaryCoordinates.polygonMap {p : Peripheral} {d : Data}
    (c : p.BoundaryCoordinates d) (slope : ℤ) (θ : PeripheralTorus.Circle) : Space := by
  classical
  let x := ((AddCircle.equivIco 1 0 θ).val : ℝ)
  if p.turns slope=0 then exact d.base θ
  else if x<d.patch.lo then
    let j := Nat.floor (x*(c.count+1))
    let u := x*(c.count+1)-j
    exact interpolate (c.vertex j) (c.vertex (j+1)) u
  else
    let q := (x-d.patch.lo)/(1-d.patch.lo)
    let k := PeripheralHelix.edges (p.turns slope)
    let j := Nat.floor (q*k)
    let u := q*k-j
    exact interpolate (p.vertex slope j) (p.vertex slope (j+1)) u

/-- Every point, including all joins, belongs to the same source section.
No equality of whole curves is an input. -/
theorem Peripheral.BoundaryCoordinates.polygonMap_eq_source
    {p : Peripheral} {d : Data} (c : p.BoundaryCoordinates d)
    (chart : d.Chart) (slope : ℤ) : c.polygonMap slope=d.source slope := by
  classical
  funext θ
  let x := ((AddCircle.equivIco 1 0 θ).val : ℝ)
  have hx : x∈Set.Ico (0:ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 θ).property
  have hθ : (x:PeripheralTorus.Circle)=θ := AddCircle.coe_equivIco
  have hn : (0:ℝ)<c.count := by exact_mod_cast c.positive
  have hN : (0:ℝ)<(c.count:ℝ)+1 := by positivity
  have hlo : d.patch.lo<1 := by rw [c.lo]; exact (div_lt_one hN).mpr (by linarith)
  unfold polygonMap
  dsimp only
  split_ifs with hz hb
  · have hs : slope=d.initialLinking := by
      dsimp [Peripheral.turns] at hz
      rw [c.initial]
      omega
    subst slope
    exact (d.no_turns chart θ).symm
  · let j := Nat.floor (x*(c.count+1))
    let u := x*(c.count+1)-j
    have hnon : 0≤x*(c.count+1) := mul_nonneg hx.1 hN.le
    have hj : j<c.count := (Nat.floor_lt hnon).mpr (by
      rw [c.lo] at hb
      exact (lt_div_iff₀ hN).mp hb)
    have hu : 0≤u ∧ u<1 := by
      dsimp [u,j]
      constructor
      · linarith [Nat.floor_le hnon]
      · linarith [Nat.lt_floor_add_one (x*(c.count+1))]
    have he : ((j:ℝ)+u)/(c.count+1)=x := by dsimp [u]; field_simp; ring
    have hp : ¬d.inPatch x := by intro h; exact (not_le_of_gt hb) h.1
    have hsource : d.source slope θ=d.base θ := by
      rw [←hθ,d.source_eq_chart chart,PeripheralIdentification.off_patch d slope x hx hp,chart.base]
    rw [hsource]
    have h := c.edge j hj u hu.1 hu.2.le
    rw [he,hθ] at h
    exact h.symm
  · have hge : d.patch.lo≤x := le_of_not_gt hb
    let q := (x-d.patch.lo)/(1-d.patch.lo)
    have hq : 0≤q ∧ q<1 := by
      dsimp [q]
      constructor
      · exact div_nonneg (sub_nonneg.mpr hge) (by linarith)
      · exact (div_lt_one (by linarith)).mpr (by linarith [hx.2])
    let k := PeripheralHelix.edges (p.turns slope)
    have hk : 0<k := by dsimp [k,PeripheralHelix.edges]; omega
    have hparts := floor_parts k hk q hq
    dsimp only at hparts
    have h := source_on_closed_helix p d chart c.initial c.radius c.bottom c.top
      slope hz (Nat.floor (q*k)) hparts.1 (q*k-Nat.floor (q*k))
      ⟨hparts.2.1,hparts.2.2.1.le⟩
    have he : d.patch.lo+q*(d.patch.hi-d.patch.lo)=x := by
      rw [c.hi]
      dsimp [q]
      field_simp [ne_of_gt (sub_pos.mpr hlo)]
      ring
    rw [hparts.2.2.2,he,hθ] at h
    exact h.symm

/-- Whole-polygon peripheral identification, with one chart and all slopes.
The source is the piecewise affine polygon traversal above, rather than an
independently supplied abstract helix. -/
theorem Peripheral.BoundaryCoordinates.relative
    {p : Peripheral} {d : Data} (c : p.BoundaryCoordinates d)
    (chart : d.Chart) (normal : NormalNeighborhood chart.map)
    (fixed : Set Space) (closed : IsClosed fixed)
    (disjoint : Disjoint (Set.range chart.map) fixed) (slope : ℤ) :
    Projection.AmbientRel fixed (Set.range (c.polygonMap slope))
      (Set.range (fun θ => chart.map (standard slope θ))) := by
  rw [c.polygonMap_eq_source chart]
  exact d.source_relative LiteratureInputs.relativeIsotopyExtension chart normal fixed closed disjoint slope

/-- The continuous representative is the same piecewise affine polygon;
continuity is inherited from the identified torus section. -/
def Peripheral.BoundaryCoordinates.curve {p : Peripheral} {d : Data}
    (c : p.BoundaryCoordinates d) (chart : d.Chart) (slope : ℤ) :
    C(PeripheralTorus.Circle,Space) where
  toFun := c.polygonMap slope
  continuous_toFun := by
    rw [c.polygonMap_eq_source chart]
    have he : d.source slope=fun θ => chart.map
        (PeripheralHelix.curve d.patch d.initialLinking slope θ) :=
      funext (d.source_eq_chart chart slope)
    rw [he]
    fun_prop

/-- The projection, reference, and final surface corrections are combined
for the whole closed polygon. One result covers U (slope zero), V (slope one),
and all positive, negative, and zero-turn cases. -/
theorem Peripheral.BoundaryCoordinates.framed_identified {K : Type*} [Field K]
    {p : Peripheral} {d : Data} (c : p.BoundaryCoordinates d)
    (A : Kˣ) (chart : d.Chart) (normal : NormalNeighborhood chart.map)
    (value : C(PeripheralTorus.Circle,Space) → ℤ)
    (law : SurfaceLinkingLaw value chart.map)
    (fixed : Set Space) (closed : IsClosed fixed)
    (disjoint : Disjoint (Set.range chart.map) fixed)
    (slope projected reference : ℤ) :
    Projection.AmbientRel fixed (Set.range (c.polygonMap slope))
      (Set.range (fun θ => chart.map (standard slope θ))) ∧
    value (c.curve chart slope)=slope ∧
    Framing.factor A projected * Framing.factor A (reference-projected) *
      Framing.factor A (-reference-slope)=
        Framing.factor A (-value (c.curve chart slope)) := by
  have he : c.curve chart slope=d.sourceMap chart slope := by
    apply ContinuousMap.ext
    intro θ
    exact congrFun (c.polygonMap_eq_source chart slope) θ |>.trans
      (d.source_eq_chart chart slope θ)
  refine ⟨c.relative chart normal fixed closed disjoint slope,?_,?_⟩
  · rw [he]
    exact surface_linking value d chart law slope
  · rw [he]
    exact surface_framing A value d chart law slope projected reference

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.SharedGeometry.Peripheral.BoundaryCoordinates.polygonMap_eq_source
#print axioms JonesRec.SkeinUV.SharedGeometry.Peripheral.BoundaryCoordinates.relative

#print axioms JonesRec.SkeinUV.SharedGeometry.Peripheral.BoundaryCoordinates.framed_identified
