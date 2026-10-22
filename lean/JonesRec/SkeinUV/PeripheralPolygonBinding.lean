import JonesRec.SkeinUV.SharedGeometry
import JonesRec.SkeinUV.PeripheralIdentification

/-! Bind every straight edge in the emitted rational helix to the continuous
meridional-patch source, for either sign and any finite number of turns. -/
namespace JonesRec.SkeinUV.SharedGeometry
noncomputable section

def pointCast (p : Point) : PeripheralIdentification.Space := (p.1,p.2.1,p.2.2)
def interpolate (a b : Point) (u : ℝ) : PeripheralIdentification.Space :=
  ((1-u)*(a.1:ℝ)+u*(b.1:ℝ),
   (1-u)*(a.2.1:ℝ)+u*(b.2.1:ℝ),
   (1-u)*(a.2.2:ℝ)+u*(b.2.2:ℝ))

theorem axis_cast (j : ℤ) :
    ((axis j).1:ℝ)= (PeripheralSquare.axis j).1 ∧
    ((axis j).2:ℝ)= (PeripheralSquare.axis j).2 := by
  unfold axis PeripheralSquare.axis
  split_ifs <;> norm_num

theorem vertex_cast (p : Peripheral) (slope : ℤ) (j : ℕ) :
    pointCast (p.vertex slope j)=
      (1+(p.radius:ℝ)*(PeripheralSquare.axis
          (PeripheralHelix.direction (p.turns slope)*j)).1,
       1+(p.radius:ℝ)*(PeripheralSquare.axis
          (PeripheralHelix.direction (p.turns slope)*j)).2,
       (p.bottom:ℝ)+(j:ℝ)/(4*(p.turns slope).natAbs)*(p.top-p.bottom)) := by
  by_cases h : 0 ≤ p.turns slope
  · simp only [Peripheral.vertex,pointCast,PeripheralHelix.direction,if_pos h,one_mul]
    push_cast
    rw [(axis_cast (j:ℤ)).1,(axis_cast (j:ℤ)).2]
  · simp only [Peripheral.vertex,pointCast,PeripheralHelix.direction,if_neg h,
      neg_mul,one_mul]
    push_cast
    rw [(axis_cast (-(j:ℤ))).1,(axis_cast (-(j:ℤ))).2]

/-- Equality on the entire segment, including its endpoints. -/
theorem helix_edge (p : Peripheral) (slope : ℤ) (j : ℕ) (u : ℝ) :
    interpolate (p.vertex slope j) (p.vertex slope (j+1)) u=
      (1+(p.radius:ℝ)*(PeripheralSquare.signedQuarter (p.turns slope) j u).1,
       1+(p.radius:ℝ)*(PeripheralSquare.signedQuarter (p.turns slope) j u).2,
       (p.bottom:ℝ)+((j:ℝ)+u)/(4*(p.turns slope).natAbs)*(p.top-p.bottom)) := by
  have ha := vertex_cast p slope j
  have hb := vertex_cast p slope (j+1)
  change interpolate (p.vertex slope j) (p.vertex slope (j+1)) u=_
  unfold interpolate
  have hax := congrArg Prod.fst ha
  have hay := congrArg (fun q : PeripheralIdentification.Space => q.2.1) ha
  have haz := congrArg (fun q : PeripheralIdentification.Space => q.2.2) ha
  have hbx := congrArg Prod.fst hb
  have hby := congrArg (fun q : PeripheralIdentification.Space => q.2.1) hb
  have hbz := congrArg (fun q : PeripheralIdentification.Space => q.2.2) hb
  dsimp [pointCast] at hax hay haz hbx hby hbz
  rw [hax,hay,haz,hbx,hby,hbz,PeripheralSquare.signedQuarter_vertices]
  push_cast
  apply Prod.ext
  · dsimp; ring
  · apply Prod.ext <;> dsimp <;> ring

/-- Local certificate fields bind to the actual rational helix constructor;
no equality of whole curves or asserted slope is a hypothesis. -/
theorem source_on_helix (p : Peripheral) (d : PeripheralIdentification.Data)
    (chart : d.Chart) (initial : d.initialLinking=p.initialLinking)
    (radius : d.radius=(p.radius:ℝ)) (bottom : d.bottom=(p.bottom:ℝ))
    (top : d.top=(p.top:ℝ)) (slope : ℤ) (hne : p.turns slope≠0)
    (j : ℕ) (hj : j<PeripheralHelix.edges (p.turns slope))
    (u : ℝ) (hu : 0 ≤ u ∧ u<1) :
    d.source slope
      ((d.patch.lo+(((j:ℝ)+u)/(PeripheralHelix.edges (p.turns slope):ℝ))*
        (d.patch.hi-d.patch.lo):ℝ):PeripheralTorus.Circle)=
      interpolate (p.vertex slope j) (p.vertex slope (j+1)) u := by
  have h := d.source_on_segment chart slope
    (by simpa [initial,Peripheral.turns] using hne) j
    (by simpa [initial,Peripheral.turns] using hj) u hu
  rw [helix_edge p]
  simpa [initial,Peripheral.turns,radius,bottom,top,PeripheralHelix.edges] using h

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.SharedGeometry.helix_edge
#print axioms JonesRec.SkeinUV.SharedGeometry.source_on_helix
