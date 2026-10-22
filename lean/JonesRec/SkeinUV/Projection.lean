import Mathlib.Tactic

/-! Exact rational projection used by `skein2disk.seg_intersection` and
`punctured_fusion.compile_morse`. These statements concern the supplied
polygon; they do not identify its knot type or a peripheral slope. -/
namespace JonesRec.SkeinUV.Projection

abbrev Point := ℚ × ℚ

def det (a b : Point) : ℚ := a.1*b.2-a.2*b.1
def difference (a b : Point) : Point := (a.1-b.1,a.2-b.2)
def along (a b : Point) (t : ℚ) : Point :=
  (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2))
def denominator (p q r s : Point) := det (difference q p) (difference s r)
def firstParameter (p q r s : Point) := det (difference r p) (difference s r)/denominator p q r s
def secondParameter (p q r s : Point) := det (difference r p) (difference q p)/denominator p q r s

/-- Literal open-segment intersection rule, including parallel rejection. -/
def intersection (p q r s : Point) : Option Point :=
  if denominator p q r s = 0 then none else
  if 0 < firstParameter p q r s ∧ firstParameter p q r s < 1 ∧
      0 < secondParameter p q r s ∧ secondParameter p q r s < 1 then
    some (along p q (firstParameter p q r s)) else none

theorem parameter_equations (p q r s : Point) (h : denominator p q r s ≠ 0) :
    along p q (firstParameter p q r s) = along r s (secondParameter p q r s) := by
  have ht : firstParameter p q r s * denominator p q r s =
      det (difference r p) (difference s r) := div_mul_cancel₀ _ h
  have hu : secondParameter p q r s * denominator p q r s =
      det (difference r p) (difference q p) := div_mul_cancel₀ _ h
  apply Prod.ext
  · apply (mul_right_inj' h).mp
    change denominator p q r s * (p.1+firstParameter p q r s*(q.1-p.1)) =
      denominator p q r s * (r.1+secondParameter p q r s*(s.1-r.1))
    calc
      _ = denominator p q r s*p.1 + (q.1-p.1)*(firstParameter p q r s*denominator p q r s) := by ring
      _ = denominator p q r s*p.1 + (q.1-p.1)*det (difference r p) (difference s r) := by rw [ht]
      _ = denominator p q r s*r.1 + (s.1-r.1)*det (difference r p) (difference q p) := by dsimp [denominator,det,difference]; ring
      _ = _ := by rw [← hu]; ring
  · apply (mul_right_inj' h).mp
    change denominator p q r s * (p.2+firstParameter p q r s*(q.2-p.2)) =
      denominator p q r s * (r.2+secondParameter p q r s*(s.2-r.2))
    calc
      _ = denominator p q r s*p.2 + (q.2-p.2)*(firstParameter p q r s*denominator p q r s) := by ring
      _ = denominator p q r s*p.2 + (q.2-p.2)*det (difference r p) (difference s r) := by rw [ht]
      _ = denominator p q r s*r.2 + (s.2-r.2)*det (difference r p) (difference q p) := by dsimp [denominator,det,difference]; ring
      _ = _ := by rw [← hu]; ring

/-- An intersection determines both parameters uniquely whenever the two
projected directions are transverse. -/
theorem parameters_unique (p q r s : Point) (t u : ℚ)
    (h : denominator p q r s ≠ 0) (he : along p q t=along r s u) :
    t=firstParameter p q r s ∧ u=secondParameter p q r s := by
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp [along] at hx hy
  constructor
  · apply (eq_div_iff h).2
    dsimp [denominator,det,difference]
    linear_combination (s.2-r.2)*hx - (s.1-r.1)*hy
  · apply (eq_div_iff h).2
    dsimp [denominator,det,difference]
    linear_combination (q.2-p.2)*hx - (q.1-p.1)*hy

/-- Exact soundness and completeness; no intersection certificate is supplied
by the caller. Parallel/collinear configurations are excluded by transversality. -/
theorem intersection_iff (p q r s z : Point) (h : denominator p q r s ≠ 0) :
    intersection p q r s=some z ↔
      ∃ t u : ℚ, 0<t ∧ t<1 ∧ 0<u ∧ u<1 ∧ along p q t=z ∧ along r s u=z := by
  simp only [intersection,if_neg h]
  split_ifs with hi
  · constructor
    · intro hz
      cases Option.some.inj hz
      exact ⟨_,_,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,rfl,(parameter_equations p q r s h).symm⟩
    · rintro ⟨t,u,_,_,_,_,ht,hu⟩
      obtain ⟨rfl,rfl⟩ := parameters_unique p q r s t u h (ht.trans hu.symm)
      exact congrArg some ht
  · constructor
    · intro hz; cases hz
    · rintro ⟨t,u,ht0,ht1,hu0,hu1,ht,hu⟩
      obtain ⟨rfl,rfl⟩ := parameters_unique p q r s t u h (ht.trans hu.symm)
      exact (hi ⟨ht0,ht1,hu0,hu1⟩).elim

/-- Match the signed determinant expressions in the Python source verbatim. -/
theorem source_formulas (p q r s : Point) :
    denominator p q r s=(p.1-q.1)*(r.2-s.2)-(p.2-q.2)*(r.1-s.1) ∧
    firstParameter p q r s=((p.1-r.1)*(r.2-s.2)-(p.2-r.2)*(r.1-s.1))/denominator p q r s ∧
    secondParameter p q r s=(-((p.1-q.1)*(p.2-r.2)-(p.2-q.2)*(p.1-r.1)))/denominator p q r s := by
  dsimp [denominator,firstParameter,secondParameter,det,difference]
  constructor
  · ring
  constructor <;> congr 1 <;> ring

abbrev SpatialPoint := ℚ × ℚ × ℚ

def project (p : SpatialPoint) : Point := (p.1,p.2.2)
def spatialAlong (p q : SpatialPoint) (t : ℚ) : SpatialPoint :=
  (p.1+t*(q.1-p.1),p.2.1+t*(q.2.1-p.2.1),p.2.2+t*(q.2.2-p.2.2))

def atHeight (p q : SpatialPoint) (z : ℚ) : SpatialPoint :=
  spatialAlong p q ((z-p.2.2)/(q.2.2-p.2.2))

theorem atHeight_height (p q : SpatialPoint) (z : ℚ) (h : q.2.2≠p.2.2) :
    (atHeight p q z).2.2=z := by
  dsimp [atHeight,spatialAlong]
  field_simp
  <;> nlinarith

theorem projected_spatialAlong (p q : SpatialPoint) (t : ℚ) :
    project (spatialAlong p q t)=along (project p) (project q) t := rfl

theorem crossing_height_parameters (p q r s z : SpatialPoint)
    (hp : q.2.2≠p.2.2) (hr : s.2.2≠r.2.2)
    (hd : denominator (project p) (project q) (project r) (project s)≠0)
    (hi : intersection (project p) (project q) (project r) (project s)=some (project z)) :
    project (atHeight p q z.2.2)=project z ∧ project (atHeight r s z.2.2)=project z := by
  obtain ⟨t,u,_,_,_,_,ht,hu⟩ := (intersection_iff _ _ _ _ _ hd).1 hi
  have htz := congrArg Prod.snd ht
  have huz := congrArg Prod.snd hu
  have et : (z.2.2-p.2.2)/(q.2.2-p.2.2)=t := by
    apply (div_eq_iff (sub_ne_zero.mpr hp)).2
    dsimp [along,project] at htz
    nlinarith
  have eu : (z.2.2-r.2.2)/(s.2.2-r.2.2)=u := by
    apply (div_eq_iff (sub_ne_zero.mpr hr)).2
    dsimp [along,project] at huz
    nlinarith
  simpa only [atHeight,et,eu,projected_spatialAlong] using And.intro ht hu

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.intersection_iff
#print axioms JonesRec.SkeinUV.Projection.crossing_height_parameters
