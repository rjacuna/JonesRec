import JonesRec.SkeinUV.LiteratureInputs

/-! Exact whole-edge transport for the subdivisions made by slide_geometry.xyz.
Each piece stays on one rectangular face in one period. The certificate is
only interval inequalities; affine transport of its entire edge is proved. -/
namespace JonesRec.SkeinUV.PolygonTransport
open CylinderBoundary
noncomputable section
local instance : Fact (0 < (6 : ℝ)) := ⟨by norm_num⟩

def faceLo : Fin 4 → ℝ | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5
def faceHi : Fin 4 → ℝ | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 6
def faceMap : Fin 4 → ℝ → ℝ × ℝ
  | 0,s => (s,1) | 1,s => (2,3-s) | 2,s => (5-s,0) | 3,s => (0,s-5)

theorem circleMap_closed (s : ℝ) (h0 : 0 ≤ s) (h6 : s ≤ 6) :
    circleMap ((s:ℝ):CylinderBoundary.Circle)=sectionMap s := by
  by_cases h : s=6
  · subst s
    rw [AddCircle.coe_period]
    have hz := AddCircle.liftIco_zero_coe_apply (p := (6:ℝ)) (f := sectionMap)
      (show (0:ℝ)∈Set.Ico 0 6 by norm_num)
    unfold CylinderBoundary.circleMap
    convert hz using 1 <;> norm_num [sectionMap]
  · exact AddCircle.liftIco_zero_coe_apply ⟨h0,lt_of_le_of_ne h6 h⟩

theorem circleMap_face (f : Fin 4) (s : ℝ) (h : faceLo f ≤ s ∧ s ≤ faceHi f) :
    circleMap ((s:ℝ):CylinderBoundary.Circle)=faceMap f s := by
  have h0 : 0 ≤ s := by fin_cases f <;> simp_all [faceLo,faceHi] <;> linarith
  have h6 : s ≤ 6 := by fin_cases f <;> simp_all [faceLo,faceHi] <;> linarith
  rw [circleMap_closed s h0 h6]
  fin_cases f <;> dsimp [faceLo,faceHi] at h <;>
    dsimp [faceMap] <;> unfold sectionMap <;> split_ifs <;>
    first | rfl | (apply Prod.ext <;> dsimp <;> linarith)

theorem circle_period (s : ℝ) (k : ℤ) :
    ((s-6*k:ℝ):CylinderBoundary.Circle)=((s:ℝ):CylinderBoundary.Circle) := by
  have hk : (((6:ℝ)*k:ℝ):CylinderBoundary.Circle)=0 := by
    have he : (6:ℝ)*k=k • (6:ℝ) := by simp [zsmul_eq_mul]; ring
    rw [he,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [AddCircle.coe_sub,hk,sub_zero]

def blend2 (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)

def lift (depth : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1-depth)*p.1+3*depth,
   (1-depth)*(circleMap (p.2:CylinderBoundary.Circle)).1+depth,
   (1-depth)*(circleMap (p.2:CylinderBoundary.Circle)).2+depth/2)

def blend3 (a b : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2.1+t*b.2.1,(1-t)*a.2.2+t*b.2.2)

/-- Finite local inequalities checked after cutting at 0,2,3,5 modulo 6.
Neither a whole-curve equality nor an isotopy is a field. -/
structure Piece where
  a : ℝ × ℝ
  b : ℝ × ℝ
  period : ℤ
  face : Fin 4
  a_bounds : faceLo face ≤ a.2-6*period ∧ a.2-6*period ≤ faceHi face
  b_bounds : faceLo face ≤ b.2-6*period ∧ b.2-6*period ≤ faceHi face

theorem Piece.transport (p : Piece) (depth t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    lift depth (blend2 p.a p.b t)=blend3 (lift depth p.a) (lift depth p.b) t := by
  have hm : faceLo p.face ≤ (blend2 p.a p.b t).2-6*p.period ∧
      (blend2 p.a p.b t).2-6*p.period ≤ faceHi p.face := by
    dsimp [blend2]
    constructor <;> nlinarith [p.a_bounds.1,p.a_bounds.2,p.b_bounds.1,p.b_bounds.2,
      mul_nonneg ht.1 (sub_nonneg.mpr p.b_bounds.1),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr p.a_bounds.1),
      mul_nonneg ht.1 (sub_nonneg.mpr p.b_bounds.2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr p.a_bounds.2)]
  have ha := circleMap_face p.face _ p.a_bounds
  have hb := circleMap_face p.face _ p.b_bounds
  have hc := circleMap_face p.face _ hm
  rw [circle_period] at ha hb hc
  unfold lift
  rw [ha,hb,hc]
  generalize hf : p.face = f at *
  fin_cases f <;> simp [faceMap,blend2,blend3] <;>
    ring_nf <;> simp


end
end JonesRec.SkeinUV.PolygonTransport
#print axioms JonesRec.SkeinUV.PolygonTransport.Piece.transport

namespace JonesRec.SkeinUV.PolygonTransport
noncomputable section
local instance : Fact (0 < (6 : ℝ)) := ⟨by norm_num⟩

def residue (s : ℚ) : ℚ := s-6*(Int.floor (s/6):ℚ)
def sectionQ (s : ℚ) : ℚ × ℚ :=
  let r := residue s
  if r≤2 then (r,1) else if r≤3 then (2,3-r)
  else if r≤5 then (5-r,0) else (0,r-5)

def liftQ (depth : ℚ) (p : ℚ × ℚ) : ℚ × ℚ × ℚ :=
  ((1-depth)*p.1+3*depth,(1-depth)*(sectionQ p.2).1+depth,
    (1-depth)*(sectionQ p.2).2+depth/2)

theorem sectionQ_cast (s : ℚ) :
    (((sectionQ s).1:ℝ),((sectionQ s).2:ℝ))=
      CylinderBoundary.circleMap ((s:ℝ):CylinderBoundary.Circle) := by
  have h0 : (0:ℚ)≤residue s := by
    have h := Int.floor_le (s/6)
    dsimp [residue]; linarith
  have h6 : residue s<6 := by
    have h := Int.lt_floor_add_one (s/6)
    dsimp [residue]; linarith
  have hc : ((residue s:ℝ):CylinderBoundary.Circle)=((s:ℝ):CylinderBoundary.Circle) := by
    have he : (residue s:ℝ)=(s:ℝ)-6*(Int.floor (s/6):ℝ) := by simp [residue]
    rw [he,circle_period]
  rw [←hc,circleMap_closed _ (by exact_mod_cast h0) (by exact_mod_cast h6.le)]
  have h2 : ((residue s:ℝ)≤2) ↔ residue s≤2 := by norm_cast
  have h3 : ((residue s:ℝ)≤3) ↔ residue s≤3 := by norm_cast
  have h5 : ((residue s:ℝ)≤5) ↔ residue s≤5 := by norm_cast
  simp only [sectionQ,CylinderBoundary.sectionMap,h2,h3,h5]
  split_ifs <;> ext <;> push_cast <;> rfl

/-- The rational vertices passed to the runtime are the coordinates of the
same continuous cylinder map used in the topological transport. -/
theorem liftQ_cast (depth : ℚ) (p : ℚ × ℚ) :
    (((liftQ depth p).1:ℝ),((liftQ depth p).2.1:ℝ),((liftQ depth p).2.2:ℝ))=
      lift depth ((p.1:ℝ),(p.2:ℝ)) := by
  have h := sectionQ_cast p.2
  have hy := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  dsimp only at hy hz
  dsimp only [liftQ,lift]
  push_cast
  rw [hy,hz]

end
end JonesRec.SkeinUV.PolygonTransport
#print axioms JonesRec.SkeinUV.PolygonTransport.liftQ_cast

namespace JonesRec.SkeinUV.PolygonTransport
noncomputable section
abbrev Edge := (ℝ × ℝ) × (ℝ × ℝ)
def planarTrace (es : List Edge) : Set (ℝ × ℝ) :=
  {x | ∃ e∈es, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ blend2 e.1 e.2 t=x}
def spatialTrace (es : List Edge) (depth : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | ∃ e∈es, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    blend3 (lift depth e.1) (lift depth e.2) t=x}

def FaceValid (es : List Edge) : Prop :=
  ∀ e∈es, ∃ (k : ℤ) (f : Fin 4),
    (faceLo f ≤ e.1.2-6*k ∧ e.1.2-6*k ≤ faceHi f) ∧
    (faceLo f ≤ e.2.2-6*k ∧ e.2.2-6*k ≤ faceHi f)

/-- Global whole-path identity, simultaneously for all edges. Subdivision
changes parametrization but not the transported set. This applies equally to
the two complementary cut paths and the complete attaching boundary. -/
theorem path_transport (es : List Edge) (valid : FaceValid es) (depth : ℝ) :
    spatialTrace es depth=lift depth '' planarTrace es := by
  ext x
  constructor
  · rintro ⟨e,he,t,h0,h1,hx⟩
    obtain ⟨k,f,ha,hb⟩ := valid e he
    let p : Piece := ⟨e.1,e.2,k,f,ha,hb⟩
    refine ⟨blend2 e.1 e.2 t,⟨e,he,t,h0,h1,rfl⟩,?_⟩
    exact (p.transport depth t ⟨h0,h1⟩).trans hx
  · rintro ⟨y,⟨e,he,t,h0,h1,rfl⟩,hx⟩
    obtain ⟨k,f,ha,hb⟩ := valid e he
    let p : Piece := ⟨e.1,e.2,k,f,ha,hb⟩
    exact ⟨e,he,t,h0,h1,(p.transport depth t ⟨h0,h1⟩).symm.trans hx⟩

end
end JonesRec.SkeinUV.PolygonTransport
#print axioms JonesRec.SkeinUV.PolygonTransport.path_transport
