import Mathlib.Tactic

/-! Exact all-time correctness of the rectangular `block_loop` straightening
check in `punctured_fusion.certify_block_straightening`. The scalar can be
rational (the executable checker) or real (the geometric interpolation). -/
namespace JonesRec.SkeinUV.BlockStraightening
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Rectangle (K : Type*) where
  left : K
  right : K
  bottom : K
  top : K

namespace Rectangle

def Inside (r : Rectangle K) (x y : K) := r.left<x ∧ x<r.right ∧ r.bottom<y ∧ y<r.top

def Boundary (r : Rectangle K) (x y : K) :=
  ((x=r.left ∨ x=r.right) ∧ r.bottom≤y ∧ y≤r.top) ∨
  ((y=r.bottom ∨ y=r.top) ∧ r.left≤x ∧ x≤r.right)

def sameOutside (r : Rectangle K) (a b : K) :=
  (a<r.left ∧ b<r.left) ∨ (r.right<a ∧ r.right<b)

instance (r : Rectangle K) (a b : K) : Decidable (r.sameOutside a b) :=
  inferInstanceAs (Decidable ((a<r.left ∧ b<r.left) ∨ (r.right<a ∧ r.right<b)))

/-- Per-strand arithmetic check, with the horizontal edges included. -/
def checkPoint (r : Rectangle K) (before after y : K) : Option Bool :=
  if r.bottom<y ∧ y<r.top then
    if r.left<before ∧ before<r.right ∧ r.left<after ∧ after<r.right then some true
    else if r.sameOutside before after then some false else none
  else if y=r.bottom ∨ y=r.top then
    if r.sameOutside before after then some false else none
  else some false

def interpolate (a b t : K) := (1-t)*a+t*b

theorem interpolate_between (a b l u t : K) (ht : 0≤t ∧ t≤1)
    (ha : l<a ∧ a<u) (hb : l<b ∧ b<u) :
    l< interpolate a b t ∧ interpolate a b t<u := by
  have he : interpolate a b t=(1-t)*a+t*b := rfl
  by_cases hz : t=0
  · simp [interpolate,hz,ha]
  · have hp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hn : 0≤1-t := sub_nonneg.mpr ht.2
    constructor
    · nlinarith [mul_nonneg hn (sub_nonneg.mpr ha.1.le),mul_pos hp (sub_pos.mpr hb.1)]
    · nlinarith [mul_nonneg hn (sub_nonneg.mpr ha.2.le),mul_pos hp (sub_pos.mpr hb.2)]

theorem interpolate_outside (r : Rectangle K) (a b t : K) (ht : 0≤t ∧ t≤1)
    (h : r.sameOutside a b) : interpolate a b t<r.left ∨ r.right< interpolate a b t := by
  rcases h with h|h
  · left
    by_cases hz : t=0
    · simpa [interpolate,hz] using h.1
    · have hp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      have hn : 0≤1-t := sub_nonneg.mpr ht.2
      dsimp [interpolate]
      nlinarith [mul_nonneg hn (sub_nonneg.mpr h.1.le),mul_pos hp (sub_pos.mpr h.2)]
  · right
    by_cases hz : t=0
    · simpa [interpolate,hz] using h.1
    · have hp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      have hn : 0≤1-t := sub_nonneg.mpr ht.2
      dsimp [interpolate]
      nlinarith [mul_nonneg hn (sub_nonneg.mpr h.1.le),mul_pos hp (sub_pos.mpr h.2)]

/-- A successful per-point check proves both no contact with any of the four
loop edges and constant membership throughout the straightening. -/
theorem checkPoint_sound (r : Rectangle K) (hr : r.left<r.right ∧ r.bottom<r.top)
    (before after y : K) (selected : Bool)
    (h : r.checkPoint before after y=some selected) (t : K) (ht : 0≤t ∧ t≤1) :
    ¬r.Boundary (interpolate before after t) y ∧
      (r.Inside (interpolate before after t) y ↔ selected=true) := by
  have outside (hx : interpolate before after t<r.left ∨ r.right< interpolate before after t) :
      ¬r.Boundary (interpolate before after t) y ∧ ¬r.Inside (interpolate before after t) y := by
    constructor
    · intro hbound
      rcases hx with hx|hx <;>
        rcases hbound with ⟨he,_,_⟩|⟨he,_,_⟩ <;>
        rcases he with he|he <;> linarith [hr.1]
    · intro hi
      rcases hx with hx|hx <;> linarith [hi.1,hi.2.1]
  by_cases hy : r.bottom<y ∧ y<r.top
  · by_cases hx : r.left<before ∧ before<r.right ∧ r.left<after ∧ after<r.right
    · have hs : true=selected := by simpa [checkPoint,hy,hx] using h
      subst selected
      have hi := interpolate_between before after r.left r.right t ht ⟨hx.1,hx.2.1⟩ hx.2.2
      constructor
      · intro hbound
        rcases hbound with ⟨he,_,_⟩|⟨he,_,_⟩ <;> rcases he with he|he <;> linarith [hi.1,hi.2,hy.1,hy.2]
      · simp [Inside,hi.1,hi.2,hy.1,hy.2]
    · by_cases ho : r.sameOutside before after
      · have hs : false=selected := by simpa [checkPoint,hy,hx,ho] using h
        subst selected
        simpa using outside (interpolate_outside r before after t ht ho)
      · simp [checkPoint,hy,hx,ho] at h
  · by_cases hb : y=r.bottom ∨ y=r.top
    · by_cases ho : r.sameOutside before after
      · have hs : false=selected := by simpa [checkPoint,hy,hb,ho] using h
        subst selected
        simpa using outside (interpolate_outside r before after t ht ho)
      · simp [checkPoint,hy,hb,ho] at h
    · have hs : false=selected := by simpa [checkPoint,hy,hb] using h
      subst selected
      have hy' : y<r.bottom ∨ r.top<y := by
        push Not at hy
        rcases le_or_gt y r.bottom with hh|hh
        · exact Or.inl (lt_of_le_of_ne hh (by intro he; exact hb (Or.inl he)))
        · exact Or.inr (lt_of_le_of_ne (hy hh) (by intro he; exact hb (Or.inr he.symm)))
      simp only [Bool.false_eq_true,iff_false]
      constructor
      · intro hbound
        rcases hy' with hy'|hy' <;>
          rcases hbound with ⟨_,hb,ht⟩|⟨he,_,_⟩ <;>
          first | linarith | (rcases he with he|he <;> linarith)
      · intro hi
        rcases hy' with hy'|hy' <;> linarith [hi.2.2.1,hi.2.2.2]

/-- The per-coordinate conditions tested by the production helper: the two
strict selectors agree, unselected points in the vertical strip stay on one
outside side, and points on the horizontal edges do too. -/
def SourceAccepted (r : Rectangle K) (before after y : K) :=
  (r.Inside before y ↔ r.Inside after y) ∧
  ((r.bottom<y ∧ y<r.top) → ¬r.Inside before y → r.sameOutside before after) ∧
  ((y=r.bottom ∨ y=r.top) → r.sameOutside before after)

instance (r : Rectangle K) (a y : K) : Decidable (r.Inside a y) :=
  inferInstanceAs (Decidable (r.left<a ∧ a<r.right ∧ r.bottom<y ∧ y<r.top))

instance (r : Rectangle K) (a b y : K) : Decidable (r.SourceAccepted a b y) := by
  unfold SourceAccepted
  infer_instance

def sourcePointCheck (r : Rectangle K) (before after y : K) : Bool :=
  decide (r.SourceAccepted before after y)

theorem source_checkPoint (r : Rectangle K) (before after y : K)
    (h : r.sourcePointCheck before after y=true) :
    r.checkPoint before after y=some (decide (r.Inside before y)) := by
  have hg : r.SourceAccepted before after y := of_decide_eq_true h
  rcases hg with ⟨he,ho,hb⟩
  by_cases hy : r.bottom<y ∧ y<r.top
  · by_cases hi : r.Inside before y
    · have hj := he.mp hi
      simp [checkPoint,hy,hi,Inside,hi.1,hi.2.1,hj.1,hj.2.1]
    · have hs := ho hy hi
      have hx : ¬(r.left<before ∧ before<r.right ∧ r.left<after ∧ after<r.right) := by
        intro hx
        exact hi ⟨hx.1,hx.2.1,hy.1,hy.2⟩
      simp [checkPoint,hy,hx,hs,hi]
  · have hi : ¬r.Inside before y := by intro hi; exact hy ⟨hi.2.2.1,hi.2.2.2⟩
    by_cases he : y=r.bottom ∨ y=r.top
    · simp [checkPoint,hy,he,hb he,hi]
    · simp [checkPoint,hy,he,hi]

/-- No caller supplies a geometric straightening conclusion: it follows
from successful evaluation of the production arithmetic guards. -/
theorem sourcePointCheck_sound (r : Rectangle K) (hr : r.left<r.right ∧ r.bottom<r.top)
    (before after y : K) (h : r.sourcePointCheck before after y=true)
    (t : K) (ht : 0≤t ∧ t≤1) :
    ¬r.Boundary (interpolate before after t) y ∧
      (r.Inside (interpolate before after t) y ↔ r.Inside before y) := by
  simpa using checkPoint_sound r hr before after y _ (source_checkPoint r before after y h) t ht

end Rectangle

def productionRectangle : Rectangle K := ⟨1/4,23/4,1/4,7/4⟩

def realRectangle (r : Rectangle ℚ) : Rectangle ℝ :=
  ⟨r.left,r.right,r.bottom,r.top⟩

/-- Exact rational checks certify the geometric homotopy at every real time,
not only at rational sample times. -/
theorem rational_check_real_time (r : Rectangle ℚ) (hr : r.left<r.right ∧ r.bottom<r.top)
    (before after y : ℚ) (h : r.sourcePointCheck before after y=true)
    (t : ℝ) (ht : 0≤t ∧ t≤1) :
    ¬(realRectangle r).Boundary (Rectangle.interpolate (before:ℝ) (after:ℝ) t) y ∧
      ((realRectangle r).Inside (Rectangle.interpolate (before:ℝ) (after:ℝ) t) y ↔
        (realRectangle r).Inside before y) := by
  have hq : r.SourceAccepted before after y := of_decide_eq_true h
  have hreal : (realRectangle r).SourceAccepted before after y := by
    dsimp [Rectangle.SourceAccepted,Rectangle.Inside,Rectangle.sameOutside,realRectangle] at *
    exact_mod_cast hq
  have hbounds : (realRectangle r).left<(realRectangle r).right ∧
      (realRectangle r).bottom<(realRectangle r).top := by
    dsimp [realRectangle]
    exact_mod_cast hr
  exact Rectangle.sourcePointCheck_sound _ hbounds _ _ _ (decide_eq_true hreal) t ht

end JonesRec.SkeinUV.BlockStraightening
#print axioms JonesRec.SkeinUV.BlockStraightening.Rectangle.checkPoint_sound

#print axioms JonesRec.SkeinUV.BlockStraightening.Rectangle.sourcePointCheck_sound

#print axioms JonesRec.SkeinUV.BlockStraightening.rational_check_real_time
