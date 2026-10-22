import JonesRec.SkeinUV.AffineNorm
import Mathlib.Tactic.NormNum

namespace JonesRec.SkeinUV.AffineRat.Examples

def low : Label := ⟨2,0,-3⟩
def high : Label := ⟨2,0,1⟩

def ratio : Label →₀ ℤ where
  support := {low,high}
  toFun l := if l=low then -1 else if l=high then 1 else 0
  mem_support_toFun l := by
    have hne : high ≠ low := by decide
    by_cases hl : l=low
    · simp [hl, low, high]
    · by_cases hh : l=high <;> simp [hl,hh,hne]

theorem negative_minimum : lowest ratio (2,0) = -3 := by
  norm_num [lowest, offsets, fiber, ratio, key, low, high,
    Finset.filter_insert, Finset.filter_singleton]

theorem ratio_balanced : Balanced ratio := by
  intro k hk _
  have he : k=(2,0) := by simpa [keys, ratio, key, low, high] using hk
  subst k
  norm_num [fiber, ratio, key, low, high, Finset.filter_insert, Finset.filter_singleton]

theorem unbalanced_rejected : ¬ Balanced (Finsupp.single low 1) := by
  intro h
  have hk : (2,0) ∈ keys (Finsupp.single low 1) := by simp [keys, key, low]
  have hh := h (2,0) hk (by decide)
  norm_num [fiber, key, low, Finset.filter_singleton] at hh

example : (⟨2,4,-1⟩ : Label).SignAccepted := by
  norm_num [Label.SignAccepted, even_iff_two_dvd]
example : ¬ (⟨1,0,0⟩ : Label).SignAccepted := by
  norm_num [Label.SignAccepted, even_iff_two_dvd]

end JonesRec.SkeinUV.AffineRat.Examples

namespace JonesRec.SkeinUV.AffineNorm.Examples
open Tree

def aLabel : Label := ⟨1,0,0⟩
def bLabel : Label := ⟨0,1,0⟩
def outerArm : Label := aLabel.add bLabel.neg

/-- A genuine affine two-leaf tree: theta(a,a,2b)/Delta(2b). -/
def boundaryTree : Tree := .join outerArm bLabel bLabel (.leaf aLabel) (.leaf aLabel)

theorem boundary_supported (a b : ℤ) (hb : 0 ≤ b) (hab : b ≤ a) :
    boundaryTree.Supported a b := by
  norm_num [boundaryTree, Supported, Tree.color, outerArm, aLabel, bLabel,
    Label.add, Label.neg, Label.evaluate]
  omega

theorem boundary_root (a b : ℤ) : boundaryTree.color.evaluate a b = 2*b := by
  simp [boundaryTree, Tree.color, bLabel, Label.evaluate, Label.add]

/-- The half-arm formula used by production recovers its original affine arms. -/
example : Program.theta aLabel aLabel (bLabel.add bLabel) =
    Program.thetaArms outerArm bLabel bLabel := by
  have h : outerArm.add bLabel = aLabel := by
    simp [outerArm, aLabel, bLabel, Label.add, Label.neg]
  simpa [h] using Program.theta_of_arms outerArm bLabel bLabel

end JonesRec.SkeinUV.AffineNorm.Examples
#print axioms JonesRec.SkeinUV.AffineRat.Examples.negative_minimum
#print axioms JonesRec.SkeinUV.AffineRat.Examples.ratio_balanced
#print axioms JonesRec.SkeinUV.AffineRat.Examples.unbalanced_rejected
#print axioms JonesRec.SkeinUV.AffineNorm.Examples.boundary_supported
