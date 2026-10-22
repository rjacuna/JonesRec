import JonesRec.SkeinUV.AffineRacahGuards

/-! The universal finite-sum theorem has no eight-step assumption. This
explicit ten-term interval also exercises the uncapped Python runtime. -/
namespace JonesRec.SkeinUV.AffineRacah

def tenTermInput : Input :=
  ⟨Label.constant 18, Label.constant 18, Label.constant 18,
   Label.constant 18, Label.constant 18, Label.constant 18⟩

def tenTermBounds : Bounds tenTermInput where
  lo := Label.constant 27
  hi := Label.constant 36
  count := 9
  lo_mem := by decide
  hi_mem := by decide
  lower := by
    intro l hl
    norm_num [tenTermInput, Input.low, Label.add, Label.half, Label.constant] at hl
    subst l
    norm_num [sub, Label.add, Label.neg, Label.constant, Label.LexNonnegative]
  upper := by
    intro h hh
    norm_num [tenTermInput, Input.high, Label.add, Label.half, Label.constant] at hh
    subst h
    norm_num [sub, Label.add, Label.neg, Label.constant, Label.LexNonnegative]
  span := rfl

example : (programs tenTermInput tenTermBounds).length = 10 := by
  simp [programs, tenTermBounds]

example (a b : ℤ) : tenTermBounds.Chamber a b := by
  constructor
  · intro l hl
    norm_num [tenTermInput, Input.low, Label.add, Label.half, Label.constant] at hl
    subst l
    norm_num [tenTermBounds, Label.evaluate_constant, Label.evaluate, Label.constant]
  · intro h hh
    norm_num [tenTermInput, Input.high, Label.add, Label.half, Label.constant] at hh
    subst h
    norm_num [tenTermBounds, Label.evaluate_constant, Label.evaluate, Label.constant]

end JonesRec.SkeinUV.AffineRacah
#print axioms JonesRec.SkeinUV.AffineRacah.tenTermBounds
