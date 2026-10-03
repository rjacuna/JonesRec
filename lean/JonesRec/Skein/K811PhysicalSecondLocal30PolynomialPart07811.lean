import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node32_num (v N Y Z : K) : (p62 v N Y Z)*(p1 v N Y Z) = (p62 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p62
  ring

#print axioms node32_num

theorem node32_den (v N Y Z : K) : (p59 v N Y Z)*(p31 v N Y Z) = (p66 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31 p59 p66
  ring

#print axioms node32_den

theorem node33_num (v N Y Z : K) : p68 v N Y Z = (p68 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p68
  ring

#print axioms node33_num

theorem node33_den (v N Y Z : K) : p69 v N Y Z = (p69 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p69
  ring

#print axioms node33_den

theorem node34_num (v N Y Z : K) : (p62 v N Y Z)*(p68 v N Y Z) = (p71 v N Y Z)*(p73 v N Y Z) := by
  unfold p62 p68 p71 p73 p71part0 p71part1 p71part2
  ring

#print axioms node34_num

theorem node34_den (v N Y Z : K) : (p66 v N Y Z)*(p69 v N Y Z) = (p72 v N Y Z)*(p73 v N Y Z) := by
  unfold p66 p69 p72 p73
  ring

#print axioms node34_den

theorem node35_num (v N Y Z : K) : p77 v N Y Z = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p77
  ring

#print axioms node35_num

theorem node35_den (v N Y Z : K) : p78 v N Y Z = (p78 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p78
  ring

#print axioms node35_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
