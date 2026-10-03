import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node48_num (v N Y Z : K) : (p103 v N Y Z)*(p1 v N Y Z) = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node48_num

theorem node48_den (v N Y Z : K) : (p104 v N Y Z)*(p1 v N Y Z) = (p104 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p104
  ring

#print axioms node48_den

theorem node49_num (v N Y Z : K) : (p0 v N Y Z)*(p104 v N Y Z)+(p103 v N Y Z)*(p1 v N Y Z) = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p103 p104
  ring

#print axioms node49_num

theorem node49_den (v N Y Z : K) : (p1 v N Y Z)*(p104 v N Y Z) = (p104 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p104
  ring

#print axioms node49_den

theorem node50_num (v N Y Z : K) : p106 v N Y Z = (p106 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p106
  ring

#print axioms node50_num

theorem node50_den (v N Y Z : K) : p107 v N Y Z = (p107 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p107
  ring

#print axioms node50_den

theorem node51_num (v N Y Z : K) : (p106 v N Y Z)*(p31 v N Y Z) = (p109 v N Y Z)*(p34 v N Y Z) := by
  unfold p106 p109 p31 p34
  ring

#print axioms node51_num

theorem node51_den (v N Y Z : K) : (p107 v N Y Z)*(p1 v N Y Z) = (p110 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p107 p110 p34
  ring

#print axioms node51_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
