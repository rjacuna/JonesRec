import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node60_num (v N Y Z : K) : (p0 v N Y Z)*(p127 v N Y Z)+(p126 v N Y Z)*(p1 v N Y Z) = (p126 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p126 p127
  ring

#print axioms node60_num

theorem node60_den (v N Y Z : K) : (p1 v N Y Z)*(p127 v N Y Z) = (p127 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p127
  ring

#print axioms node60_den

theorem node61_num (v N Y Z : K) : p129 v N Y Z = (p129 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p129
  ring

#print axioms node61_num

theorem node61_den (v N Y Z : K) : p130 v N Y Z = (p130 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p130
  ring

#print axioms node61_den

theorem node62_num (v N Y Z : K) : (p129 v N Y Z)*(p31 v N Y Z) = (p132 v N Y Z)*(p34 v N Y Z) := by
  unfold p129 p132 p31 p34
  ring

#print axioms node62_num

theorem node62_den (v N Y Z : K) : (p130 v N Y Z)*(p1 v N Y Z) = (p133 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p130 p133 p34
  ring

#print axioms node62_den

theorem node63_num (v N Y Z : K) : (p126 v N Y Z)*(p133 v N Y Z)+(p132 v N Y Z)*(p127 v N Y Z) = (p136 v N Y Z)*(p127 v N Y Z) := by
  unfold p126 p127 p132 p133 p136
  ring

#print axioms node63_num

theorem node63_den (v N Y Z : K) : (p127 v N Y Z)*(p133 v N Y Z) = (p133 v N Y Z)*(p127 v N Y Z) := by
  unfold p127 p133
  ring

#print axioms node63_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
