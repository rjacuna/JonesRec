import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node64_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node64_num

theorem node64_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node64_den

theorem node65_num (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node65_num

theorem node65_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node65_den

theorem node66_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1
  ring

#print axioms node66_num

theorem node66_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node66_den

theorem node67_num (v N Y Z : K) : (p136 v N Y Z)*(p1 v N Y Z) = (p136 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p136
  ring

#print axioms node67_num

theorem node67_den (v N Y Z : K) : (p133 v N Y Z)*(p1 v N Y Z) = (p133 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p133
  ring

#print axioms node67_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
