import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node2_num (v N Y Z : K) : p2 v N Y Z = (p2 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p2
  ring

#print axioms node2_num

theorem node2_den (v N Y Z : K) : p3 v N Y Z = (p3 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p3
  ring

#print axioms node2_den

theorem node3_num (v N Y Z : K) : p5 v N Y Z = (p5 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p5
  ring

#print axioms node3_num

theorem node3_den (v N Y Z : K) : p6 v N Y Z = (p6 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p6
  ring

#print axioms node3_den

theorem node4_num (v N Y Z : K) : p8 v N Y Z = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p8
  ring

#print axioms node4_num

theorem node4_den (v N Y Z : K) : p9 v N Y Z = (p9 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p9
  ring

#print axioms node4_den

theorem node5_num (v N Y Z : K) : (p5 v N Y Z)*(p8 v N Y Z) = (p5 v N Y Z)*(p8 v N Y Z) := by
  unfold p5 p8
  ring

#print axioms node5_num

theorem node5_den (v N Y Z : K) : (p6 v N Y Z)*(p9 v N Y Z) = (p11 v N Y Z)*(p8 v N Y Z) := by
  unfold p11 p6 p8 p9
  ring

#print axioms node5_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
