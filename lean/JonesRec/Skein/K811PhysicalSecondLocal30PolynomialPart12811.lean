import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node52_num (v N Y Z : K) : (p103 v N Y Z)*(p110 v N Y Z)+(p109 v N Y Z)*(p104 v N Y Z) = (p113 v N Y Z)*(p115 v N Y Z) := by
  unfold p103 p104 p109 p110 p113 p115
  ring

#print axioms node52_num

theorem node52_den (v N Y Z : K) : (p104 v N Y Z)*(p110 v N Y Z) = (p114 v N Y Z)*(p115 v N Y Z) := by
  unfold p104 p110 p114 p115
  ring

#print axioms node52_den

theorem node53_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node53_num

theorem node53_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node53_den

theorem node54_num (v N Y Z : K) : (p1 v N Y Z)*(p31 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31
  ring

#print axioms node54_num

theorem node54_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node54_den

theorem node55_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p31 v N Y Z)*(p1 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p31
  ring

#print axioms node55_num

theorem node55_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node55_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
