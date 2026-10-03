import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node81_num (v N Y Z : K) : (p1 v N Y Z)*(p31 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31
  ring

#print axioms node81_num

theorem node81_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node81_den

theorem node82_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p31 v N Y Z)*(p1 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p31
  ring

#print axioms node82_num

theorem node82_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node82_den

theorem node83_num (v N Y Z : K) : (p174 v N Y Z)*(p1 v N Y Z) = (p174 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p174 p174part0 p174part1 p174part2 p174part3 p174part4 p174part5 p174part6 p174part7 p174part8 p174part9 p174part10
  ring

#print axioms node83_num

theorem node83_den (v N Y Z : K) : (p171 v N Y Z)*(p31 v N Y Z) = (p178 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p171 p178 p31 p171part0 p171part1 p171part2 p178part0 p178part1 p178part2
  ring

#print axioms node83_den

theorem node84_num (v N Y Z : K) : p180 v N Y Z = (p180 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p180
  ring

#print axioms node84_num

theorem node84_den (v N Y Z : K) : p181 v N Y Z = (p181 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p181
  ring

#print axioms node84_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
