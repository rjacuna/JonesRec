import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node76_num (v N Y Z : K) : p166 v N Y Z = (p166 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p166 p166part0 p166part1 p166part2 p166part3
  ring

#print axioms node76_num

theorem node76_den (v N Y Z : K) : p167 v N Y Z = (p167 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p167 p167part0 p167part1 p167part2
  ring

#print axioms node76_den

theorem node78_num (v N Y Z : K) : (p166 v N Y Z)*(p169 v N Y Z) = (p170 v N Y Z)*(p18 v N Y Z) := by
  unfold p166 p169 p170 p18 p166part0 p166part1 p166part2 p166part3 p170part0 p170part1 p170part2 p170part3
  ring

#print axioms node78_num

theorem node78_den (v N Y Z : K) : (p167 v N Y Z)*(p1 v N Y Z) = (p171 v N Y Z)*(p18 v N Y Z) := by
  unfold p1 p167 p171 p18 p167part0 p167part1 p167part2 p171part0 p171part1 p171part2
  ring

#print axioms node78_den

theorem node79_num (v N Y Z : K) : (p160 v N Y Z)*(p171 v N Y Z)+(p170 v N Y Z)*(p161 v N Y Z) = (p174 v N Y Z)*(p161 v N Y Z) := by
  unfold p160 p161 p170 p171 p174 p160part0 p160part1 p160part2 p160part3 p160part4 p160part5 p160part6 p161part0 p161part1 p161part2 p170part0 p170part1 p170part2 p170part3 p171part0 p171part1 p171part2 p174part0 p174part1 p174part2 p174part3 p174part4 p174part5 p174part6 p174part7 p174part8 p174part9 p174part10
  ring

#print axioms node79_num

theorem node79_den (v N Y Z : K) : (p161 v N Y Z)*(p171 v N Y Z) = (p171 v N Y Z)*(p161 v N Y Z) := by
  unfold p161 p171 p161part0 p161part1 p161part2 p171part0 p171part1 p171part2
  ring

#print axioms node79_den

theorem node80_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node80_num

theorem node80_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node80_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
