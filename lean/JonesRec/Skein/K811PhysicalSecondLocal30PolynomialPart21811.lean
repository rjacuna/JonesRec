import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node91_num (v N Y Z : K) : (p150 v N Y Z)*(p154 v N Y Z)+(p156 v N Y Z)*(p151 v N Y Z) = (p190 v N Y Z)*(p162 v N Y Z) := by
  unfold p150 p151 p154 p156 p162 p190 p150part0 p150part1 p150part2 p150part3 p151part0 p151part1 p151part2 p154part0 p154part1 p154part2 p156part0 p156part1 p156part2 p156part3 p162part0 p162part1 p162part2 p190part0 p190part1 p190part2 p190part3 p190part4 p190part5 p190part6
  ring

#print axioms node91_num

theorem node91_den (v N Y Z : K) : (p151 v N Y Z)*(p154 v N Y Z) = (p191 v N Y Z)*(p162 v N Y Z) := by
  unfold p151 p154 p162 p191 p151part0 p151part1 p151part2 p154part0 p154part1 p154part2 p162part0 p162part1 p162part2 p191part0 p191part1 p191part2
  ring

#print axioms node91_den

theorem node93_num (v N Y Z : K) : (p166 v N Y Z)*(p195 v N Y Z) = (p170 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p166 p170 p195 p166part0 p166part1 p166part2 p166part3 p170part0 p170part1 p170part2 p170part3
  ring

#print axioms node93_num

theorem node93_den (v N Y Z : K) : (p167 v N Y Z)*(p1 v N Y Z) = (p167 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p167 p167part0 p167part1 p167part2
  ring

#print axioms node93_den

theorem node94_num (v N Y Z : K) : (p190 v N Y Z)*(p167 v N Y Z)+(p170 v N Y Z)*(p191 v N Y Z) = (p196 v N Y Z)*(p191 v N Y Z) := by
  unfold p167 p170 p190 p191 p196 p167part0 p167part1 p167part2 p170part0 p170part1 p170part2 p170part3 p190part0 p190part1 p190part2 p190part3 p190part4 p190part5 p190part6 p191part0 p191part1 p191part2 p196part0 p196part1 p196part2 p196part3 p196part4 p196part5 p196part6 p196part7 p196part8 p196part9 p196part10
  ring

#print axioms node94_num

theorem node94_den (v N Y Z : K) : (p191 v N Y Z)*(p167 v N Y Z) = (p167 v N Y Z)*(p191 v N Y Z) := by
  unfold p167 p191 p167part0 p167part1 p167part2 p191part0 p191part1 p191part2
  ring

#print axioms node94_den

theorem node95_num (v N Y Z : K) : (p1 v N Y Z)*(p189 v N Y Z) = (p189 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p189
  ring

#print axioms node95_num

theorem node95_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node95_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
