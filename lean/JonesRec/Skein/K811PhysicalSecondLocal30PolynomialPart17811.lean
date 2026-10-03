import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node72_num (v N Y Z : K) : (p0 v N Y Z)*(p151 v N Y Z)+(p150 v N Y Z)*(p1 v N Y Z) = (p150 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p150 p151 p150part0 p150part1 p150part2 p150part3 p151part0 p151part1 p151part2
  ring

#print axioms node72_num

theorem node72_den (v N Y Z : K) : (p1 v N Y Z)*(p151 v N Y Z) = (p151 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p151 p151part0 p151part1 p151part2
  ring

#print axioms node72_den

theorem node73_num (v N Y Z : K) : p153 v N Y Z = (p153 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p153 p153part0 p153part1 p153part2 p153part3
  ring

#print axioms node73_num

theorem node73_den (v N Y Z : K) : p154 v N Y Z = (p154 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p154 p154part0 p154part1 p154part2
  ring

#print axioms node73_den

theorem node74_num (v N Y Z : K) : (p153 v N Y Z)*(p31 v N Y Z) = (p156 v N Y Z)*(p34 v N Y Z) := by
  unfold p153 p156 p31 p34 p153part0 p153part1 p153part2 p153part3 p156part0 p156part1 p156part2 p156part3
  ring

#print axioms node74_num

theorem node74_den (v N Y Z : K) : (p154 v N Y Z)*(p1 v N Y Z) = (p157 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p154 p157 p34 p154part0 p154part1 p154part2 p157part0 p157part1 p157part2
  ring

#print axioms node74_den

theorem node75_num (v N Y Z : K) : (p150 v N Y Z)*(p157 v N Y Z)+(p156 v N Y Z)*(p151 v N Y Z) = (p160 v N Y Z)*(p162 v N Y Z) := by
  unfold p150 p151 p156 p157 p160 p162 p150part0 p150part1 p150part2 p150part3 p151part0 p151part1 p151part2 p156part0 p156part1 p156part2 p156part3 p157part0 p157part1 p157part2 p160part0 p160part1 p160part2 p160part3 p160part4 p160part5 p160part6 p162part0 p162part1 p162part2
  ring

#print axioms node75_num

theorem node75_den (v N Y Z : K) : (p151 v N Y Z)*(p157 v N Y Z) = (p161 v N Y Z)*(p162 v N Y Z) := by
  unfold p151 p157 p161 p162 p151part0 p151part1 p151part2 p157part0 p157part1 p157part2 p161part0 p161part1 p161part2 p162part0 p162part1 p162part2
  ring

#print axioms node75_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
