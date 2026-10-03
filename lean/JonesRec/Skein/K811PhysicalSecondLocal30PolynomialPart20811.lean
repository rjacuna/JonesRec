import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node85_num (v N Y Z : K) : (p174 v N Y Z)*(p180 v N Y Z) = (p183 v N Y Z)*(p185 v N Y Z) := by
  unfold p174 p180 p183 p185 p174part0 p174part1 p174part2 p174part3 p174part4 p174part5 p174part6 p174part7 p174part8 p174part9 p174part10 p183part0 p183part1 p183part2 p183part3 p183part4 p183part5 p183part6 p183part7 p183part8 p183part9 p183part10 p183part11 p183part12 p183part13 p183part14 p183part15 p183part16 p183part17 p183part18 p183part19 p183part20 p183part21 p183part22 p183part23 p183part24
  ring

#print axioms node85_num

theorem node85_den (v N Y Z : K) : (p178 v N Y Z)*(p181 v N Y Z) = (p184 v N Y Z)*(p185 v N Y Z) := by
  unfold p178 p181 p184 p185 p178part0 p178part1 p178part2 p184part0 p184part1 p184part2 p184part3 p184part4 p184part5 p184part6 p184part7
  ring

#print axioms node85_den

theorem node87_num (v N Y Z : K) : (p150 v N Y Z)*(p1 v N Y Z) = (p150 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p150 p150part0 p150part1 p150part2 p150part3
  ring

#print axioms node87_num

theorem node87_den (v N Y Z : K) : (p151 v N Y Z)*(p1 v N Y Z) = (p151 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p151 p151part0 p151part1 p151part2
  ring

#print axioms node87_den

theorem node88_num (v N Y Z : K) : (p0 v N Y Z)*(p151 v N Y Z)+(p150 v N Y Z)*(p1 v N Y Z) = (p150 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p150 p151 p150part0 p150part1 p150part2 p150part3 p151part0 p151part1 p151part2
  ring

#print axioms node88_num

theorem node88_den (v N Y Z : K) : (p1 v N Y Z)*(p151 v N Y Z) = (p151 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p151 p151part0 p151part1 p151part2
  ring

#print axioms node88_den

theorem node90_num (v N Y Z : K) : (p153 v N Y Z)*(p189 v N Y Z) = (p156 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p153 p156 p189 p153part0 p153part1 p153part2 p153part3 p156part0 p156part1 p156part2 p156part3
  ring

#print axioms node90_num

theorem node90_den (v N Y Z : K) : (p154 v N Y Z)*(p1 v N Y Z) = (p154 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p154 p154part0 p154part1 p154part2
  ring

#print axioms node90_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
