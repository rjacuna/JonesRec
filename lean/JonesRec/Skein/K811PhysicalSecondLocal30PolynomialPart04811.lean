import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node20_num (v N Y Z : K) : (p37 v N Y Z)*(p1 v N Y Z) = (p37 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p37
  ring

#print axioms node20_num

theorem node20_den (v N Y Z : K) : (p33 v N Y Z)*(p31 v N Y Z) = (p41 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31 p33 p41
  ring

#print axioms node20_den

theorem node21_num (v N Y Z : K) : p43 v N Y Z = (p43 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p43
  ring

#print axioms node21_num

theorem node21_den (v N Y Z : K) : p44 v N Y Z = (p44 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p44
  ring

#print axioms node21_den

theorem node22_num (v N Y Z : K) : (p37 v N Y Z)*(p43 v N Y Z) = (p46 v N Y Z)*(p48 v N Y Z) := by
  unfold p37 p43 p46 p48
  ring

#print axioms node22_num

theorem node22_den (v N Y Z : K) : (p41 v N Y Z)*(p44 v N Y Z) = (p47 v N Y Z)*(p48 v N Y Z) := by
  unfold p41 p44 p47 p48 p47part0 p47part1 p47part2
  ring

#print axioms node22_den

theorem node23_num (v N Y Z : K) : p52 v N Y Z = (p52 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p52
  ring

#print axioms node23_num

theorem node23_den (v N Y Z : K) : p53 v N Y Z = (p53 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p53
  ring

#print axioms node23_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
