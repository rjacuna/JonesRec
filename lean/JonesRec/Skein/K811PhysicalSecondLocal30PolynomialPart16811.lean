import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node68_num (v N Y Z : K) : p141 v N Y Z = (p141 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p141
  ring

#print axioms node68_num

theorem node68_den (v N Y Z : K) : p142 v N Y Z = (p142 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p142
  ring

#print axioms node68_den

theorem node69_num (v N Y Z : K) : (p136 v N Y Z)*(p141 v N Y Z) = (p144 v N Y Z)*(p146 v N Y Z) := by
  unfold p136 p141 p144 p146
  ring

#print axioms node69_num

theorem node69_den (v N Y Z : K) : (p133 v N Y Z)*(p142 v N Y Z) = (p145 v N Y Z)*(p146 v N Y Z) := by
  unfold p133 p142 p145 p146 p145part0 p145part1 p145part2
  ring

#print axioms node69_den

theorem node70_num (v N Y Z : K) : p150 v N Y Z = (p150 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p150 p150part0 p150part1 p150part2 p150part3
  ring

#print axioms node70_num

theorem node70_den (v N Y Z : K) : p151 v N Y Z = (p151 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p151 p151part0 p151part1 p151part2
  ring

#print axioms node70_den

theorem node71_num (v N Y Z : K) : (p150 v N Y Z)*(p1 v N Y Z) = (p150 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p150 p150part0 p150part1 p150part2 p150part3
  ring

#print axioms node71_num

theorem node71_den (v N Y Z : K) : (p151 v N Y Z)*(p1 v N Y Z) = (p151 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p151 p151part0 p151part1 p151part2
  ring

#print axioms node71_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
