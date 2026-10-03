import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node44_num (v N Y Z : K) : (p87 v N Y Z)*(p1 v N Y Z) = (p87 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p87
  ring

#print axioms node44_num

theorem node44_den (v N Y Z : K) : (p88 v N Y Z)*(p31 v N Y Z) = (p93 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31 p88 p93
  ring

#print axioms node44_den

theorem node45_num (v N Y Z : K) : p95 v N Y Z = (p95 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p95
  ring

#print axioms node45_num

theorem node45_den (v N Y Z : K) : p69 v N Y Z = (p69 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p69
  ring

#print axioms node45_den

theorem node46_num (v N Y Z : K) : (p87 v N Y Z)*(p95 v N Y Z) = (p97 v N Y Z)*(p99 v N Y Z) := by
  unfold p87 p95 p97 p99 p97part0 p97part1 p97part2
  ring

#print axioms node46_num

theorem node46_den (v N Y Z : K) : (p93 v N Y Z)*(p69 v N Y Z) = (p98 v N Y Z)*(p99 v N Y Z) := by
  unfold p69 p93 p98 p99
  ring

#print axioms node46_den

theorem node47_num (v N Y Z : K) : p103 v N Y Z = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node47_num

theorem node47_den (v N Y Z : K) : p104 v N Y Z = (p104 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p104
  ring

#print axioms node47_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
