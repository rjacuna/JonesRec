import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node56_num (v N Y Z : K) : (p113 v N Y Z)*(p1 v N Y Z) = (p113 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p113
  ring

#print axioms node56_num

theorem node56_den (v N Y Z : K) : (p114 v N Y Z)*(p31 v N Y Z) = (p119 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p114 p119 p31
  ring

#print axioms node56_den

theorem node57_num (v N Y Z : K) : (p113 v N Y Z)*(p95 v N Y Z) = (p121 v N Y Z)*(p99 v N Y Z) := by
  unfold p113 p121 p95 p99
  ring

#print axioms node57_num

theorem node57_den (v N Y Z : K) : (p119 v N Y Z)*(p69 v N Y Z) = (p122 v N Y Z)*(p99 v N Y Z) := by
  unfold p119 p122 p69 p99
  ring

#print axioms node57_den

theorem node58_num (v N Y Z : K) : p126 v N Y Z = (p126 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p126
  ring

#print axioms node58_num

theorem node58_den (v N Y Z : K) : p127 v N Y Z = (p127 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p127
  ring

#print axioms node58_den

theorem node59_num (v N Y Z : K) : (p126 v N Y Z)*(p1 v N Y Z) = (p126 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p126
  ring

#print axioms node59_num

theorem node59_den (v N Y Z : K) : (p127 v N Y Z)*(p1 v N Y Z) = (p127 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p127
  ring

#print axioms node59_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
