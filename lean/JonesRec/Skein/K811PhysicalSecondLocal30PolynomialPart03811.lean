import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node16_num (v N Y Z : K) : (p25 v N Y Z)*(p33 v N Y Z)+(p32 v N Y Z)*(p26 v N Y Z) = (p37 v N Y Z)*(p26 v N Y Z) := by
  unfold p25 p26 p32 p33 p37
  ring

#print axioms node16_num

theorem node16_den (v N Y Z : K) : (p26 v N Y Z)*(p33 v N Y Z) = (p33 v N Y Z)*(p26 v N Y Z) := by
  unfold p26 p33
  ring

#print axioms node16_den

theorem node17_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node17_num

theorem node17_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node17_den

theorem node18_num (v N Y Z : K) : (p1 v N Y Z)*(p31 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31
  ring

#print axioms node18_num

theorem node18_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node18_den

theorem node19_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p31 v N Y Z)*(p1 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p31
  ring

#print axioms node19_num

theorem node19_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node19_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
