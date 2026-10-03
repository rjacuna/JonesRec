import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node11_num (v N Y Z : K) : (p25 v N Y Z)*(p1 v N Y Z) = (p25 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p25
  ring

#print axioms node11_num

theorem node11_den (v N Y Z : K) : (p26 v N Y Z)*(p1 v N Y Z) = (p26 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p26
  ring

#print axioms node11_den

theorem node12_num (v N Y Z : K) : (p0 v N Y Z)*(p26 v N Y Z)+(p25 v N Y Z)*(p1 v N Y Z) = (p25 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p25 p26
  ring

#print axioms node12_num

theorem node12_den (v N Y Z : K) : (p1 v N Y Z)*(p26 v N Y Z) = (p26 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p26
  ring

#print axioms node12_den

theorem node13_num (v N Y Z : K) : p28 v N Y Z = (p28 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p28
  ring

#print axioms node13_num

theorem node13_den (v N Y Z : K) : p29 v N Y Z = (p29 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p29
  ring

#print axioms node13_den

theorem node15_num (v N Y Z : K) : (p28 v N Y Z)*(p31 v N Y Z) = (p32 v N Y Z)*(p34 v N Y Z) := by
  unfold p28 p31 p32 p34
  ring

#print axioms node15_num

theorem node15_den (v N Y Z : K) : (p29 v N Y Z)*(p1 v N Y Z) = (p33 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p29 p33 p34
  ring

#print axioms node15_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
