import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node40_num (v N Y Z : K) : (p77 v N Y Z)*(p84 v N Y Z)+(p83 v N Y Z)*(p78 v N Y Z) = (p87 v N Y Z)*(p89 v N Y Z) := by
  unfold p77 p78 p83 p84 p87 p89
  ring

#print axioms node40_num

theorem node40_den (v N Y Z : K) : (p78 v N Y Z)*(p84 v N Y Z) = (p88 v N Y Z)*(p89 v N Y Z) := by
  unfold p78 p84 p88 p89
  ring

#print axioms node40_den

theorem node41_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node41_num

theorem node41_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node41_den

theorem node42_num (v N Y Z : K) : (p1 v N Y Z)*(p31 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31
  ring

#print axioms node42_num

theorem node42_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node42_den

theorem node43_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p31 v N Y Z)*(p1 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p31
  ring

#print axioms node43_num

theorem node43_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node43_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
