import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node36_num (v N Y Z : K) : (p77 v N Y Z)*(p1 v N Y Z) = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p77
  ring

#print axioms node36_num

theorem node36_den (v N Y Z : K) : (p78 v N Y Z)*(p1 v N Y Z) = (p78 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p78
  ring

#print axioms node36_den

theorem node37_num (v N Y Z : K) : (p0 v N Y Z)*(p78 v N Y Z)+(p77 v N Y Z)*(p1 v N Y Z) = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p77 p78
  ring

#print axioms node37_num

theorem node37_den (v N Y Z : K) : (p1 v N Y Z)*(p78 v N Y Z) = (p78 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p78
  ring

#print axioms node37_den

theorem node38_num (v N Y Z : K) : p80 v N Y Z = (p80 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p80
  ring

#print axioms node38_num

theorem node38_den (v N Y Z : K) : p81 v N Y Z = (p81 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p81
  ring

#print axioms node38_den

theorem node39_num (v N Y Z : K) : (p80 v N Y Z)*(p31 v N Y Z) = (p83 v N Y Z)*(p34 v N Y Z) := by
  unfold p31 p34 p80 p83
  ring

#print axioms node39_num

theorem node39_den (v N Y Z : K) : (p81 v N Y Z)*(p1 v N Y Z) = (p84 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p34 p81 p84
  ring

#print axioms node39_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
