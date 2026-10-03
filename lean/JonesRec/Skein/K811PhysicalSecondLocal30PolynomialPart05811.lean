import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node24_num (v N Y Z : K) : (p52 v N Y Z)*(p1 v N Y Z) = (p52 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p52
  ring

#print axioms node24_num

theorem node24_den (v N Y Z : K) : (p53 v N Y Z)*(p1 v N Y Z) = (p53 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p53
  ring

#print axioms node24_den

theorem node25_num (v N Y Z : K) : (p0 v N Y Z)*(p53 v N Y Z)+(p52 v N Y Z)*(p1 v N Y Z) = (p52 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p52 p53
  ring

#print axioms node25_num

theorem node25_den (v N Y Z : K) : (p1 v N Y Z)*(p53 v N Y Z) = (p53 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p53
  ring

#print axioms node25_den

theorem node26_num (v N Y Z : K) : p55 v N Y Z = (p55 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p55
  ring

#print axioms node26_num

theorem node26_den (v N Y Z : K) : p56 v N Y Z = (p56 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p56
  ring

#print axioms node26_den

theorem node27_num (v N Y Z : K) : (p55 v N Y Z)*(p31 v N Y Z) = (p58 v N Y Z)*(p34 v N Y Z) := by
  unfold p31 p34 p55 p58
  ring

#print axioms node27_num

theorem node27_den (v N Y Z : K) : (p56 v N Y Z)*(p1 v N Y Z) = (p59 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p34 p56 p59
  ring

#print axioms node27_den

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
