import JonesRec.Skein.K811PhysicalSecondLocal24Data811

/-! Generated from original selected local class exact DAG SHA256 246ef08bdb3c47385e83b660e8f665d1fd19f9a56b7e4e2d212b3d299b199b99. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal24Polynomial811
open K811PhysicalSecondLocal24Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem factorCommon (v N Y Z : K) : p1 v N Y Z = 1 := by
  unfold p1
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = p1 v N Y Z := by
  unfold p1
  ring

#print axioms common0

theorem cleared_sum (v N Y Z : K) : -((p0 v N Y Z)*(p1 v N Y Z)) = 0 := by
  unfold p0 p1
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal24Polynomial811
