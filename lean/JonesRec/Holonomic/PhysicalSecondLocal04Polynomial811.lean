import JonesRec.Holonomic.PhysicalSecondLocal04Data811

/-! Generated from original selected local class exact DAG SHA256 13cb1ce28f9eed920cd43211db6d1efbfff87450a5a05630ebe25a73f9a84bc4. -/
namespace JonesRec.Holonomic.PhysicalSecondLocal04Polynomial811
open PhysicalSecondLocal04Data811
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem node2_num (v N Y Z : K) : p2 v N Y Z = (p2 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p2
  ring

#print axioms node2_num

theorem node2_den (v N Y Z : K) : p3 v N Y Z = (p3 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p3
  ring

#print axioms node2_den

theorem node3_num (v N Y Z : K) : p5 v N Y Z = (p5 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p5
  ring

#print axioms node3_num

theorem node3_den (v N Y Z : K) : p6 v N Y Z = (p6 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p6
  ring

#print axioms node3_den

theorem node4_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node4_num

theorem node4_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node4_den

theorem node5_num (v N Y Z : K) : (p5 v N Y Z)*(p1 v N Y Z) = (p5 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p5
  ring

#print axioms node5_num

theorem node5_den (v N Y Z : K) : (p6 v N Y Z)*(p1 v N Y Z) = (p6 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p6
  ring

#print axioms node5_den

theorem node6_num (v N Y Z : K) : p8 v N Y Z = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p8
  ring

#print axioms node6_num

theorem node6_den (v N Y Z : K) : p9 v N Y Z = (p9 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p9
  ring

#print axioms node6_den

theorem node7_num (v N Y Z : K) : p11 v N Y Z = (p11 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p11
  ring

#print axioms node7_num

theorem node7_den (v N Y Z : K) : p12 v N Y Z = (p12 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p12
  ring

#print axioms node7_den

theorem node8_num (v N Y Z : K) : (p8 v N Y Z)*(p11 v N Y Z) = (p8 v N Y Z)*(p11 v N Y Z) := by
  unfold p11 p8
  ring

#print axioms node8_num

theorem node8_den (v N Y Z : K) : (p9 v N Y Z)*(p12 v N Y Z) = (p14 v N Y Z)*(p11 v N Y Z) := by
  unfold p11 p12 p14 p9
  ring

#print axioms node8_den

theorem factor3 (v N Y Z : K) : p3 v N Y Z = (((f0 v N Y Z)^8*((f1 v N Y Z)^10*(f2 v N Y Z)^1))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 p3
  ring

#print axioms factor3

theorem factor6 (v N Y Z : K) : p6 v N Y Z = (((f0 v N Y Z)^10*(f1 v N Y Z)^14)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p6
  ring

#print axioms factor6

theorem factor1 (v N Y Z : K) : p1 v N Y Z = 1 := by
  unfold p1
  ring

#print axioms factor1

theorem factor9 (v N Y Z : K) : p9 v N Y Z = (((f0 v N Y Z)^12*(f1 v N Y Z)^18)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p9
  ring

#print axioms factor9

theorem factor12 (v N Y Z : K) : p12 v N Y Z = (f5 v N Y Z)^1 := by
  unfold f5 p12
  ring

#print axioms factor12

theorem factorCommon (v N Y Z : K) : p14 v N Y Z = (((f0 v N Y Z)^10*((f1 v N Y Z)^14*(f2 v N Y Z)^1))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 p14
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p6 v N Y Z)*(p12 v N Y Z) = p14 v N Y Z := by
  unfold p12 p14 p6
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p14 v N Y Z)*(p1 v N Y Z) = p14 v N Y Z := by
  unfold p1 p14
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : (p3 v N Y Z)*(p11 v N Y Z) = p14 v N Y Z := by
  unfold p11 p14 p3
  ring

#print axioms common2

theorem cleared_sum (v N Y Z : K) : (((p5 v N Y Z)*(p12 v N Y Z))+(((p8 v N Y Z)*(p1 v N Y Z))+-((p2 v N Y Z)*(p11 v N Y Z)))) = 0 := by
  unfold p1 p11 p12 p2 p5 p8
  ring

#print axioms cleared_sum
end JonesRec.Holonomic.PhysicalSecondLocal04Polynomial811
