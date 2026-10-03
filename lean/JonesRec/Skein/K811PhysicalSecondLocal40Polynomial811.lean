import JonesRec.Skein.K811PhysicalSecondLocal40Data811

/-! Generated from original selected local class exact DAG SHA256 2697e086c461671a53bc3e7957e151e825d272aba7ee009491b17a09018a2076. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal40Polynomial811
open K811PhysicalSecondLocal40Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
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

theorem node4_num (v N Y Z : K) : p8 v N Y Z = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p8
  ring

#print axioms node4_num

theorem node4_den (v N Y Z : K) : p9 v N Y Z = (p9 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p9
  ring

#print axioms node4_den

theorem node5_num (v N Y Z : K) : (p5 v N Y Z)*(p8 v N Y Z) = (p5 v N Y Z)*(p8 v N Y Z) := by
  unfold p5 p8
  ring

#print axioms node5_num

theorem node5_den (v N Y Z : K) : (p6 v N Y Z)*(p9 v N Y Z) = (p11 v N Y Z)*(p8 v N Y Z) := by
  unfold p11 p6 p8 p9
  ring

#print axioms node5_den

theorem node6_num (v N Y Z : K) : p15 v N Y Z = (p15 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p15
  ring

#print axioms node6_num

theorem node6_den (v N Y Z : K) : p16 v N Y Z = (p16 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p16
  ring

#print axioms node6_den

theorem node7_num (v N Y Z : K) : p18 v N Y Z = (p18 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p18
  ring

#print axioms node7_num

theorem node7_den (v N Y Z : K) : p19 v N Y Z = (p19 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p19
  ring

#print axioms node7_den

theorem node8_num (v N Y Z : K) : (p15 v N Y Z)*(p18 v N Y Z) = (p15 v N Y Z)*(p18 v N Y Z) := by
  unfold p15 p18
  ring

#print axioms node8_num

theorem node8_den (v N Y Z : K) : (p16 v N Y Z)*(p19 v N Y Z) = (p21 v N Y Z)*(p18 v N Y Z) := by
  unfold p16 p18 p19 p21
  ring

#print axioms node8_den

theorem node9_num (v N Y Z : K) : p25 v N Y Z = (p25 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p25
  ring

#print axioms node9_num

theorem node9_den (v N Y Z : K) : p26 v N Y Z = (p26 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p26
  ring

#print axioms node9_den

theorem node10_num (v N Y Z : K) : p28 v N Y Z = (p28 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p28
  ring

#print axioms node10_num

theorem node10_den (v N Y Z : K) : p29 v N Y Z = (p29 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p29
  ring

#print axioms node10_den

theorem node11_num (v N Y Z : K) : (p25 v N Y Z)*(p28 v N Y Z) = (p25 v N Y Z)*(p28 v N Y Z) := by
  unfold p25 p28
  ring

#print axioms node11_num

theorem node11_den (v N Y Z : K) : (p26 v N Y Z)*(p29 v N Y Z) = (p31 v N Y Z)*(p28 v N Y Z) := by
  unfold p26 p28 p29 p31
  ring

#print axioms node11_den

theorem node12_num (v N Y Z : K) : p35 v N Y Z = (p35 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p35
  ring

#print axioms node12_num

theorem node12_den (v N Y Z : K) : p36 v N Y Z = (p36 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p36
  ring

#print axioms node12_den

theorem node14_num (v N Y Z : K) : (p35 v N Y Z)*(p1 v N Y Z) = (p35 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p35
  ring

#print axioms node14_num

theorem node14_den (v N Y Z : K) : (p36 v N Y Z)*(p1 v N Y Z) = (p36 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p36
  ring

#print axioms node14_den

theorem node15_num (v N Y Z : K) : (p0 v N Y Z)*(p36 v N Y Z)+(p35 v N Y Z)*(p1 v N Y Z) = (p35 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p35 p36
  ring

#print axioms node15_num

theorem node15_den (v N Y Z : K) : (p1 v N Y Z)*(p36 v N Y Z) = (p36 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p36
  ring

#print axioms node15_den

theorem node16_num (v N Y Z : K) : p38 v N Y Z = (p38 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p38
  ring

#print axioms node16_num

theorem node16_den (v N Y Z : K) : p39 v N Y Z = (p39 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p39
  ring

#print axioms node16_den

theorem node18_num (v N Y Z : K) : (p38 v N Y Z)*(p41 v N Y Z) = (p42 v N Y Z)*(p18 v N Y Z) := by
  unfold p18 p38 p41 p42
  ring

#print axioms node18_num

theorem node18_den (v N Y Z : K) : (p39 v N Y Z)*(p1 v N Y Z) = (p43 v N Y Z)*(p18 v N Y Z) := by
  unfold p1 p18 p39 p43
  ring

#print axioms node18_den

theorem node19_num (v N Y Z : K) : (p35 v N Y Z)*(p43 v N Y Z)+(p42 v N Y Z)*(p36 v N Y Z) = (p46 v N Y Z)*(p36 v N Y Z) := by
  unfold p35 p36 p42 p43 p46
  ring

#print axioms node19_num

theorem node19_den (v N Y Z : K) : (p36 v N Y Z)*(p43 v N Y Z) = (p43 v N Y Z)*(p36 v N Y Z) := by
  unfold p36 p43
  ring

#print axioms node19_den

theorem node20_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node20_num

theorem node20_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node20_den

theorem node21_num (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node21_num

theorem node21_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node21_den

theorem node22_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1
  ring

#print axioms node22_num

theorem node22_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node22_den

theorem node23_num (v N Y Z : K) : (p46 v N Y Z)*(p1 v N Y Z) = (p46 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p46
  ring

#print axioms node23_num

theorem node23_den (v N Y Z : K) : (p43 v N Y Z)*(p1 v N Y Z) = (p43 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p43
  ring

#print axioms node23_den

theorem node24_num (v N Y Z : K) : p51 v N Y Z = (p51 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p51
  ring

#print axioms node24_num

theorem node24_den (v N Y Z : K) : p52 v N Y Z = (p52 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p52
  ring

#print axioms node24_den

theorem node25_num (v N Y Z : K) : (p46 v N Y Z)*(p51 v N Y Z) = (p54 v N Y Z)*(p56 v N Y Z) := by
  unfold p46 p51 p54 p56
  ring

#print axioms node25_num

theorem node25_den (v N Y Z : K) : (p43 v N Y Z)*(p52 v N Y Z) = (p55 v N Y Z)*(p56 v N Y Z) := by
  unfold p43 p52 p55 p56 p55part0 p55part1 p55part2
  ring

#print axioms node25_den

theorem node27_num (v N Y Z : K) : (p35 v N Y Z)*(p1 v N Y Z) = (p35 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p35
  ring

#print axioms node27_num

theorem node27_den (v N Y Z : K) : (p36 v N Y Z)*(p1 v N Y Z) = (p36 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p36
  ring

#print axioms node27_den

theorem node28_num (v N Y Z : K) : (p0 v N Y Z)*(p36 v N Y Z)+(p35 v N Y Z)*(p1 v N Y Z) = (p35 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p35 p36
  ring

#print axioms node28_num

theorem node28_den (v N Y Z : K) : (p1 v N Y Z)*(p36 v N Y Z) = (p36 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p36
  ring

#print axioms node28_den

theorem node30_num (v N Y Z : K) : (p38 v N Y Z)*(p60 v N Y Z) = (p42 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p38 p42 p60
  ring

#print axioms node30_num

theorem node30_den (v N Y Z : K) : (p39 v N Y Z)*(p1 v N Y Z) = (p39 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p39
  ring

#print axioms node30_den

theorem node31_num (v N Y Z : K) : (p35 v N Y Z)*(p39 v N Y Z)+(p42 v N Y Z)*(p36 v N Y Z) = (p61 v N Y Z)*(p36 v N Y Z) := by
  unfold p35 p36 p39 p42 p61
  ring

#print axioms node31_num

theorem node31_den (v N Y Z : K) : (p36 v N Y Z)*(p39 v N Y Z) = (p39 v N Y Z)*(p36 v N Y Z) := by
  unfold p36 p39
  ring

#print axioms node31_den

theorem node32_num (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node32_num

theorem node32_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node32_den

theorem node33_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1
  ring

#print axioms node33_num

theorem node33_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node33_den

theorem node34_num (v N Y Z : K) : (p61 v N Y Z)*(p1 v N Y Z) = (p61 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p61
  ring

#print axioms node34_num

theorem node34_den (v N Y Z : K) : (p39 v N Y Z)*(p1 v N Y Z) = (p39 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p39
  ring

#print axioms node34_den

theorem factor3 (v N Y Z : K) : p3 v N Y Z = ((((f1 v N Y Z)^1*(f0 v N Y Z)^2)*((f2 v N Y Z)^1*(f3 v N Y Z)^1))*(((f8 v N Y Z)^1*(f9 v N Y Z)^1)*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 f8 f9 p3
  ring

#print axioms factor3

theorem factor6 (v N Y Z : K) : p6 v N Y Z = (((f0 v N Y Z)^6*(f1 v N Y Z)^9)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p6
  ring

#print axioms factor6

theorem factor9 (v N Y Z : K) : p9 v N Y Z = (f5 v N Y Z)^1 := by
  unfold f5 p9
  ring

#print axioms factor9

theorem factor16 (v N Y Z : K) : p16 v N Y Z = (((((16 : K)/(1 : K))*(f6 v N Y Z)^1)*((f0 v N Y Z)^4*(f1 v N Y Z)^7))*(((f2 v N Y Z)^1*(f3 v N Y Z)^1)*((f8 v N Y Z)^1*((f9 v N Y Z)^1*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f2 f3 f4 f6 f8 f9 p16
  ring

#print axioms factor16

theorem factor19 (v N Y Z : K) : p19 v N Y Z = (f7 v N Y Z)^1 := by
  unfold f7 p19
  ring

#print axioms factor19

theorem factor26 (v N Y Z : K) : p26 v N Y Z = ((((16 : K)/(1 : K))*((f6 v N Y Z)^1*(f0 v N Y Z)^4))*(((f1 v N Y Z)^9*(f8 v N Y Z)^1)*((f9 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f4 f6 f8 f9 p26
  ring

#print axioms factor26

theorem factor29 (v N Y Z : K) : p29 v N Y Z = (f7 v N Y Z)^2 := by
  unfold f7 p29
  ring

#print axioms factor29

theorem factor36 (v N Y Z : K) : p36 v N Y Z = ((((f6 v N Y Z)^1*(f1 v N Y Z)^1)*((f0 v N Y Z)^2*(f2 v N Y Z)^1))*(((f3 v N Y Z)^1*(f8 v N Y Z)^1)*((f9 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f6 f8 f9 p36
  ring

#print axioms factor36

theorem factor39 (v N Y Z : K) : p39 v N Y Z = ((((f6 v N Y Z)^1*(f1 v N Y Z)^3)*((f0 v N Y Z)^4*(f2 v N Y Z)^1))*(((f3 v N Y Z)^1*(f8 v N Y Z)^1)*((f9 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f6 f8 f9 p39
  ring

#print axioms factor39

theorem factor1 (v N Y Z : K) : p1 v N Y Z = 1 := by
  unfold p1
  ring

#print axioms factor1

theorem factor52 (v N Y Z : K) : p52 v N Y Z = ((((-1 : K)/(1 : K))*(f10 v N Y Z)^1)*((f11 v N Y Z)^1*(f7 v N Y Z)^2)) := by
  unfold f10 f11 f7 p52
  ring

#print axioms factor52

theorem factorCommon (v N Y Z : K) : p67 v N Y Z = ((((f0 v N Y Z)^4*(f1 v N Y Z)^5)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1)))*(((f5 v N Y Z)^1*(f6 v N Y Z)^1)*((f7 v N Y Z)^2*((f8 v N Y Z)^1*(f9 v N Y Z)^1)))) := by
  unfold f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 p67 p67part0 p67part1 p67part2 p67part3 p67part4
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p11 v N Y Z)*(p66 v N Y Z) = p67 v N Y Z := by
  unfold p11 p66 p67 p67part0 p67part1 p67part2 p67part3 p67part4
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p21 v N Y Z)*(p69 v N Y Z) = p67 v N Y Z := by
  unfold p21 p67 p69 p67part0 p67part1 p67part2 p67part3 p67part4
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : (p31 v N Y Z)*(p71 v N Y Z) = p67 v N Y Z := by
  unfold p31 p67 p71 p67part0 p67part1 p67part2 p67part3 p67part4
  ring

#print axioms common2

theorem common3 (v N Y Z : K) : (p55 v N Y Z)*(p73 v N Y Z) = p67 v N Y Z := by
  unfold p55 p67 p73 p55part0 p55part1 p55part2 p67part0 p67part1 p67part2 p67part3 p67part4
  ring

#print axioms common3

theorem common4 (v N Y Z : K) : (p39 v N Y Z)*(p75 v N Y Z) = p67 v N Y Z := by
  unfold p39 p67 p75 p67part0 p67part1 p67part2 p67part3 p67part4
  ring

#print axioms common4

theorem common5 (v N Y Z : K) : (p3 v N Y Z)*(p77 v N Y Z) = p67 v N Y Z := by
  unfold p3 p67 p77 p67part0 p67part1 p67part2 p67part3 p67part4
  ring

#print axioms common5

theorem cleared_sum (v N Y Z : K) : ((((p5 v N Y Z)*(p66 v N Y Z))+(((p15 v N Y Z)*(p69 v N Y Z))+((p25 v N Y Z)*(p71 v N Y Z))))+(((p54 v N Y Z)*(p73 v N Y Z))+(-((p61 v N Y Z)*(p75 v N Y Z))+-((p2 v N Y Z)*(p77 v N Y Z))))) = 0 := by
  unfold p15 p2 p25 p5 p54 p61 p66 p69 p71 p73 p75 p77
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal40Polynomial811
