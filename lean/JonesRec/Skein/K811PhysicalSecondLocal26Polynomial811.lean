import JonesRec.Skein.K811PhysicalSecondLocal26Data811

/-! Generated from original selected local class exact DAG SHA256 01c54b94629fd98d89418346fcf095285f5f620a71245a3950c4791c4d6dcb2e. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal26Polynomial811
open K811PhysicalSecondLocal26Data811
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

theorem node4_num (v N Y Z : K) : (p2 v N Y Z)*(p5 v N Y Z) = (p2 v N Y Z)*(p5 v N Y Z) := by
  unfold p2 p5
  ring

#print axioms node4_num

theorem node4_den (v N Y Z : K) : (p3 v N Y Z)*(p6 v N Y Z) = (p8 v N Y Z)*(p5 v N Y Z) := by
  unfold p3 p5 p6 p8
  ring

#print axioms node4_den

theorem node5_num (v N Y Z : K) : p12 v N Y Z = (p12 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p12
  ring

#print axioms node5_num

theorem node5_den (v N Y Z : K) : p13 v N Y Z = (p13 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p13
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

theorem node7_num (v N Y Z : K) : (p12 v N Y Z)*(p15 v N Y Z) = (p12 v N Y Z)*(p15 v N Y Z) := by
  unfold p12 p15
  ring

#print axioms node7_num

theorem node7_den (v N Y Z : K) : (p13 v N Y Z)*(p16 v N Y Z) = (p18 v N Y Z)*(p15 v N Y Z) := by
  unfold p13 p15 p16 p18
  ring

#print axioms node7_den

theorem node8_num (v N Y Z : K) : p22 v N Y Z = (p22 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p22
  ring

#print axioms node8_num

theorem node8_den (v N Y Z : K) : p23 v N Y Z = (p23 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p23
  ring

#print axioms node8_den

theorem node10_num (v N Y Z : K) : (p22 v N Y Z)*(p1 v N Y Z) = (p22 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p22
  ring

#print axioms node10_num

theorem node10_den (v N Y Z : K) : (p23 v N Y Z)*(p1 v N Y Z) = (p23 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p23
  ring

#print axioms node10_den

theorem node11_num (v N Y Z : K) : (p0 v N Y Z)*(p23 v N Y Z)+(p22 v N Y Z)*(p1 v N Y Z) = (p22 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p22 p23
  ring

#print axioms node11_num

theorem node11_den (v N Y Z : K) : (p1 v N Y Z)*(p23 v N Y Z) = (p23 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p23
  ring

#print axioms node11_den

theorem node12_num (v N Y Z : K) : p25 v N Y Z = (p25 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p25
  ring

#print axioms node12_num

theorem node12_den (v N Y Z : K) : p26 v N Y Z = (p26 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p26
  ring

#print axioms node12_den

theorem node14_num (v N Y Z : K) : (p25 v N Y Z)*(p28 v N Y Z) = (p29 v N Y Z)*(p5 v N Y Z) := by
  unfold p25 p28 p29 p5
  ring

#print axioms node14_num

theorem node14_den (v N Y Z : K) : (p26 v N Y Z)*(p1 v N Y Z) = (p30 v N Y Z)*(p5 v N Y Z) := by
  unfold p1 p26 p30 p5
  ring

#print axioms node14_den

theorem node15_num (v N Y Z : K) : (p22 v N Y Z)*(p30 v N Y Z)+(p29 v N Y Z)*(p23 v N Y Z) = (p33 v N Y Z)*(p23 v N Y Z) := by
  unfold p22 p23 p29 p30 p33
  ring

#print axioms node15_num

theorem node15_den (v N Y Z : K) : (p23 v N Y Z)*(p30 v N Y Z) = (p30 v N Y Z)*(p23 v N Y Z) := by
  unfold p23 p30
  ring

#print axioms node15_den

theorem node16_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node16_num

theorem node16_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node16_den

theorem node17_num (v N Y Z : K) : (p1 v N Y Z)*(p28 v N Y Z) = (p28 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p28
  ring

#print axioms node17_num

theorem node17_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node17_den

theorem node18_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p28 v N Y Z)*(p1 v N Y Z) = (p28 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p28
  ring

#print axioms node18_num

theorem node18_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node18_den

theorem node19_num (v N Y Z : K) : (p33 v N Y Z)*(p1 v N Y Z) = (p33 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p33
  ring

#print axioms node19_num

theorem node19_den (v N Y Z : K) : (p30 v N Y Z)*(p28 v N Y Z) = (p37 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p28 p30 p37
  ring

#print axioms node19_den

theorem node20_num (v N Y Z : K) : p39 v N Y Z = (p39 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p39
  ring

#print axioms node20_num

theorem node20_den (v N Y Z : K) : p40 v N Y Z = (p40 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p40
  ring

#print axioms node20_den

theorem node21_num (v N Y Z : K) : (p33 v N Y Z)*(p39 v N Y Z) = (p42 v N Y Z)*(p44 v N Y Z) := by
  unfold p33 p39 p42 p44
  ring

#print axioms node21_num

theorem node21_den (v N Y Z : K) : (p37 v N Y Z)*(p40 v N Y Z) = (p43 v N Y Z)*(p44 v N Y Z) := by
  unfold p37 p40 p43 p44
  ring

#print axioms node21_den

theorem node22_num (v N Y Z : K) : p48 v N Y Z = (p48 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p48
  ring

#print axioms node22_num

theorem node22_den (v N Y Z : K) : p49 v N Y Z = (p49 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p49
  ring

#print axioms node22_den

theorem node23_num (v N Y Z : K) : (p48 v N Y Z)*(p1 v N Y Z) = (p48 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p48
  ring

#print axioms node23_num

theorem node23_den (v N Y Z : K) : (p49 v N Y Z)*(p1 v N Y Z) = (p49 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p49
  ring

#print axioms node23_den

theorem node24_num (v N Y Z : K) : (p0 v N Y Z)*(p49 v N Y Z)+(p48 v N Y Z)*(p1 v N Y Z) = (p48 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p48 p49
  ring

#print axioms node24_num

theorem node24_den (v N Y Z : K) : (p1 v N Y Z)*(p49 v N Y Z) = (p49 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p49
  ring

#print axioms node24_den

theorem node25_num (v N Y Z : K) : p51 v N Y Z = (p51 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p51
  ring

#print axioms node25_num

theorem node25_den (v N Y Z : K) : p52 v N Y Z = (p52 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p52
  ring

#print axioms node25_den

theorem node26_num (v N Y Z : K) : (p51 v N Y Z)*(p28 v N Y Z) = (p54 v N Y Z)*(p5 v N Y Z) := by
  unfold p28 p5 p51 p54
  ring

#print axioms node26_num

theorem node26_den (v N Y Z : K) : (p52 v N Y Z)*(p1 v N Y Z) = (p55 v N Y Z)*(p5 v N Y Z) := by
  unfold p1 p5 p52 p55
  ring

#print axioms node26_den

theorem node27_num (v N Y Z : K) : (p48 v N Y Z)*(p55 v N Y Z)+(p54 v N Y Z)*(p49 v N Y Z) = (p58 v N Y Z)*(p49 v N Y Z) := by
  unfold p48 p49 p54 p55 p58
  ring

#print axioms node27_num

theorem node27_den (v N Y Z : K) : (p49 v N Y Z)*(p55 v N Y Z) = (p55 v N Y Z)*(p49 v N Y Z) := by
  unfold p49 p55
  ring

#print axioms node27_den

theorem node28_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node28_num

theorem node28_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node28_den

theorem node29_num (v N Y Z : K) : (p1 v N Y Z)*(p28 v N Y Z) = (p28 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p28
  ring

#print axioms node29_num

theorem node29_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node29_den

theorem node30_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p28 v N Y Z)*(p1 v N Y Z) = (p28 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p28
  ring

#print axioms node30_num

theorem node30_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node30_den

theorem node31_num (v N Y Z : K) : (p58 v N Y Z)*(p1 v N Y Z) = (p58 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p58
  ring

#print axioms node31_num

theorem node31_den (v N Y Z : K) : (p55 v N Y Z)*(p28 v N Y Z) = (p62 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p28 p55 p62
  ring

#print axioms node31_den

theorem node32_num (v N Y Z : K) : p39 v N Y Z = (p39 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p39
  ring

#print axioms node32_num

theorem node32_den (v N Y Z : K) : p64 v N Y Z = (p64 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p64
  ring

#print axioms node32_den

theorem node33_num (v N Y Z : K) : (p58 v N Y Z)*(p39 v N Y Z) = (p66 v N Y Z)*(p44 v N Y Z) := by
  unfold p39 p44 p58 p66 p66part0 p66part1 p66part2
  ring

#print axioms node33_num

theorem node33_den (v N Y Z : K) : (p62 v N Y Z)*(p64 v N Y Z) = (p43 v N Y Z)*(p44 v N Y Z) := by
  unfold p43 p44 p62 p64
  ring

#print axioms node33_den

theorem node34_num (v N Y Z : K) : p69 v N Y Z = (p69 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p69
  ring

#print axioms node34_num

theorem node34_den (v N Y Z : K) : p70 v N Y Z = (p70 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p70
  ring

#print axioms node34_den

theorem node35_num (v N Y Z : K) : (p69 v N Y Z)*(p1 v N Y Z) = (p69 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p69
  ring

#print axioms node35_num

theorem node35_den (v N Y Z : K) : (p70 v N Y Z)*(p1 v N Y Z) = (p70 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p70
  ring

#print axioms node35_den

theorem node36_num (v N Y Z : K) : (p0 v N Y Z)*(p70 v N Y Z)+(p69 v N Y Z)*(p1 v N Y Z) = (p69 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p69 p70
  ring

#print axioms node36_num

theorem node36_den (v N Y Z : K) : (p1 v N Y Z)*(p70 v N Y Z) = (p70 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p70
  ring

#print axioms node36_den

theorem node37_num (v N Y Z : K) : p72 v N Y Z = (p72 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p72
  ring

#print axioms node37_num

theorem node37_den (v N Y Z : K) : p73 v N Y Z = (p73 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p73
  ring

#print axioms node37_den

theorem node38_num (v N Y Z : K) : (p72 v N Y Z)*(p28 v N Y Z) = (p75 v N Y Z)*(p5 v N Y Z) := by
  unfold p28 p5 p72 p75
  ring

#print axioms node38_num

theorem node38_den (v N Y Z : K) : (p73 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p5 v N Y Z) := by
  unfold p1 p5 p73 p76
  ring

#print axioms node38_den

theorem node39_num (v N Y Z : K) : (p69 v N Y Z)*(p76 v N Y Z)+(p75 v N Y Z)*(p70 v N Y Z) = (p79 v N Y Z)*(p81 v N Y Z) := by
  unfold p69 p70 p75 p76 p79 p81
  ring

#print axioms node39_num

theorem node39_den (v N Y Z : K) : (p70 v N Y Z)*(p76 v N Y Z) = (p80 v N Y Z)*(p81 v N Y Z) := by
  unfold p70 p76 p80 p81
  ring

#print axioms node39_den

theorem node40_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node40_num

theorem node40_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node40_den

theorem node41_num (v N Y Z : K) : (p1 v N Y Z)*(p28 v N Y Z) = (p28 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p28
  ring

#print axioms node41_num

theorem node41_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node41_den

theorem node42_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p28 v N Y Z)*(p1 v N Y Z) = (p28 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p28
  ring

#print axioms node42_num

theorem node42_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node42_den

theorem node43_num (v N Y Z : K) : (p79 v N Y Z)*(p1 v N Y Z) = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79
  ring

#print axioms node43_num

theorem node43_den (v N Y Z : K) : (p80 v N Y Z)*(p28 v N Y Z) = (p85 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p28 p80 p85
  ring

#print axioms node43_den

theorem node44_num (v N Y Z : K) : p87 v N Y Z = (p87 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p87
  ring

#print axioms node44_num

theorem node44_den (v N Y Z : K) : p88 v N Y Z = (p88 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p88
  ring

#print axioms node44_den

theorem node45_num (v N Y Z : K) : (p79 v N Y Z)*(p87 v N Y Z) = (p90 v N Y Z)*(p92 v N Y Z) := by
  unfold p79 p87 p90 p92
  ring

#print axioms node45_num

theorem node45_den (v N Y Z : K) : (p85 v N Y Z)*(p88 v N Y Z) = (p91 v N Y Z)*(p92 v N Y Z) := by
  unfold p85 p88 p91 p92
  ring

#print axioms node45_den

theorem node47_num (v N Y Z : K) : (p69 v N Y Z)*(p1 v N Y Z) = (p69 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p69
  ring

#print axioms node47_num

theorem node47_den (v N Y Z : K) : (p70 v N Y Z)*(p1 v N Y Z) = (p70 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p70
  ring

#print axioms node47_den

theorem node48_num (v N Y Z : K) : (p0 v N Y Z)*(p70 v N Y Z)+(p69 v N Y Z)*(p1 v N Y Z) = (p69 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p69 p70
  ring

#print axioms node48_num

theorem node48_den (v N Y Z : K) : (p1 v N Y Z)*(p70 v N Y Z) = (p70 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p70
  ring

#print axioms node48_den

theorem node50_num (v N Y Z : K) : (p72 v N Y Z)*(p96 v N Y Z) = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p72 p75 p96
  ring

#print axioms node50_num

theorem node50_den (v N Y Z : K) : (p73 v N Y Z)*(p1 v N Y Z) = (p73 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p73
  ring

#print axioms node50_den

theorem node51_num (v N Y Z : K) : (p69 v N Y Z)*(p73 v N Y Z)+(p75 v N Y Z)*(p70 v N Y Z) = (p97 v N Y Z)*(p81 v N Y Z) := by
  unfold p69 p70 p73 p75 p81 p97
  ring

#print axioms node51_num

theorem node51_den (v N Y Z : K) : (p70 v N Y Z)*(p73 v N Y Z) = (p98 v N Y Z)*(p81 v N Y Z) := by
  unfold p70 p73 p81 p98
  ring

#print axioms node51_den

theorem node52_num (v N Y Z : K) : (p1 v N Y Z)*(p96 v N Y Z) = (p96 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p96
  ring

#print axioms node52_num

theorem node52_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node52_den

theorem node53_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p96 v N Y Z)*(p1 v N Y Z) = (p96 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p96
  ring

#print axioms node53_num

theorem node53_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node53_den

theorem node54_num (v N Y Z : K) : (p97 v N Y Z)*(p1 v N Y Z) = (p97 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p97
  ring

#print axioms node54_num

theorem node54_den (v N Y Z : K) : (p98 v N Y Z)*(p96 v N Y Z) = (p85 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p85 p96 p98
  ring

#print axioms node54_den

theorem factor3 (v N Y Z : K) : p3 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^4*(f1 v N Y Z)^12))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 p3
  ring

#print axioms factor3

theorem factor6 (v N Y Z : K) : p6 v N Y Z = (f2 v N Y Z)^1 := by
  unfold f2 p6
  ring

#print axioms factor6

theorem factor13 (v N Y Z : K) : p13 v N Y Z = (((f0 v N Y Z)^4*(f1 v N Y Z)^14)*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 p13
  ring

#print axioms factor13

theorem factor16 (v N Y Z : K) : p16 v N Y Z = (f2 v N Y Z)^2 := by
  unfold f2 p16
  ring

#print axioms factor16

theorem factor23 (v N Y Z : K) : p23 v N Y Z = (((f0 v N Y Z)^6*(f1 v N Y Z)^8)*((f7 v N Y Z)^1*((f8 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f5 f7 f8 p23
  ring

#print axioms factor23

theorem factor26 (v N Y Z : K) : p26 v N Y Z = (((f0 v N Y Z)^8*(f1 v N Y Z)^10)*((f7 v N Y Z)^1*((f8 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f5 f7 f8 p26
  ring

#print axioms factor26

theorem factor1 (v N Y Z : K) : p1 v N Y Z = 1 := by
  unfold p1
  ring

#print axioms factor1

theorem factor28 (v N Y Z : K) : p28 v N Y Z = ((f6 v N Y Z)^1*(f1 v N Y Z)^2) := by
  unfold f1 f6 p28
  ring

#print axioms factor28

theorem factor40 (v N Y Z : K) : p40 v N Y Z = ((((-1 : K)/(1 : K))*(f9 v N Y Z)^1)*((f2 v N Y Z)^2*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f2 f3 f4 f9 p40
  ring

#print axioms factor40

theorem factor49 (v N Y Z : K) : p49 v N Y Z = (((f0 v N Y Z)^6*((f1 v N Y Z)^8*(f7 v N Y Z)^1))*(((f8 v N Y Z)^1*(f3 v N Y Z)^1)*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 f7 f8 p49
  ring

#print axioms factor49

theorem factor52 (v N Y Z : K) : p52 v N Y Z = (((f0 v N Y Z)^8*((f1 v N Y Z)^10*(f7 v N Y Z)^1))*(((f8 v N Y Z)^1*(f3 v N Y Z)^1)*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 f7 f8 p52
  ring

#print axioms factor52

theorem factor64 (v N Y Z : K) : p64 v N Y Z = (((-1 : K)/(1 : K))*((f9 v N Y Z)^1*(f2 v N Y Z)^2)) := by
  unfold f2 f9 p64
  ring

#print axioms factor64

theorem factor70 (v N Y Z : K) : p70 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^2*(f1 v N Y Z)^6))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 p70
  ring

#print axioms factor70

theorem factor73 (v N Y Z : K) : p73 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^4*(f1 v N Y Z)^8))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 p73
  ring

#print axioms factor73

theorem factor88 (v N Y Z : K) : p88 v N Y Z = (((-1 : K)/(1 : K))*((f9 v N Y Z)^1*(f2 v N Y Z)^1)) := by
  unfold f2 f9 p88
  ring

#print axioms factor88

theorem factor96 (v N Y Z : K) : p96 v N Y Z = (f6 v N Y Z)^1 := by
  unfold f6 p96
  ring

#print axioms factor96

theorem factorCommon (v N Y Z : K) : p104 v N Y Z = (((f0 v N Y Z)^8*((f1 v N Y Z)^10*(f2 v N Y Z)^2))*(((f3 v N Y Z)^1*(f4 v N Y Z)^1)*((f5 v N Y Z)^1*(f6 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 f6 p104
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p8 v N Y Z)*(p103 v N Y Z) = p104 v N Y Z := by
  unfold p103 p104 p8
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p18 v N Y Z)*(p106 v N Y Z) = p104 v N Y Z := by
  unfold p104 p106 p18
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : (p43 v N Y Z)*(p108 v N Y Z) = p104 v N Y Z := by
  unfold p104 p108 p43
  ring

#print axioms common2

theorem common3 (v N Y Z : K) : (p43 v N Y Z)*(p108 v N Y Z) = p104 v N Y Z := by
  unfold p104 p108 p43
  ring

#print axioms common3

theorem common4 (v N Y Z : K) : (p91 v N Y Z)*(p111 v N Y Z) = p104 v N Y Z := by
  unfold p104 p111 p91
  ring

#print axioms common4

theorem common5 (v N Y Z : K) : (p85 v N Y Z)*(p113 v N Y Z) = p104 v N Y Z := by
  unfold p104 p113 p85
  ring

#print axioms common5

theorem common6 (v N Y Z : K) : (p1 v N Y Z)*(p104 v N Y Z) = p104 v N Y Z := by
  unfold p1 p104
  ring

#print axioms common6

theorem cleared_sum (v N Y Z : K) : ((((p2 v N Y Z)*(p103 v N Y Z))+(((p12 v N Y Z)*(p106 v N Y Z))+((p42 v N Y Z)*(p108 v N Y Z))))+((((p66 v N Y Z)*(p108 v N Y Z))+((p90 v N Y Z)*(p111 v N Y Z)))+(-((p97 v N Y Z)*(p113 v N Y Z))+-((p0 v N Y Z)*(p104 v N Y Z))))) = 0 := by
  unfold p0 p103 p104 p106 p108 p111 p113 p12 p2 p42 p66 p90 p97 p66part0 p66part1 p66part2
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal26Polynomial811
