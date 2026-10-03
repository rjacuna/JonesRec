import JonesRec.Skein.K811PhysicalSecondLocal38Data811

/-! Generated from original selected local class exact DAG SHA256 6687a616e768f979e7ed9fb4d47eea64e8ac740e30835a2758a74cb01b3f603d. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal38Polynomial811
open K811PhysicalSecondLocal38Data811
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

theorem node4_num (v N Y Z : K) : (p2 v N Y Z)*(p1 v N Y Z) = (p2 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p2
  ring

#print axioms node4_num

theorem node4_den (v N Y Z : K) : (p3 v N Y Z)*(p1 v N Y Z) = (p3 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p3
  ring

#print axioms node4_den

theorem node5_num (v N Y Z : K) : (p0 v N Y Z)*(p3 v N Y Z)+(p2 v N Y Z)*(p1 v N Y Z) = (p2 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p2 p3
  ring

#print axioms node5_num

theorem node5_den (v N Y Z : K) : (p1 v N Y Z)*(p3 v N Y Z) = (p3 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p3
  ring

#print axioms node5_den

theorem node6_num (v N Y Z : K) : p5 v N Y Z = (p5 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p5
  ring

#print axioms node6_num

theorem node6_den (v N Y Z : K) : p6 v N Y Z = (p6 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p6
  ring

#print axioms node6_den

theorem node8_num (v N Y Z : K) : (p5 v N Y Z)*(p8 v N Y Z) = (p9 v N Y Z)*(p11 v N Y Z) := by
  unfold p11 p5 p8 p9
  ring

#print axioms node8_num

theorem node8_den (v N Y Z : K) : (p6 v N Y Z)*(p1 v N Y Z) = (p10 v N Y Z)*(p11 v N Y Z) := by
  unfold p1 p10 p11 p6
  ring

#print axioms node8_den

theorem node9_num (v N Y Z : K) : (p2 v N Y Z)*(p10 v N Y Z)+(p9 v N Y Z)*(p3 v N Y Z) = (p14 v N Y Z)*(p3 v N Y Z) := by
  unfold p10 p14 p2 p3 p9
  ring

#print axioms node9_num

theorem node9_den (v N Y Z : K) : (p3 v N Y Z)*(p10 v N Y Z) = (p10 v N Y Z)*(p3 v N Y Z) := by
  unfold p10 p3
  ring

#print axioms node9_den

theorem node10_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node10_num

theorem node10_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node10_den

theorem node11_num (v N Y Z : K) : (p1 v N Y Z)*(p8 v N Y Z) = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p8
  ring

#print axioms node11_num

theorem node11_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node11_den

theorem node12_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p8 v N Y Z)*(p1 v N Y Z) = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p8
  ring

#print axioms node12_num

theorem node12_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node12_den

theorem node13_num (v N Y Z : K) : (p14 v N Y Z)*(p1 v N Y Z) = (p14 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p14
  ring

#print axioms node13_num

theorem node13_den (v N Y Z : K) : (p10 v N Y Z)*(p8 v N Y Z) = (p18 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p10 p18 p8
  ring

#print axioms node13_den

theorem node14_num (v N Y Z : K) : p20 v N Y Z = (p20 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p20
  ring

#print axioms node14_num

theorem node14_den (v N Y Z : K) : p21 v N Y Z = (p21 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p21
  ring

#print axioms node14_den

theorem node15_num (v N Y Z : K) : (p14 v N Y Z)*(p20 v N Y Z) = (p23 v N Y Z)*(p25 v N Y Z) := by
  unfold p14 p20 p23 p25 p23part0 p23part1 p23part2
  ring

#print axioms node15_num

theorem node15_den (v N Y Z : K) : (p18 v N Y Z)*(p21 v N Y Z) = (p24 v N Y Z)*(p25 v N Y Z) := by
  unfold p18 p21 p24 p25
  ring

#print axioms node15_den

theorem node16_num (v N Y Z : K) : p29 v N Y Z = (p29 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p29
  ring

#print axioms node16_num

theorem node16_den (v N Y Z : K) : p30 v N Y Z = (p30 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p30
  ring

#print axioms node16_den

theorem node17_num (v N Y Z : K) : (p29 v N Y Z)*(p1 v N Y Z) = (p29 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p29
  ring

#print axioms node17_num

theorem node17_den (v N Y Z : K) : (p30 v N Y Z)*(p1 v N Y Z) = (p30 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p30
  ring

#print axioms node17_den

theorem node18_num (v N Y Z : K) : (p0 v N Y Z)*(p30 v N Y Z)+(p29 v N Y Z)*(p1 v N Y Z) = (p29 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p29 p30
  ring

#print axioms node18_num

theorem node18_den (v N Y Z : K) : (p1 v N Y Z)*(p30 v N Y Z) = (p30 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p30
  ring

#print axioms node18_den

theorem node19_num (v N Y Z : K) : p32 v N Y Z = (p32 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p32
  ring

#print axioms node19_num

theorem node19_den (v N Y Z : K) : p33 v N Y Z = (p33 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p33
  ring

#print axioms node19_den

theorem node20_num (v N Y Z : K) : (p32 v N Y Z)*(p8 v N Y Z) = (p35 v N Y Z)*(p11 v N Y Z) := by
  unfold p11 p32 p35 p8
  ring

#print axioms node20_num

theorem node20_den (v N Y Z : K) : (p33 v N Y Z)*(p1 v N Y Z) = (p36 v N Y Z)*(p11 v N Y Z) := by
  unfold p1 p11 p33 p36
  ring

#print axioms node20_den

theorem node21_num (v N Y Z : K) : (p29 v N Y Z)*(p36 v N Y Z)+(p35 v N Y Z)*(p30 v N Y Z) = (p39 v N Y Z)*(p30 v N Y Z) := by
  unfold p29 p30 p35 p36 p39
  ring

#print axioms node21_num

theorem node21_den (v N Y Z : K) : (p30 v N Y Z)*(p36 v N Y Z) = (p36 v N Y Z)*(p30 v N Y Z) := by
  unfold p30 p36
  ring

#print axioms node21_den

theorem node22_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node22_num

theorem node22_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node22_den

theorem node23_num (v N Y Z : K) : (p1 v N Y Z)*(p8 v N Y Z) = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p8
  ring

#print axioms node23_num

theorem node23_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node23_den

theorem node24_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p8 v N Y Z)*(p1 v N Y Z) = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p8
  ring

#print axioms node24_num

theorem node24_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node24_den

theorem node25_num (v N Y Z : K) : (p39 v N Y Z)*(p1 v N Y Z) = (p39 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p39
  ring

#print axioms node25_num

theorem node25_den (v N Y Z : K) : (p36 v N Y Z)*(p8 v N Y Z) = (p43 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p36 p43 p8
  ring

#print axioms node25_den

theorem node26_num (v N Y Z : K) : p20 v N Y Z = (p20 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p20
  ring

#print axioms node26_num

theorem node26_den (v N Y Z : K) : p45 v N Y Z = (p45 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p45
  ring

#print axioms node26_den

theorem node27_num (v N Y Z : K) : (p39 v N Y Z)*(p20 v N Y Z) = (p47 v N Y Z)*(p25 v N Y Z) := by
  unfold p20 p25 p39 p47 p47part0 p47part1 p47part2 p47part3
  ring

#print axioms node27_num

theorem node27_den (v N Y Z : K) : (p43 v N Y Z)*(p45 v N Y Z) = (p24 v N Y Z)*(p25 v N Y Z) := by
  unfold p24 p25 p43 p45
  ring

#print axioms node27_den

theorem node28_num (v N Y Z : K) : p50 v N Y Z = (p50 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p50
  ring

#print axioms node28_num

theorem node28_den (v N Y Z : K) : p51 v N Y Z = (p51 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p51
  ring

#print axioms node28_den

theorem node29_num (v N Y Z : K) : (p50 v N Y Z)*(p1 v N Y Z) = (p50 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p50
  ring

#print axioms node29_num

theorem node29_den (v N Y Z : K) : (p51 v N Y Z)*(p1 v N Y Z) = (p51 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p51
  ring

#print axioms node29_den

theorem node30_num (v N Y Z : K) : (p0 v N Y Z)*(p51 v N Y Z)+(p50 v N Y Z)*(p1 v N Y Z) = (p50 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p50 p51
  ring

#print axioms node30_num

theorem node30_den (v N Y Z : K) : (p1 v N Y Z)*(p51 v N Y Z) = (p51 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p51
  ring

#print axioms node30_den

theorem node31_num (v N Y Z : K) : p53 v N Y Z = (p53 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p53
  ring

#print axioms node31_num

theorem node31_den (v N Y Z : K) : p54 v N Y Z = (p54 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p54
  ring

#print axioms node31_den

theorem node32_num (v N Y Z : K) : (p53 v N Y Z)*(p8 v N Y Z) = (p56 v N Y Z)*(p11 v N Y Z) := by
  unfold p11 p53 p56 p8
  ring

#print axioms node32_num

theorem node32_den (v N Y Z : K) : (p54 v N Y Z)*(p1 v N Y Z) = (p57 v N Y Z)*(p11 v N Y Z) := by
  unfold p1 p11 p54 p57
  ring

#print axioms node32_den

theorem node33_num (v N Y Z : K) : (p50 v N Y Z)*(p57 v N Y Z)+(p56 v N Y Z)*(p51 v N Y Z) = (p60 v N Y Z)*(p62 v N Y Z) := by
  unfold p50 p51 p56 p57 p60 p62
  ring

#print axioms node33_num

theorem node33_den (v N Y Z : K) : (p51 v N Y Z)*(p57 v N Y Z) = (p61 v N Y Z)*(p62 v N Y Z) := by
  unfold p51 p57 p61 p62
  ring

#print axioms node33_den

theorem node34_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node34_num

theorem node34_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node34_den

theorem node35_num (v N Y Z : K) : (p1 v N Y Z)*(p8 v N Y Z) = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p8
  ring

#print axioms node35_num

theorem node35_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node35_den

theorem node36_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p8 v N Y Z)*(p1 v N Y Z) = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p8
  ring

#print axioms node36_num

theorem node36_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node36_den

theorem node37_num (v N Y Z : K) : (p60 v N Y Z)*(p1 v N Y Z) = (p60 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p60
  ring

#print axioms node37_num

theorem node37_den (v N Y Z : K) : (p61 v N Y Z)*(p8 v N Y Z) = (p66 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p61 p66 p8
  ring

#print axioms node37_den

theorem node38_num (v N Y Z : K) : p68 v N Y Z = (p68 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p68
  ring

#print axioms node38_num

theorem node38_den (v N Y Z : K) : p45 v N Y Z = (p45 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p45
  ring

#print axioms node38_den

theorem node39_num (v N Y Z : K) : (p60 v N Y Z)*(p68 v N Y Z) = (p23 v N Y Z)*(p71 v N Y Z) := by
  unfold p23 p60 p68 p71 p23part0 p23part1 p23part2
  ring

#print axioms node39_num

theorem node39_den (v N Y Z : K) : (p66 v N Y Z)*(p45 v N Y Z) = (p70 v N Y Z)*(p71 v N Y Z) := by
  unfold p45 p66 p70 p71
  ring

#print axioms node39_den

theorem node40_num (v N Y Z : K) : p75 v N Y Z = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p75
  ring

#print axioms node40_num

theorem node40_den (v N Y Z : K) : p76 v N Y Z = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76
  ring

#print axioms node40_den

theorem node41_num (v N Y Z : K) : (p75 v N Y Z)*(p1 v N Y Z) = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p75
  ring

#print axioms node41_num

theorem node41_den (v N Y Z : K) : (p76 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76
  ring

#print axioms node41_den

theorem node42_num (v N Y Z : K) : (p0 v N Y Z)*(p76 v N Y Z)+(p75 v N Y Z)*(p1 v N Y Z) = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p75 p76
  ring

#print axioms node42_num

theorem node42_den (v N Y Z : K) : (p1 v N Y Z)*(p76 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76
  ring

#print axioms node42_den

theorem node43_num (v N Y Z : K) : p78 v N Y Z = (p78 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p78
  ring

#print axioms node43_num

theorem node43_den (v N Y Z : K) : p79 v N Y Z = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79
  ring

#print axioms node43_den

theorem node44_num (v N Y Z : K) : (p78 v N Y Z)*(p8 v N Y Z) = (p81 v N Y Z)*(p11 v N Y Z) := by
  unfold p11 p78 p8 p81
  ring

#print axioms node44_num

theorem node44_den (v N Y Z : K) : (p79 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p11 v N Y Z) := by
  unfold p1 p11 p76 p79
  ring

#print axioms node44_den

theorem node45_num (v N Y Z : K) : (p75 v N Y Z)*(p76 v N Y Z)+(p81 v N Y Z)*(p76 v N Y Z) = (p84 v N Y Z)*(p76 v N Y Z) := by
  unfold p75 p76 p81 p84
  ring

#print axioms node45_num

theorem node45_den (v N Y Z : K) : (p76 v N Y Z)*(p76 v N Y Z) = (p76 v N Y Z)*(p76 v N Y Z) := by
  unfold p76
  ring

#print axioms node45_den

theorem node46_num (v N Y Z : K) : p88 v N Y Z = (p88 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p88
  ring

#print axioms node46_num

theorem node46_den (v N Y Z : K) : p89 v N Y Z = (p89 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p89
  ring

#print axioms node46_den

theorem node48_num (v N Y Z : K) : (p88 v N Y Z)*(p91 v N Y Z) = (p92 v N Y Z)*(p94 v N Y Z) := by
  unfold p88 p91 p92 p94
  ring

#print axioms node48_num

theorem node48_den (v N Y Z : K) : (p89 v N Y Z)*(p1 v N Y Z) = (p93 v N Y Z)*(p94 v N Y Z) := by
  unfold p1 p89 p93 p94
  ring

#print axioms node48_den

theorem node49_num (v N Y Z : K) : (p84 v N Y Z)*(p93 v N Y Z)+(p92 v N Y Z)*(p76 v N Y Z) = (p97 v N Y Z)*(p76 v N Y Z) := by
  unfold p76 p84 p92 p93 p97
  ring

#print axioms node49_num

theorem node49_den (v N Y Z : K) : (p76 v N Y Z)*(p93 v N Y Z) = (p93 v N Y Z)*(p76 v N Y Z) := by
  unfold p76 p93
  ring

#print axioms node49_den

theorem node50_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node50_num

theorem node50_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node50_den

theorem node51_num (v N Y Z : K) : (p1 v N Y Z)*(p8 v N Y Z) = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p8
  ring

#print axioms node51_num

theorem node51_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node51_den

theorem node52_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p8 v N Y Z)*(p1 v N Y Z) = (p8 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p8
  ring

#print axioms node52_num

theorem node52_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node52_den

theorem node53_num (v N Y Z : K) : (p97 v N Y Z)*(p1 v N Y Z) = (p97 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p97
  ring

#print axioms node53_num

theorem node53_den (v N Y Z : K) : (p93 v N Y Z)*(p8 v N Y Z) = (p101 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p101 p8 p93
  ring

#print axioms node53_den

theorem node54_num (v N Y Z : K) : p103 v N Y Z = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node54_num

theorem node54_den (v N Y Z : K) : p104 v N Y Z = (p104 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p104
  ring

#print axioms node54_den

theorem node55_num (v N Y Z : K) : (p97 v N Y Z)*(p103 v N Y Z) = (p106 v N Y Z)*(p108 v N Y Z) := by
  unfold p103 p106 p108 p97 p106part0 p106part1 p106part2 p106part3 p106part4 p106part5
  ring

#print axioms node55_num

theorem node55_den (v N Y Z : K) : (p101 v N Y Z)*(p104 v N Y Z) = (p107 v N Y Z)*(p108 v N Y Z) := by
  unfold p101 p104 p107 p108 p107part0 p107part1 p107part2
  ring

#print axioms node55_den

theorem node57_num (v N Y Z : K) : (p75 v N Y Z)*(p1 v N Y Z) = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p75
  ring

#print axioms node57_num

theorem node57_den (v N Y Z : K) : (p76 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76
  ring

#print axioms node57_den

theorem node58_num (v N Y Z : K) : (p0 v N Y Z)*(p76 v N Y Z)+(p75 v N Y Z)*(p1 v N Y Z) = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p75 p76
  ring

#print axioms node58_num

theorem node58_den (v N Y Z : K) : (p1 v N Y Z)*(p76 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76
  ring

#print axioms node58_den

theorem node60_num (v N Y Z : K) : (p78 v N Y Z)*(p112 v N Y Z) = (p81 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p112 p78 p81
  ring

#print axioms node60_num

theorem node60_den (v N Y Z : K) : (p79 v N Y Z)*(p1 v N Y Z) = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79
  ring

#print axioms node60_den

theorem node61_num (v N Y Z : K) : (p75 v N Y Z)*(p79 v N Y Z)+(p81 v N Y Z)*(p76 v N Y Z) = (p113 v N Y Z)*(p76 v N Y Z) := by
  unfold p113 p75 p76 p79 p81
  ring

#print axioms node61_num

theorem node61_den (v N Y Z : K) : (p76 v N Y Z)*(p79 v N Y Z) = (p79 v N Y Z)*(p76 v N Y Z) := by
  unfold p76 p79
  ring

#print axioms node61_den

theorem node63_num (v N Y Z : K) : (p88 v N Y Z)*(p117 v N Y Z) = (p92 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p117 p88 p92
  ring

#print axioms node63_num

theorem node63_den (v N Y Z : K) : (p89 v N Y Z)*(p1 v N Y Z) = (p89 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p89
  ring

#print axioms node63_den

theorem node64_num (v N Y Z : K) : (p113 v N Y Z)*(p89 v N Y Z)+(p92 v N Y Z)*(p79 v N Y Z) = (p118 v N Y Z)*(p79 v N Y Z) := by
  unfold p113 p118 p79 p89 p92
  ring

#print axioms node64_num

theorem node64_den (v N Y Z : K) : (p79 v N Y Z)*(p89 v N Y Z) = (p89 v N Y Z)*(p79 v N Y Z) := by
  unfold p79 p89
  ring

#print axioms node64_den

theorem node65_num (v N Y Z : K) : (p1 v N Y Z)*(p112 v N Y Z) = (p112 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p112
  ring

#print axioms node65_num

theorem node65_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node65_den

theorem node66_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p112 v N Y Z)*(p1 v N Y Z) = (p112 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p112
  ring

#print axioms node66_num

theorem node66_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node66_den

theorem node67_num (v N Y Z : K) : (p118 v N Y Z)*(p1 v N Y Z) = (p118 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p118
  ring

#print axioms node67_num

theorem node67_den (v N Y Z : K) : (p89 v N Y Z)*(p112 v N Y Z) = (p122 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p112 p122 p89
  ring

#print axioms node67_den

theorem factor3 (v N Y Z : K) : p3 v N Y Z = (((f0 v N Y Z)^6*(f1 v N Y Z)^8)*((f9 v N Y Z)^1*((f10 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f10 f5 f9 p3
  ring

#print axioms factor3

theorem factor6 (v N Y Z : K) : p6 v N Y Z = (((f0 v N Y Z)^8*(f1 v N Y Z)^10)*((f9 v N Y Z)^1*((f10 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f10 f5 f9 p6
  ring

#print axioms factor6

theorem factor1 (v N Y Z : K) : p1 v N Y Z = 1 := by
  unfold p1
  ring

#print axioms factor1

theorem factor8 (v N Y Z : K) : p8 v N Y Z = ((f6 v N Y Z)^1*(f1 v N Y Z)^2) := by
  unfold f1 f6 p8
  ring

#print axioms factor8

theorem factor21 (v N Y Z : K) : p21 v N Y Z = ((((-1 : K)/(1 : K))*(f11 v N Y Z)^1)*((f2 v N Y Z)^2*((f3 v N Y Z)^2*(f4 v N Y Z)^2))) := by
  unfold f11 f2 f3 f4 p21
  ring

#print axioms factor21

theorem factor30 (v N Y Z : K) : p30 v N Y Z = (((f0 v N Y Z)^6*((f1 v N Y Z)^8*(f9 v N Y Z)^1))*(((f10 v N Y Z)^1*(f3 v N Y Z)^1)*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f10 f3 f4 f5 f9 p30
  ring

#print axioms factor30

theorem factor33 (v N Y Z : K) : p33 v N Y Z = (((f0 v N Y Z)^8*((f1 v N Y Z)^10*(f9 v N Y Z)^1))*(((f10 v N Y Z)^1*(f3 v N Y Z)^1)*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f10 f3 f4 f5 f9 p33
  ring

#print axioms factor33

theorem factor45 (v N Y Z : K) : p45 v N Y Z = ((((-1 : K)/(1 : K))*(f11 v N Y Z)^1)*((f2 v N Y Z)^2*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f11 f2 f3 f4 p45
  ring

#print axioms factor45

theorem factor51 (v N Y Z : K) : p51 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^2*(f1 v N Y Z)^6))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 p51
  ring

#print axioms factor51

theorem factor54 (v N Y Z : K) : p54 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^4*(f1 v N Y Z)^8))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 p54
  ring

#print axioms factor54

theorem factor76 (v N Y Z : K) : p76 v N Y Z = (((f7 v N Y Z)^1*(f8 v N Y Z)^1)*((f3 v N Y Z)^2*((f4 v N Y Z)^2*(f5 v N Y Z)^1))) := by
  unfold f3 f4 f5 f7 f8 p76
  ring

#print axioms factor76

theorem factor79 (v N Y Z : K) : p79 v N Y Z = (((f1 v N Y Z)^2*((f7 v N Y Z)^1*(f8 v N Y Z)^1))*((f3 v N Y Z)^2*((f4 v N Y Z)^2*(f5 v N Y Z)^1))) := by
  unfold f1 f3 f4 f5 f7 f8 p79
  ring

#print axioms factor79

theorem factor89 (v N Y Z : K) : p89 v N Y Z = (((f0 v N Y Z)^2*((f1 v N Y Z)^4*(f7 v N Y Z)^1))*(((f8 v N Y Z)^1*(f3 v N Y Z)^2)*((f4 v N Y Z)^2*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f3 f4 f5 f7 f8 p89
  ring

#print axioms factor89

theorem factor104 (v N Y Z : K) : p104 v N Y Z = (((f0 v N Y Z)^2*(f1 v N Y Z)^2)*((f11 v N Y Z)^1*(f2 v N Y Z)^2)) := by
  unfold f0 f1 f11 f2 p104
  ring

#print axioms factor104

theorem factor112 (v N Y Z : K) : p112 v N Y Z = (f6 v N Y Z)^1 := by
  unfold f6 p112
  ring

#print axioms factor112

theorem factorCommon (v N Y Z : K) : p125 v N Y Z = ((((f0 v N Y Z)^8*(f1 v N Y Z)^10)*((f2 v N Y Z)^2*(f3 v N Y Z)^2))*(((f4 v N Y Z)^2*(f5 v N Y Z)^1)*((f6 v N Y Z)^1*((f7 v N Y Z)^1*(f8 v N Y Z)^1)))) := by
  unfold f0 f1 f2 f3 f4 f5 f6 f7 f8 p125 p125part0 p125part1 p125part2
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p24 v N Y Z)*(p124 v N Y Z) = p125 v N Y Z := by
  unfold p124 p125 p24 p125part0 p125part1 p125part2
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p24 v N Y Z)*(p124 v N Y Z) = p125 v N Y Z := by
  unfold p124 p125 p24 p125part0 p125part1 p125part2
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : (p70 v N Y Z)*(p128 v N Y Z) = p125 v N Y Z := by
  unfold p125 p128 p70 p125part0 p125part1 p125part2
  ring

#print axioms common2

theorem common3 (v N Y Z : K) : (p107 v N Y Z)*(p130 v N Y Z) = p125 v N Y Z := by
  unfold p107 p125 p130 p107part0 p107part1 p107part2 p125part0 p125part1 p125part2
  ring

#print axioms common3

theorem common4 (v N Y Z : K) : (p122 v N Y Z)*(p132 v N Y Z) = p125 v N Y Z := by
  unfold p122 p125 p132 p125part0 p125part1 p125part2
  ring

#print axioms common4

theorem common5 (v N Y Z : K) : (p1 v N Y Z)*(p125 v N Y Z) = p125 v N Y Z := by
  unfold p1 p125 p125part0 p125part1 p125part2
  ring

#print axioms common5

theorem cleared_sum (v N Y Z : K) : ((((p23 v N Y Z)*(p124 v N Y Z))+(((p47 v N Y Z)*(p124 v N Y Z))+((p23 v N Y Z)*(p128 v N Y Z))))+(((p106 v N Y Z)*(p130 v N Y Z))+(-((p118 v N Y Z)*(p132 v N Y Z))+-((p0 v N Y Z)*(p125 v N Y Z))))) = 0 := by
  unfold p0 p106 p118 p124 p125 p128 p130 p132 p23 p47 p106part0 p106part1 p106part2 p106part3 p106part4 p106part5 p125part0 p125part1 p125part2 p23part0 p23part1 p23part2 p47part0 p47part1 p47part2 p47part3
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal38Polynomial811
