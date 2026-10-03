import JonesRec.Skein.K811PhysicalSecondLocal34Data811

/-! Generated from original selected local class exact DAG SHA256 8df96c656c3982522f5ee8e2dee3af8a8020d98beda4e0245d38b35af90c1f4a. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal34Polynomial811
open K811PhysicalSecondLocal34Data811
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

theorem node20_num (v N Y Z : K) : (p37 v N Y Z)*(p1 v N Y Z) = (p37 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p37
  ring

#print axioms node20_num

theorem node20_den (v N Y Z : K) : (p33 v N Y Z)*(p31 v N Y Z) = (p41 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31 p33 p41
  ring

#print axioms node20_den

theorem node21_num (v N Y Z : K) : p43 v N Y Z = (p43 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p43
  ring

#print axioms node21_num

theorem node21_den (v N Y Z : K) : p44 v N Y Z = (p44 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p44
  ring

#print axioms node21_den

theorem node22_num (v N Y Z : K) : (p37 v N Y Z)*(p43 v N Y Z) = (p46 v N Y Z)*(p48 v N Y Z) := by
  unfold p37 p43 p46 p48
  ring

#print axioms node22_num

theorem node22_den (v N Y Z : K) : (p41 v N Y Z)*(p44 v N Y Z) = (p47 v N Y Z)*(p48 v N Y Z) := by
  unfold p41 p44 p47 p48
  ring

#print axioms node22_den

theorem node23_num (v N Y Z : K) : p52 v N Y Z = (p52 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p52
  ring

#print axioms node23_num

theorem node23_den (v N Y Z : K) : p53 v N Y Z = (p53 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p53
  ring

#print axioms node23_den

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

theorem node28_num (v N Y Z : K) : (p52 v N Y Z)*(p59 v N Y Z)+(p58 v N Y Z)*(p53 v N Y Z) = (p62 v N Y Z)*(p64 v N Y Z) := by
  unfold p52 p53 p58 p59 p62 p64
  ring

#print axioms node28_num

theorem node28_den (v N Y Z : K) : (p53 v N Y Z)*(p59 v N Y Z) = (p63 v N Y Z)*(p64 v N Y Z) := by
  unfold p53 p59 p63 p64
  ring

#print axioms node28_den

theorem node29_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node29_num

theorem node29_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node29_den

theorem node30_num (v N Y Z : K) : (p1 v N Y Z)*(p31 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31
  ring

#print axioms node30_num

theorem node30_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node30_den

theorem node31_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p31 v N Y Z)*(p1 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p31
  ring

#print axioms node31_num

theorem node31_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node31_den

theorem node32_num (v N Y Z : K) : (p62 v N Y Z)*(p1 v N Y Z) = (p62 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p62
  ring

#print axioms node32_num

theorem node32_den (v N Y Z : K) : (p63 v N Y Z)*(p31 v N Y Z) = (p68 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31 p63 p68
  ring

#print axioms node32_den

theorem node33_num (v N Y Z : K) : p70 v N Y Z = (p70 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p70
  ring

#print axioms node33_num

theorem node33_den (v N Y Z : K) : p71 v N Y Z = (p71 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p71
  ring

#print axioms node33_den

theorem node34_num (v N Y Z : K) : (p62 v N Y Z)*(p70 v N Y Z) = (p73 v N Y Z)*(p48 v N Y Z) := by
  unfold p48 p62 p70 p73 p73part0 p73part1 p73part2
  ring

#print axioms node34_num

theorem node34_den (v N Y Z : K) : (p68 v N Y Z)*(p71 v N Y Z) = (p74 v N Y Z)*(p48 v N Y Z) := by
  unfold p48 p68 p71 p74
  ring

#print axioms node34_den

theorem node35_num (v N Y Z : K) : p78 v N Y Z = (p78 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p78
  ring

#print axioms node35_num

theorem node35_den (v N Y Z : K) : p79 v N Y Z = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79
  ring

#print axioms node35_den

theorem node36_num (v N Y Z : K) : (p78 v N Y Z)*(p1 v N Y Z) = (p78 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p78
  ring

#print axioms node36_num

theorem node36_den (v N Y Z : K) : (p79 v N Y Z)*(p1 v N Y Z) = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79
  ring

#print axioms node36_den

theorem node37_num (v N Y Z : K) : (p0 v N Y Z)*(p79 v N Y Z)+(p78 v N Y Z)*(p1 v N Y Z) = (p78 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p78 p79
  ring

#print axioms node37_num

theorem node37_den (v N Y Z : K) : (p1 v N Y Z)*(p79 v N Y Z) = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79
  ring

#print axioms node37_den

theorem node38_num (v N Y Z : K) : p81 v N Y Z = (p81 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p81
  ring

#print axioms node38_num

theorem node38_den (v N Y Z : K) : p82 v N Y Z = (p82 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p82
  ring

#print axioms node38_den

theorem node39_num (v N Y Z : K) : (p81 v N Y Z)*(p31 v N Y Z) = (p84 v N Y Z)*(p34 v N Y Z) := by
  unfold p31 p34 p81 p84
  ring

#print axioms node39_num

theorem node39_den (v N Y Z : K) : (p82 v N Y Z)*(p1 v N Y Z) = (p85 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p34 p82 p85
  ring

#print axioms node39_den

theorem node40_num (v N Y Z : K) : (p78 v N Y Z)*(p85 v N Y Z)+(p84 v N Y Z)*(p79 v N Y Z) = (p88 v N Y Z)*(p79 v N Y Z) := by
  unfold p78 p79 p84 p85 p88
  ring

#print axioms node40_num

theorem node40_den (v N Y Z : K) : (p79 v N Y Z)*(p85 v N Y Z) = (p85 v N Y Z)*(p79 v N Y Z) := by
  unfold p79 p85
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

theorem node42_num (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node42_num

theorem node42_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node42_den

theorem node43_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1
  ring

#print axioms node43_num

theorem node43_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node43_den

theorem node44_num (v N Y Z : K) : (p88 v N Y Z)*(p1 v N Y Z) = (p88 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p88
  ring

#print axioms node44_num

theorem node44_den (v N Y Z : K) : (p85 v N Y Z)*(p1 v N Y Z) = (p85 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p85
  ring

#print axioms node44_den

theorem node45_num (v N Y Z : K) : p93 v N Y Z = (p93 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p93
  ring

#print axioms node45_num

theorem node45_den (v N Y Z : K) : p94 v N Y Z = (p94 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p94
  ring

#print axioms node45_den

theorem node46_num (v N Y Z : K) : (p88 v N Y Z)*(p93 v N Y Z) = (p96 v N Y Z)*(p98 v N Y Z) := by
  unfold p88 p93 p96 p98
  ring

#print axioms node46_num

theorem node46_den (v N Y Z : K) : (p85 v N Y Z)*(p94 v N Y Z) = (p97 v N Y Z)*(p98 v N Y Z) := by
  unfold p85 p94 p97 p98
  ring

#print axioms node46_den

theorem node47_num (v N Y Z : K) : p102 v N Y Z = (p102 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p102
  ring

#print axioms node47_num

theorem node47_den (v N Y Z : K) : p103 v N Y Z = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node47_den

theorem node48_num (v N Y Z : K) : (p102 v N Y Z)*(p1 v N Y Z) = (p102 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p102
  ring

#print axioms node48_num

theorem node48_den (v N Y Z : K) : (p103 v N Y Z)*(p1 v N Y Z) = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node48_den

theorem node49_num (v N Y Z : K) : (p0 v N Y Z)*(p103 v N Y Z)+(p102 v N Y Z)*(p1 v N Y Z) = (p102 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p102 p103
  ring

#print axioms node49_num

theorem node49_den (v N Y Z : K) : (p1 v N Y Z)*(p103 v N Y Z) = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node49_den

theorem node50_num (v N Y Z : K) : p105 v N Y Z = (p105 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p105
  ring

#print axioms node50_num

theorem node50_den (v N Y Z : K) : p106 v N Y Z = (p106 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p106
  ring

#print axioms node50_den

theorem node51_num (v N Y Z : K) : (p105 v N Y Z)*(p31 v N Y Z) = (p108 v N Y Z)*(p34 v N Y Z) := by
  unfold p105 p108 p31 p34
  ring

#print axioms node51_num

theorem node51_den (v N Y Z : K) : (p106 v N Y Z)*(p1 v N Y Z) = (p109 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p106 p109 p34
  ring

#print axioms node51_den

theorem node52_num (v N Y Z : K) : (p102 v N Y Z)*(p109 v N Y Z)+(p108 v N Y Z)*(p103 v N Y Z) = (p112 v N Y Z)*(p114 v N Y Z) := by
  unfold p102 p103 p108 p109 p112 p114 p112part0 p112part1 p112part2 p112part3
  ring

#print axioms node52_num

theorem node52_den (v N Y Z : K) : (p103 v N Y Z)*(p109 v N Y Z) = (p113 v N Y Z)*(p114 v N Y Z) := by
  unfold p103 p109 p113 p114
  ring

#print axioms node52_den

theorem node53_num (v N Y Z : K) : p118 v N Y Z = (p118 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p118
  ring

#print axioms node53_num

theorem node53_den (v N Y Z : K) : p119 v N Y Z = (p119 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p119
  ring

#print axioms node53_den

theorem node55_num (v N Y Z : K) : (p118 v N Y Z)*(p121 v N Y Z) = (p122 v N Y Z)*(p18 v N Y Z) := by
  unfold p118 p121 p122 p18
  ring

#print axioms node55_num

theorem node55_den (v N Y Z : K) : (p119 v N Y Z)*(p1 v N Y Z) = (p123 v N Y Z)*(p18 v N Y Z) := by
  unfold p1 p119 p123 p18
  ring

#print axioms node55_den

theorem node56_num (v N Y Z : K) : (p112 v N Y Z)*(p123 v N Y Z)+(p122 v N Y Z)*(p113 v N Y Z) = (p126 v N Y Z)*(p109 v N Y Z) := by
  unfold p109 p112 p113 p122 p123 p126 p112part0 p112part1 p112part2 p112part3 p126part0 p126part1 p126part2 p126part3 p126part4 p126part5
  ring

#print axioms node56_num

theorem node56_den (v N Y Z : K) : (p113 v N Y Z)*(p123 v N Y Z) = (p127 v N Y Z)*(p109 v N Y Z) := by
  unfold p109 p113 p123 p127
  ring

#print axioms node56_den

theorem node57_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node57_num

theorem node57_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node57_den

theorem node58_num (v N Y Z : K) : (p1 v N Y Z)*(p31 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31
  ring

#print axioms node58_num

theorem node58_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node58_den

theorem node59_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p31 v N Y Z)*(p1 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p31
  ring

#print axioms node59_num

theorem node59_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node59_den

theorem node60_num (v N Y Z : K) : (p126 v N Y Z)*(p1 v N Y Z) = (p126 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p126 p126part0 p126part1 p126part2 p126part3 p126part4 p126part5
  ring

#print axioms node60_num

theorem node60_den (v N Y Z : K) : (p127 v N Y Z)*(p31 v N Y Z) = (p131 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p127 p131 p31
  ring

#print axioms node60_den

theorem node61_num (v N Y Z : K) : p133 v N Y Z = (p133 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p133
  ring

#print axioms node61_num

theorem node61_den (v N Y Z : K) : p134 v N Y Z = (p134 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p134
  ring

#print axioms node61_den

theorem node62_num (v N Y Z : K) : (p126 v N Y Z)*(p133 v N Y Z) = (p136 v N Y Z)*(p138 v N Y Z) := by
  unfold p126 p133 p136 p138 p126part0 p126part1 p126part2 p126part3 p126part4 p126part5 p136part0 p136part1 p136part2 p136part3 p136part4 p136part5 p136part6 p136part7 p136part8 p136part9 p136part10 p136part11 p136part12 p136part13
  ring

#print axioms node62_num

theorem node62_den (v N Y Z : K) : (p131 v N Y Z)*(p134 v N Y Z) = (p137 v N Y Z)*(p138 v N Y Z) := by
  unfold p131 p134 p137 p138 p137part0 p137part1 p137part2 p137part3
  ring

#print axioms node62_den

theorem node64_num (v N Y Z : K) : (p102 v N Y Z)*(p1 v N Y Z) = (p102 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p102
  ring

#print axioms node64_num

theorem node64_den (v N Y Z : K) : (p103 v N Y Z)*(p1 v N Y Z) = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node64_den

theorem node65_num (v N Y Z : K) : (p0 v N Y Z)*(p103 v N Y Z)+(p102 v N Y Z)*(p1 v N Y Z) = (p102 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p102 p103
  ring

#print axioms node65_num

theorem node65_den (v N Y Z : K) : (p1 v N Y Z)*(p103 v N Y Z) = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node65_den

theorem node67_num (v N Y Z : K) : (p105 v N Y Z)*(p142 v N Y Z) = (p108 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p105 p108 p142
  ring

#print axioms node67_num

theorem node67_den (v N Y Z : K) : (p106 v N Y Z)*(p1 v N Y Z) = (p106 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p106
  ring

#print axioms node67_den

theorem node68_num (v N Y Z : K) : (p102 v N Y Z)*(p106 v N Y Z)+(p108 v N Y Z)*(p103 v N Y Z) = (p143 v N Y Z)*(p114 v N Y Z) := by
  unfold p102 p103 p106 p108 p114 p143 p143part0 p143part1 p143part2 p143part3
  ring

#print axioms node68_num

theorem node68_den (v N Y Z : K) : (p103 v N Y Z)*(p106 v N Y Z) = (p144 v N Y Z)*(p114 v N Y Z) := by
  unfold p103 p106 p114 p144
  ring

#print axioms node68_den

theorem node70_num (v N Y Z : K) : (p118 v N Y Z)*(p148 v N Y Z) = (p122 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p118 p122 p148
  ring

#print axioms node70_num

theorem node70_den (v N Y Z : K) : (p119 v N Y Z)*(p1 v N Y Z) = (p119 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p119
  ring

#print axioms node70_den

theorem node71_num (v N Y Z : K) : (p143 v N Y Z)*(p119 v N Y Z)+(p122 v N Y Z)*(p144 v N Y Z) = (p149 v N Y Z)*(p106 v N Y Z) := by
  unfold p106 p119 p122 p143 p144 p149 p143part0 p143part1 p143part2 p143part3 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5
  ring

#print axioms node71_num

theorem node71_den (v N Y Z : K) : (p144 v N Y Z)*(p119 v N Y Z) = (p150 v N Y Z)*(p106 v N Y Z) := by
  unfold p106 p119 p144 p150
  ring

#print axioms node71_den

theorem node72_num (v N Y Z : K) : (p1 v N Y Z)*(p142 v N Y Z) = (p142 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p142
  ring

#print axioms node72_num

theorem node72_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node72_den

theorem node73_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p142 v N Y Z)*(p1 v N Y Z) = (p142 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p142
  ring

#print axioms node73_num

theorem node73_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node73_den

theorem node74_num (v N Y Z : K) : (p149 v N Y Z)*(p1 v N Y Z) = (p149 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p149 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5
  ring

#print axioms node74_num

theorem node74_den (v N Y Z : K) : (p150 v N Y Z)*(p142 v N Y Z) = (p154 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p142 p150 p154
  ring

#print axioms node74_den

theorem factor3 (v N Y Z : K) : p3 v N Y Z = (((f0 v N Y Z)^8*((f1 v N Y Z)^10*(f2 v N Y Z)^1))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 p3
  ring

#print axioms factor3

theorem factor6 (v N Y Z : K) : p6 v N Y Z = (((f0 v N Y Z)^12*(f1 v N Y Z)^18)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p6
  ring

#print axioms factor6

theorem factor9 (v N Y Z : K) : p9 v N Y Z = (f5 v N Y Z)^1 := by
  unfold f5 p9
  ring

#print axioms factor9

theorem factor16 (v N Y Z : K) : p16 v N Y Z = ((f0 v N Y Z)^10*((f1 v N Y Z)^18*(f4 v N Y Z)^1)) := by
  unfold f0 f1 f4 p16
  ring

#print axioms factor16

theorem factor19 (v N Y Z : K) : p19 v N Y Z = (f6 v N Y Z)^2 := by
  unfold f6 p19
  ring

#print axioms factor19

theorem factor26 (v N Y Z : K) : p26 v N Y Z = (((f0 v N Y Z)^6*(f1 v N Y Z)^8)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p26
  ring

#print axioms factor26

theorem factor29 (v N Y Z : K) : p29 v N Y Z = (((f0 v N Y Z)^8*(f1 v N Y Z)^10)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p29
  ring

#print axioms factor29

theorem factor1 (v N Y Z : K) : p1 v N Y Z = 1 := by
  unfold p1
  ring

#print axioms factor1

theorem factor31 (v N Y Z : K) : p31 v N Y Z = ((f8 v N Y Z)^1*(f1 v N Y Z)^2) := by
  unfold f1 f8 p31
  ring

#print axioms factor31

theorem factor44 (v N Y Z : K) : p44 v N Y Z = ((((-1 : K)/(1 : K))*(f0 v N Y Z)^4)*((f1 v N Y Z)^4*((f11 v N Y Z)^1*(f6 v N Y Z)^2))) := by
  unfold f0 f1 f11 f6 p44
  ring

#print axioms factor44

theorem factor53 (v N Y Z : K) : p53 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^8*(f1 v N Y Z)^12))*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p53
  ring

#print axioms factor53

theorem factor56 (v N Y Z : K) : p56 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^10*(f1 v N Y Z)^14))*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p56
  ring

#print axioms factor56

theorem factor71 (v N Y Z : K) : p71 v N Y Z = ((f0 v N Y Z)^2*((f11 v N Y Z)^1*(f6 v N Y Z)^2)) := by
  unfold f0 f11 f6 p71
  ring

#print axioms factor71

theorem factor79 (v N Y Z : K) : p79 v N Y Z = (((f7 v N Y Z)^1*((f0 v N Y Z)^8*(f1 v N Y Z)^10))*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f7 p79
  ring

#print axioms factor79

theorem factor82 (v N Y Z : K) : p82 v N Y Z = (((f7 v N Y Z)^1*((f0 v N Y Z)^10*(f1 v N Y Z)^12))*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f7 p82
  ring

#print axioms factor82

theorem factor94 (v N Y Z : K) : p94 v N Y Z = (((((-1 : K)/(1 : K))*(f12 v N Y Z)^1)*((f0 v N Y Z)^2*(f1 v N Y Z)^2))*(((f11 v N Y Z)^1*(f6 v N Y Z)^2)*((f13 v N Y Z)^1*(f14 v N Y Z)^1))) := by
  unfold f0 f1 f11 f12 f13 f14 f6 p94
  ring

#print axioms factor94

theorem factor103 (v N Y Z : K) : p103 v N Y Z = (((((-1 : K)/(1 : K))*(f7 v N Y Z)^1)*((f0 v N Y Z)^6*(f1 v N Y Z)^8))*(((f9 v N Y Z)^1*(f10 v N Y Z)^1)*((f2 v N Y Z)^2*((f3 v N Y Z)^2*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f10 f2 f3 f4 f7 f9 p103
  ring

#print axioms factor103

theorem factor106 (v N Y Z : K) : p106 v N Y Z = ((((f7 v N Y Z)^1*(f0 v N Y Z)^8)*((f1 v N Y Z)^10*(f9 v N Y Z)^1))*(((f10 v N Y Z)^1*(f2 v N Y Z)^2)*((f3 v N Y Z)^2*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f10 f2 f3 f4 f7 f9 p106
  ring

#print axioms factor106

theorem factor119 (v N Y Z : K) : p119 v N Y Z = (((((-1 : K)/(1 : K))*(f7 v N Y Z)^1)*((f0 v N Y Z)^10*(f1 v N Y Z)^12))*(((f9 v N Y Z)^1*(f10 v N Y Z)^1)*((f2 v N Y Z)^2*((f3 v N Y Z)^2*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f10 f2 f3 f4 f7 f9 p119
  ring

#print axioms factor119

theorem factor134 (v N Y Z : K) : p134 v N Y Z = (((f0 v N Y Z)^2*(f1 v N Y Z)^2)*((f11 v N Y Z)^1*(f6 v N Y Z)^2)) := by
  unfold f0 f1 f11 f6 p134
  ring

#print axioms factor134

theorem factor142 (v N Y Z : K) : p142 v N Y Z = (f8 v N Y Z)^1 := by
  unfold f8 p142
  ring

#print axioms factor142

theorem factorCommon (v N Y Z : K) : p157 v N Y Z = ((((f0 v N Y Z)^12*(f1 v N Y Z)^14)*((f2 v N Y Z)^2*((f3 v N Y Z)^2*(f4 v N Y Z)^1)))*(((f5 v N Y Z)^1*((f6 v N Y Z)^2*(f7 v N Y Z)^1))*((f8 v N Y Z)^1*((f9 v N Y Z)^1*(f10 v N Y Z)^1)))) := by
  unfold f0 f1 f10 f2 f3 f4 f5 f6 f7 f8 f9 p157 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p11 v N Y Z)*(p156 v N Y Z) = p157 v N Y Z := by
  unfold p11 p156 p157 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p21 v N Y Z)*(p159 v N Y Z) = p157 v N Y Z := by
  unfold p157 p159 p21 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : (p47 v N Y Z)*(p161 v N Y Z) = p157 v N Y Z := by
  unfold p157 p161 p47 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms common2

theorem common3 (v N Y Z : K) : (p74 v N Y Z)*(p163 v N Y Z) = p157 v N Y Z := by
  unfold p157 p163 p74 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms common3

theorem common4 (v N Y Z : K) : (p97 v N Y Z)*(p165 v N Y Z) = p157 v N Y Z := by
  unfold p157 p165 p97 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms common4

theorem common5 (v N Y Z : K) : (p137 v N Y Z)*(p167 v N Y Z) = p157 v N Y Z := by
  unfold p137 p157 p167 p137part0 p137part1 p137part2 p137part3 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms common5

theorem common6 (v N Y Z : K) : (p154 v N Y Z)*(p169 v N Y Z) = p157 v N Y Z := by
  unfold p154 p157 p169 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms common6

theorem common7 (v N Y Z : K) : (p3 v N Y Z)*(p171 v N Y Z) = p157 v N Y Z := by
  unfold p157 p171 p3 p157part0 p157part1 p157part2 p157part3 p157part4 p157part5
  ring

#print axioms common7

theorem cleared_sum (v N Y Z : K) : (((((p5 v N Y Z)*(p156 v N Y Z))+((p15 v N Y Z)*(p159 v N Y Z)))+(((p46 v N Y Z)*(p161 v N Y Z))+((p73 v N Y Z)*(p163 v N Y Z))))+((((p96 v N Y Z)*(p165 v N Y Z))+((p136 v N Y Z)*(p167 v N Y Z)))+(-((p149 v N Y Z)*(p169 v N Y Z))+-((p2 v N Y Z)*(p171 v N Y Z))))) = 0 := by
  unfold p136 p149 p15 p156 p159 p161 p163 p165 p167 p169 p171 p2 p46 p5 p73 p96 p136part0 p136part1 p136part2 p136part3 p136part4 p136part5 p136part6 p136part7 p136part8 p136part9 p136part10 p136part11 p136part12 p136part13 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p73part0 p73part1 p73part2
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal34Polynomial811
