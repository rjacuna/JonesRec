import JonesRec.Skein.K811PhysicalSecondLocal10Data811

/-! Generated from original selected local class exact DAG SHA256 736cb22cb40bf61fc04ad904da2078d010c4649ad11070e3cff0ff897c755b6b. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal10Polynomial811
open K811PhysicalSecondLocal10Data811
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

theorem node26_den (v N Y Z : K) : p6 v N Y Z = (p6 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p6
  ring

#print axioms node26_den

theorem node27_num (v N Y Z : K) : (p55 v N Y Z)*(p31 v N Y Z) = (p57 v N Y Z)*(p34 v N Y Z) := by
  unfold p31 p34 p55 p57
  ring

#print axioms node27_num

theorem node27_den (v N Y Z : K) : (p6 v N Y Z)*(p1 v N Y Z) = (p58 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p34 p58 p6
  ring

#print axioms node27_den

theorem node28_num (v N Y Z : K) : (p52 v N Y Z)*(p58 v N Y Z)+(p57 v N Y Z)*(p53 v N Y Z) = (p61 v N Y Z)*(p53 v N Y Z) := by
  unfold p52 p53 p57 p58 p61
  ring

#print axioms node28_num

theorem node28_den (v N Y Z : K) : (p53 v N Y Z)*(p58 v N Y Z) = (p58 v N Y Z)*(p53 v N Y Z) := by
  unfold p53 p58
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

theorem node32_num (v N Y Z : K) : (p61 v N Y Z)*(p1 v N Y Z) = (p61 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p61
  ring

#print axioms node32_num

theorem node32_den (v N Y Z : K) : (p58 v N Y Z)*(p31 v N Y Z) = (p65 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31 p58 p65
  ring

#print axioms node32_den

theorem node33_num (v N Y Z : K) : p67 v N Y Z = (p67 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p67
  ring

#print axioms node33_num

theorem node33_den (v N Y Z : K) : p68 v N Y Z = (p68 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p68
  ring

#print axioms node33_den

theorem node34_num (v N Y Z : K) : (p61 v N Y Z)*(p67 v N Y Z) = (p70 v N Y Z)*(p71 v N Y Z) := by
  unfold p61 p67 p70 p71 p70part0 p70part1 p70part2
  ring

#print axioms node34_num

theorem node34_den (v N Y Z : K) : (p65 v N Y Z)*(p68 v N Y Z) = (p47 v N Y Z)*(p71 v N Y Z) := by
  unfold p47 p65 p68 p71
  ring

#print axioms node34_den

theorem node35_num (v N Y Z : K) : p75 v N Y Z = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p75
  ring

#print axioms node35_num

theorem node35_den (v N Y Z : K) : p76 v N Y Z = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76
  ring

#print axioms node35_den

theorem node36_num (v N Y Z : K) : (p75 v N Y Z)*(p1 v N Y Z) = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p75
  ring

#print axioms node36_num

theorem node36_den (v N Y Z : K) : (p76 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76
  ring

#print axioms node36_den

theorem node37_num (v N Y Z : K) : (p0 v N Y Z)*(p76 v N Y Z)+(p75 v N Y Z)*(p1 v N Y Z) = (p75 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p75 p76
  ring

#print axioms node37_num

theorem node37_den (v N Y Z : K) : (p1 v N Y Z)*(p76 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76
  ring

#print axioms node37_den

theorem node38_num (v N Y Z : K) : p78 v N Y Z = (p78 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p78
  ring

#print axioms node38_num

theorem node38_den (v N Y Z : K) : p79 v N Y Z = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79
  ring

#print axioms node38_den

theorem node39_num (v N Y Z : K) : (p78 v N Y Z)*(p31 v N Y Z) = (p81 v N Y Z)*(p34 v N Y Z) := by
  unfold p31 p34 p78 p81
  ring

#print axioms node39_num

theorem node39_den (v N Y Z : K) : (p79 v N Y Z)*(p1 v N Y Z) = (p82 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p34 p79 p82
  ring

#print axioms node39_den

theorem node40_num (v N Y Z : K) : (p75 v N Y Z)*(p82 v N Y Z)+(p81 v N Y Z)*(p76 v N Y Z) = (p85 v N Y Z)*(p76 v N Y Z) := by
  unfold p75 p76 p81 p82 p85
  ring

#print axioms node40_num

theorem node40_den (v N Y Z : K) : (p76 v N Y Z)*(p82 v N Y Z) = (p82 v N Y Z)*(p76 v N Y Z) := by
  unfold p76 p82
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

theorem node44_num (v N Y Z : K) : (p85 v N Y Z)*(p1 v N Y Z) = (p85 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p85
  ring

#print axioms node44_num

theorem node44_den (v N Y Z : K) : (p82 v N Y Z)*(p1 v N Y Z) = (p82 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p82
  ring

#print axioms node44_den

theorem node45_num (v N Y Z : K) : p90 v N Y Z = (p90 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p90
  ring

#print axioms node45_num

theorem node45_den (v N Y Z : K) : p91 v N Y Z = (p91 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p91
  ring

#print axioms node45_den

theorem node46_num (v N Y Z : K) : (p85 v N Y Z)*(p90 v N Y Z) = (p93 v N Y Z)*(p95 v N Y Z) := by
  unfold p85 p90 p93 p95
  ring

#print axioms node46_num

theorem node46_den (v N Y Z : K) : (p82 v N Y Z)*(p91 v N Y Z) = (p94 v N Y Z)*(p95 v N Y Z) := by
  unfold p82 p91 p94 p95 p94part0 p94part1 p94part2
  ring

#print axioms node46_den

theorem node47_num (v N Y Z : K) : p99 v N Y Z = (p99 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p99
  ring

#print axioms node47_num

theorem node47_den (v N Y Z : K) : p100 v N Y Z = (p100 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p100
  ring

#print axioms node47_den

theorem node48_num (v N Y Z : K) : (p99 v N Y Z)*(p1 v N Y Z) = (p99 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p99
  ring

#print axioms node48_num

theorem node48_den (v N Y Z : K) : (p100 v N Y Z)*(p1 v N Y Z) = (p100 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p100
  ring

#print axioms node48_den

theorem node49_num (v N Y Z : K) : (p0 v N Y Z)*(p100 v N Y Z)+(p99 v N Y Z)*(p1 v N Y Z) = (p99 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p100 p99
  ring

#print axioms node49_num

theorem node49_den (v N Y Z : K) : (p1 v N Y Z)*(p100 v N Y Z) = (p100 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p100
  ring

#print axioms node49_den

theorem node50_num (v N Y Z : K) : p102 v N Y Z = (p102 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p102
  ring

#print axioms node50_num

theorem node50_den (v N Y Z : K) : p103 v N Y Z = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node50_den

theorem node51_num (v N Y Z : K) : (p102 v N Y Z)*(p31 v N Y Z) = (p105 v N Y Z)*(p34 v N Y Z) := by
  unfold p102 p105 p31 p34
  ring

#print axioms node51_num

theorem node51_den (v N Y Z : K) : (p103 v N Y Z)*(p1 v N Y Z) = (p106 v N Y Z)*(p34 v N Y Z) := by
  unfold p1 p103 p106 p34
  ring

#print axioms node51_den

theorem node52_num (v N Y Z : K) : (p99 v N Y Z)*(p106 v N Y Z)+(p105 v N Y Z)*(p100 v N Y Z) = (p109 v N Y Z)*(p100 v N Y Z) := by
  unfold p100 p105 p106 p109 p99 p109part0 p109part1 p109part2 p109part3
  ring

#print axioms node52_num

theorem node52_den (v N Y Z : K) : (p100 v N Y Z)*(p106 v N Y Z) = (p106 v N Y Z)*(p100 v N Y Z) := by
  unfold p100 p106
  ring

#print axioms node52_den

theorem node53_num (v N Y Z : K) : p113 v N Y Z = (p113 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p113
  ring

#print axioms node53_num

theorem node53_den (v N Y Z : K) : p114 v N Y Z = (p114 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p114
  ring

#print axioms node53_den

theorem node55_num (v N Y Z : K) : (p113 v N Y Z)*(p116 v N Y Z) = (p117 v N Y Z)*(p18 v N Y Z) := by
  unfold p113 p116 p117 p18
  ring

#print axioms node55_num

theorem node55_den (v N Y Z : K) : (p114 v N Y Z)*(p1 v N Y Z) = (p118 v N Y Z)*(p18 v N Y Z) := by
  unfold p1 p114 p118 p18
  ring

#print axioms node55_den

theorem node56_num (v N Y Z : K) : (p109 v N Y Z)*(p118 v N Y Z)+(p117 v N Y Z)*(p106 v N Y Z) = (p121 v N Y Z)*(p106 v N Y Z) := by
  unfold p106 p109 p117 p118 p121 p109part0 p109part1 p109part2 p109part3 p121part0 p121part1 p121part2 p121part3 p121part4 p121part5
  ring

#print axioms node56_num

theorem node56_den (v N Y Z : K) : (p106 v N Y Z)*(p118 v N Y Z) = (p118 v N Y Z)*(p106 v N Y Z) := by
  unfold p106 p118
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

theorem node60_num (v N Y Z : K) : (p121 v N Y Z)*(p1 v N Y Z) = (p121 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p121 p121part0 p121part1 p121part2 p121part3 p121part4 p121part5
  ring

#print axioms node60_num

theorem node60_den (v N Y Z : K) : (p118 v N Y Z)*(p31 v N Y Z) = (p125 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p118 p125 p31
  ring

#print axioms node60_den

theorem node61_num (v N Y Z : K) : p127 v N Y Z = (p127 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p127
  ring

#print axioms node61_num

theorem node61_den (v N Y Z : K) : p128 v N Y Z = (p128 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p128
  ring

#print axioms node61_den

theorem node62_num (v N Y Z : K) : (p121 v N Y Z)*(p127 v N Y Z) = (p130 v N Y Z)*(p132 v N Y Z) := by
  unfold p121 p127 p130 p132 p121part0 p121part1 p121part2 p121part3 p121part4 p121part5 p130part0 p130part1 p130part2 p130part3 p130part4 p130part5 p130part6 p130part7 p130part8 p130part9 p130part10 p130part11 p130part12 p130part13
  ring

#print axioms node62_num

theorem node62_den (v N Y Z : K) : (p125 v N Y Z)*(p128 v N Y Z) = (p131 v N Y Z)*(p132 v N Y Z) := by
  unfold p125 p128 p131 p132 p131part0 p131part1 p131part2 p131part3 p131part4 p131part5
  ring

#print axioms node62_den

theorem node64_num (v N Y Z : K) : (p99 v N Y Z)*(p1 v N Y Z) = (p99 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p99
  ring

#print axioms node64_num

theorem node64_den (v N Y Z : K) : (p100 v N Y Z)*(p1 v N Y Z) = (p100 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p100
  ring

#print axioms node64_den

theorem node65_num (v N Y Z : K) : (p0 v N Y Z)*(p100 v N Y Z)+(p99 v N Y Z)*(p1 v N Y Z) = (p99 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p100 p99
  ring

#print axioms node65_num

theorem node65_den (v N Y Z : K) : (p1 v N Y Z)*(p100 v N Y Z) = (p100 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p100
  ring

#print axioms node65_den

theorem node67_num (v N Y Z : K) : (p102 v N Y Z)*(p136 v N Y Z) = (p105 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p102 p105 p136
  ring

#print axioms node67_num

theorem node67_den (v N Y Z : K) : (p103 v N Y Z)*(p1 v N Y Z) = (p103 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p103
  ring

#print axioms node67_den

theorem node68_num (v N Y Z : K) : (p99 v N Y Z)*(p103 v N Y Z)+(p105 v N Y Z)*(p100 v N Y Z) = (p137 v N Y Z)*(p100 v N Y Z) := by
  unfold p100 p103 p105 p137 p99 p137part0 p137part1 p137part2 p137part3
  ring

#print axioms node68_num

theorem node68_den (v N Y Z : K) : (p100 v N Y Z)*(p103 v N Y Z) = (p103 v N Y Z)*(p100 v N Y Z) := by
  unfold p100 p103
  ring

#print axioms node68_den

theorem node70_num (v N Y Z : K) : (p113 v N Y Z)*(p141 v N Y Z) = (p117 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p113 p117 p141
  ring

#print axioms node70_num

theorem node70_den (v N Y Z : K) : (p114 v N Y Z)*(p1 v N Y Z) = (p114 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p114
  ring

#print axioms node70_den

theorem node71_num (v N Y Z : K) : (p137 v N Y Z)*(p114 v N Y Z)+(p117 v N Y Z)*(p103 v N Y Z) = (p142 v N Y Z)*(p103 v N Y Z) := by
  unfold p103 p114 p117 p137 p142 p137part0 p137part1 p137part2 p137part3 p142part0 p142part1 p142part2 p142part3 p142part4 p142part5
  ring

#print axioms node71_num

theorem node71_den (v N Y Z : K) : (p103 v N Y Z)*(p114 v N Y Z) = (p114 v N Y Z)*(p103 v N Y Z) := by
  unfold p103 p114
  ring

#print axioms node71_den

theorem node72_num (v N Y Z : K) : (p1 v N Y Z)*(p136 v N Y Z) = (p136 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p136
  ring

#print axioms node72_num

theorem node72_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node72_den

theorem node73_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p136 v N Y Z)*(p1 v N Y Z) = (p136 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p136
  ring

#print axioms node73_num

theorem node73_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node73_den

theorem node74_num (v N Y Z : K) : (p142 v N Y Z)*(p1 v N Y Z) = (p142 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p142 p142part0 p142part1 p142part2 p142part3 p142part4 p142part5
  ring

#print axioms node74_num

theorem node74_den (v N Y Z : K) : (p114 v N Y Z)*(p136 v N Y Z) = (p146 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p114 p136 p146
  ring

#print axioms node74_den

theorem factor3 (v N Y Z : K) : p3 v N Y Z = (((f0 v N Y Z)^6*((f1 v N Y Z)^6*(f2 v N Y Z)^1))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 p3
  ring

#print axioms factor3

theorem factor6 (v N Y Z : K) : p6 v N Y Z = (((f0 v N Y Z)^10*(f1 v N Y Z)^14)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p6
  ring

#print axioms factor6

theorem factor9 (v N Y Z : K) : p9 v N Y Z = (f5 v N Y Z)^1 := by
  unfold f5 p9
  ring

#print axioms factor9

theorem factor16 (v N Y Z : K) : p16 v N Y Z = ((f0 v N Y Z)^8*((f1 v N Y Z)^14*(f4 v N Y Z)^1)) := by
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

theorem factor31 (v N Y Z : K) : p31 v N Y Z = ((f10 v N Y Z)^1*(f1 v N Y Z)^2) := by
  unfold f1 f10 p31
  ring

#print axioms factor31

theorem factor44 (v N Y Z : K) : p44 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^2*(f13 v N Y Z)^1))*((f6 v N Y Z)^2*((f7 v N Y Z)^1*(f8 v N Y Z)^1))) := by
  unfold f0 f13 f6 f7 f8 p44
  ring

#print axioms factor44

theorem factor53 (v N Y Z : K) : p53 v N Y Z = (((f0 v N Y Z)^8*(f1 v N Y Z)^12)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p53
  ring

#print axioms factor53

theorem factor68 (v N Y Z : K) : p68 v N Y Z = ((((-1 : K)/(1 : K))*(f13 v N Y Z)^1)*((f6 v N Y Z)^2*((f7 v N Y Z)^1*(f8 v N Y Z)^1))) := by
  unfold f13 f6 f7 f8 p68
  ring

#print axioms factor68

theorem factor76 (v N Y Z : K) : p76 v N Y Z = (((f9 v N Y Z)^1*((f0 v N Y Z)^6*(f1 v N Y Z)^6))*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f9 p76
  ring

#print axioms factor76

theorem factor79 (v N Y Z : K) : p79 v N Y Z = (((f9 v N Y Z)^1*((f0 v N Y Z)^8*(f1 v N Y Z)^8))*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f9 p79
  ring

#print axioms factor79

theorem factor91 (v N Y Z : K) : p91 v N Y Z = (((((-1 : K)/(1 : K))*(f14 v N Y Z)^1)*((f0 v N Y Z)^2*(f1 v N Y Z)^2))*(((f13 v N Y Z)^1*(f6 v N Y Z)^2)*((f7 v N Y Z)^1*(f8 v N Y Z)^1))) := by
  unfold f0 f1 f13 f14 f6 f7 f8 p91
  ring

#print axioms factor91

theorem factor100 (v N Y Z : K) : p100 v N Y Z = ((((f9 v N Y Z)^1*(f0 v N Y Z)^4)*((f1 v N Y Z)^4*((f11 v N Y Z)^1*(f12 v N Y Z)^1)))*(((f2 v N Y Z)^2*(f3 v N Y Z)^2)*((f7 v N Y Z)^1*((f8 v N Y Z)^1*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f11 f12 f2 f3 f4 f7 f8 f9 p100
  ring

#print axioms factor100

theorem factor103 (v N Y Z : K) : p103 v N Y Z = ((((f9 v N Y Z)^1*(f0 v N Y Z)^6)*((f1 v N Y Z)^6*((f11 v N Y Z)^1*(f12 v N Y Z)^1)))*(((f2 v N Y Z)^2*(f3 v N Y Z)^2)*((f7 v N Y Z)^1*((f8 v N Y Z)^1*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f11 f12 f2 f3 f4 f7 f8 f9 p103
  ring

#print axioms factor103

theorem factor114 (v N Y Z : K) : p114 v N Y Z = ((((f9 v N Y Z)^1*(f0 v N Y Z)^8)*((f1 v N Y Z)^8*((f11 v N Y Z)^1*(f12 v N Y Z)^1)))*(((f2 v N Y Z)^2*(f3 v N Y Z)^2)*((f7 v N Y Z)^1*((f8 v N Y Z)^1*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f11 f12 f2 f3 f4 f7 f8 f9 p114
  ring

#print axioms factor114

theorem factor128 (v N Y Z : K) : p128 v N Y Z = (((f0 v N Y Z)^2*(f1 v N Y Z)^2)*((f13 v N Y Z)^1*(f6 v N Y Z)^2)) := by
  unfold f0 f1 f13 f6 p128
  ring

#print axioms factor128

theorem factor136 (v N Y Z : K) : p136 v N Y Z = (f10 v N Y Z)^1 := by
  unfold f10 p136
  ring

#print axioms factor136

theorem factorCommon (v N Y Z : K) : p149 v N Y Z = ((((f0 v N Y Z)^10*((f1 v N Y Z)^10*(f2 v N Y Z)^2))*((f3 v N Y Z)^2*((f4 v N Y Z)^1*(f5 v N Y Z)^1)))*(((f6 v N Y Z)^2*((f7 v N Y Z)^1*(f8 v N Y Z)^1))*(((f9 v N Y Z)^1*(f10 v N Y Z)^1)*((f11 v N Y Z)^1*(f12 v N Y Z)^1)))) := by
  unfold f0 f1 f10 f11 f12 f2 f3 f4 f5 f6 f7 f8 f9 p149 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p11 v N Y Z)*(p148 v N Y Z) = p149 v N Y Z := by
  unfold p11 p148 p149 p148part0 p148part1 p148part2 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p21 v N Y Z)*(p151 v N Y Z) = p149 v N Y Z := by
  unfold p149 p151 p21 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9 p151part0 p151part1 p151part2
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : (p47 v N Y Z)*(p153 v N Y Z) = p149 v N Y Z := by
  unfold p149 p153 p47 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9
  ring

#print axioms common2

theorem common3 (v N Y Z : K) : (p47 v N Y Z)*(p153 v N Y Z) = p149 v N Y Z := by
  unfold p149 p153 p47 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9
  ring

#print axioms common3

theorem common4 (v N Y Z : K) : (p94 v N Y Z)*(p156 v N Y Z) = p149 v N Y Z := by
  unfold p149 p156 p94 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9 p94part0 p94part1 p94part2
  ring

#print axioms common4

theorem common5 (v N Y Z : K) : (p131 v N Y Z)*(p158 v N Y Z) = p149 v N Y Z := by
  unfold p131 p149 p158 p131part0 p131part1 p131part2 p131part3 p131part4 p131part5 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9
  ring

#print axioms common5

theorem common6 (v N Y Z : K) : (p146 v N Y Z)*(p160 v N Y Z) = p149 v N Y Z := by
  unfold p146 p149 p160 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9
  ring

#print axioms common6

theorem common7 (v N Y Z : K) : (p3 v N Y Z)*(p162 v N Y Z) = p149 v N Y Z := by
  unfold p149 p162 p3 p149part0 p149part1 p149part2 p149part3 p149part4 p149part5 p149part6 p149part7 p149part8 p149part9 p162part0 p162part1 p162part2
  ring

#print axioms common7

theorem cleared_sum (v N Y Z : K) : (((((p5 v N Y Z)*(p148 v N Y Z))+((p15 v N Y Z)*(p151 v N Y Z)))+(((p46 v N Y Z)*(p153 v N Y Z))+((p70 v N Y Z)*(p153 v N Y Z))))+((((p93 v N Y Z)*(p156 v N Y Z))+((p130 v N Y Z)*(p158 v N Y Z)))+(-((p142 v N Y Z)*(p160 v N Y Z))+-((p2 v N Y Z)*(p162 v N Y Z))))) = 0 := by
  unfold p130 p142 p148 p15 p151 p153 p156 p158 p160 p162 p2 p46 p5 p70 p93 p130part0 p130part1 p130part2 p130part3 p130part4 p130part5 p130part6 p130part7 p130part8 p130part9 p130part10 p130part11 p130part12 p130part13 p142part0 p142part1 p142part2 p142part3 p142part4 p142part5 p148part0 p148part1 p148part2 p151part0 p151part1 p151part2 p162part0 p162part1 p162part2 p70part0 p70part1 p70part2
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal10Polynomial811
