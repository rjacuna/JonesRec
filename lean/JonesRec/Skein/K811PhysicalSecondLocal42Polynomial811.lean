import JonesRec.Skein.K811PhysicalSecondLocal42Data811

/-! Generated from original selected local class exact DAG SHA256 6bbd6c1ae8852d061c6e41b0ba7ee3712b4fcfabf48eeaa167ecdf169b158d63. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal42Polynomial811
open K811PhysicalSecondLocal42Data811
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
  unfold p37 p43 p46 p48 p46part0 p46part1 p46part2 p46part3
  ring

#print axioms node22_num

theorem node22_den (v N Y Z : K) : (p41 v N Y Z)*(p44 v N Y Z) = (p47 v N Y Z)*(p48 v N Y Z) := by
  unfold p41 p44 p47 p48 p47part0 p47part1 p47part2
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

theorem node28_num (v N Y Z : K) : (p52 v N Y Z)*(p59 v N Y Z)+(p58 v N Y Z)*(p53 v N Y Z) = (p62 v N Y Z)*(p53 v N Y Z) := by
  unfold p52 p53 p58 p59 p62
  ring

#print axioms node28_num

theorem node28_den (v N Y Z : K) : (p53 v N Y Z)*(p59 v N Y Z) = (p59 v N Y Z)*(p53 v N Y Z) := by
  unfold p53 p59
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

theorem node30_num (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node30_num

theorem node30_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node30_den

theorem node31_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1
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

theorem node32_den (v N Y Z : K) : (p59 v N Y Z)*(p1 v N Y Z) = (p59 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p59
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

theorem node34_num (v N Y Z : K) : (p62 v N Y Z)*(p67 v N Y Z) = (p70 v N Y Z)*(p72 v N Y Z) := by
  unfold p62 p67 p70 p72 p70part0 p70part1 p70part2
  ring

#print axioms node34_num

theorem node34_den (v N Y Z : K) : (p59 v N Y Z)*(p68 v N Y Z) = (p71 v N Y Z)*(p72 v N Y Z) := by
  unfold p59 p68 p71 p72 p71part0 p71part1 p71part2 p71part3
  ring

#print axioms node34_den

theorem node35_num (v N Y Z : K) : p76 v N Y Z = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76 p76part0 p76part1 p76part2 p76part3
  ring

#print axioms node35_num

theorem node35_den (v N Y Z : K) : p77 v N Y Z = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p77 p77part0 p77part1 p77part2
  ring

#print axioms node35_den

theorem node36_num (v N Y Z : K) : (p76 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76 p76part0 p76part1 p76part2 p76part3
  ring

#print axioms node36_num

theorem node36_den (v N Y Z : K) : (p77 v N Y Z)*(p1 v N Y Z) = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p77 p77part0 p77part1 p77part2
  ring

#print axioms node36_den

theorem node37_num (v N Y Z : K) : (p0 v N Y Z)*(p77 v N Y Z)+(p76 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p76 p77 p76part0 p76part1 p76part2 p76part3 p77part0 p77part1 p77part2
  ring

#print axioms node37_num

theorem node37_den (v N Y Z : K) : (p1 v N Y Z)*(p77 v N Y Z) = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p77 p77part0 p77part1 p77part2
  ring

#print axioms node37_den

theorem node38_num (v N Y Z : K) : p79 v N Y Z = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79 p79part0 p79part1 p79part2 p79part3
  ring

#print axioms node38_num

theorem node38_den (v N Y Z : K) : p80 v N Y Z = (p80 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p80 p80part0 p80part1 p80part2
  ring

#print axioms node38_den

theorem node39_num (v N Y Z : K) : (p79 v N Y Z)*(p31 v N Y Z) = (p82 v N Y Z)*(p84 v N Y Z) := by
  unfold p31 p79 p82 p84 p79part0 p79part1 p79part2 p79part3 p82part0 p82part1 p82part2 p82part3
  ring

#print axioms node39_num

theorem node39_den (v N Y Z : K) : (p80 v N Y Z)*(p1 v N Y Z) = (p83 v N Y Z)*(p84 v N Y Z) := by
  unfold p1 p80 p83 p84 p80part0 p80part1 p80part2 p83part0 p83part1 p83part2
  ring

#print axioms node39_den

theorem node40_num (v N Y Z : K) : (p76 v N Y Z)*(p83 v N Y Z)+(p82 v N Y Z)*(p77 v N Y Z) = (p87 v N Y Z)*(p89 v N Y Z) := by
  unfold p76 p77 p82 p83 p87 p89 p76part0 p76part1 p76part2 p76part3 p77part0 p77part1 p77part2 p82part0 p82part1 p82part2 p82part3 p83part0 p83part1 p83part2 p87part0 p87part1 p87part2 p87part3 p87part4 p87part5 p87part6 p89part0 p89part1 p89part2
  ring

#print axioms node40_num

theorem node40_den (v N Y Z : K) : (p77 v N Y Z)*(p83 v N Y Z) = (p88 v N Y Z)*(p89 v N Y Z) := by
  unfold p77 p83 p88 p89 p77part0 p77part1 p77part2 p83part0 p83part1 p83part2 p88part0 p88part1 p88part2 p89part0 p89part1 p89part2
  ring

#print axioms node40_den

theorem node41_num (v N Y Z : K) : p93 v N Y Z = (p93 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p93 p93part0 p93part1 p93part2
  ring

#print axioms node41_num

theorem node41_den (v N Y Z : K) : p94 v N Y Z = (p94 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p94 p94part0 p94part1 p94part2
  ring

#print axioms node41_den

theorem node43_num (v N Y Z : K) : (p93 v N Y Z)*(p96 v N Y Z) = (p97 v N Y Z)*(p99 v N Y Z) := by
  unfold p93 p96 p97 p99 p93part0 p93part1 p93part2 p97part0 p97part1 p97part2
  ring

#print axioms node43_num

theorem node43_den (v N Y Z : K) : (p94 v N Y Z)*(p1 v N Y Z) = (p98 v N Y Z)*(p99 v N Y Z) := by
  unfold p1 p94 p98 p99 p94part0 p94part1 p94part2 p98part0 p98part1 p98part2
  ring

#print axioms node43_den

theorem node44_num (v N Y Z : K) : (p87 v N Y Z)*(p98 v N Y Z)+(p97 v N Y Z)*(p88 v N Y Z) = (p102 v N Y Z)*(p88 v N Y Z) := by
  unfold p102 p87 p88 p97 p98 p102part0 p102part1 p102part2 p102part3 p102part4 p102part5 p102part6 p102part7 p102part8 p102part9 p87part0 p87part1 p87part2 p87part3 p87part4 p87part5 p87part6 p88part0 p88part1 p88part2 p97part0 p97part1 p97part2 p98part0 p98part1 p98part2
  ring

#print axioms node44_num

theorem node44_den (v N Y Z : K) : (p88 v N Y Z)*(p98 v N Y Z) = (p98 v N Y Z)*(p88 v N Y Z) := by
  unfold p88 p98 p88part0 p88part1 p88part2 p98part0 p98part1 p98part2
  ring

#print axioms node44_den

theorem node45_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node45_num

theorem node45_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node45_den

theorem node46_num (v N Y Z : K) : (p1 v N Y Z)*(p31 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p31
  ring

#print axioms node46_num

theorem node46_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node46_den

theorem node47_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p31 v N Y Z)*(p1 v N Y Z) = (p31 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p31
  ring

#print axioms node47_num

theorem node47_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node47_den

theorem node48_num (v N Y Z : K) : (p102 v N Y Z)*(p1 v N Y Z) = (p106 v N Y Z)*(p84 v N Y Z) := by
  unfold p1 p102 p106 p84 p102part0 p102part1 p102part2 p102part3 p102part4 p102part5 p102part6 p102part7 p102part8 p102part9 p106part0 p106part1 p106part2 p106part3 p106part4 p106part5 p106part6 p106part7 p106part8 p106part9
  ring

#print axioms node48_num

theorem node48_den (v N Y Z : K) : (p98 v N Y Z)*(p31 v N Y Z) = (p107 v N Y Z)*(p84 v N Y Z) := by
  unfold p107 p31 p84 p98 p107part0 p107part1 p107part2 p98part0 p98part1 p98part2
  ring

#print axioms node48_den

theorem node49_num (v N Y Z : K) : p110 v N Y Z = (p110 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p110
  ring

#print axioms node49_num

theorem node49_den (v N Y Z : K) : p111 v N Y Z = (p111 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p111
  ring

#print axioms node49_den

theorem node50_num (v N Y Z : K) : (p106 v N Y Z)*(p110 v N Y Z) = (p113 v N Y Z)*(p115 v N Y Z) := by
  unfold p106 p110 p113 p115 p106part0 p106part1 p106part2 p106part3 p106part4 p106part5 p106part6 p106part7 p106part8 p106part9 p113part0 p113part1 p113part2 p113part3 p113part4 p113part5 p113part6 p113part7 p113part8 p113part9 p113part10 p113part11 p113part12 p113part13 p113part14 p113part15 p113part16 p113part17 p113part18 p113part19 p113part20 p113part21 p113part22
  ring

#print axioms node50_num

theorem node50_den (v N Y Z : K) : (p107 v N Y Z)*(p111 v N Y Z) = (p114 v N Y Z)*(p115 v N Y Z) := by
  unfold p107 p111 p114 p115 p107part0 p107part1 p107part2 p114part0 p114part1 p114part2 p114part3 p114part4 p114part5 p114part6 p114part7
  ring

#print axioms node50_den

theorem node52_num (v N Y Z : K) : (p76 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p76 p76part0 p76part1 p76part2 p76part3
  ring

#print axioms node52_num

theorem node52_den (v N Y Z : K) : (p77 v N Y Z)*(p1 v N Y Z) = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p77 p77part0 p77part1 p77part2
  ring

#print axioms node52_den

theorem node53_num (v N Y Z : K) : (p0 v N Y Z)*(p77 v N Y Z)+(p76 v N Y Z)*(p1 v N Y Z) = (p76 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p76 p77 p76part0 p76part1 p76part2 p76part3 p77part0 p77part1 p77part2
  ring

#print axioms node53_num

theorem node53_den (v N Y Z : K) : (p1 v N Y Z)*(p77 v N Y Z) = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p77 p77part0 p77part1 p77part2
  ring

#print axioms node53_den

theorem node55_num (v N Y Z : K) : (p79 v N Y Z)*(p119 v N Y Z) = (p120 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p119 p120 p79 p120part0 p120part1 p120part2 p120part3 p79part0 p79part1 p79part2 p79part3
  ring

#print axioms node55_num

theorem node55_den (v N Y Z : K) : (p80 v N Y Z)*(p1 v N Y Z) = (p80 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p80 p80part0 p80part1 p80part2
  ring

#print axioms node55_den

theorem node56_num (v N Y Z : K) : (p76 v N Y Z)*(p80 v N Y Z)+(p120 v N Y Z)*(p77 v N Y Z) = (p122 v N Y Z)*(p89 v N Y Z) := by
  unfold p120 p122 p76 p77 p80 p89 p120part0 p120part1 p120part2 p120part3 p122part0 p122part1 p122part2 p122part3 p122part4 p122part5 p122part6 p76part0 p76part1 p76part2 p76part3 p77part0 p77part1 p77part2 p80part0 p80part1 p80part2 p89part0 p89part1 p89part2
  ring

#print axioms node56_num

theorem node56_den (v N Y Z : K) : (p77 v N Y Z)*(p80 v N Y Z) = (p123 v N Y Z)*(p89 v N Y Z) := by
  unfold p123 p77 p80 p89 p123part0 p123part1 p123part2 p77part0 p77part1 p77part2 p80part0 p80part1 p80part2 p89part0 p89part1 p89part2
  ring

#print axioms node56_den

theorem node58_num (v N Y Z : K) : (p93 v N Y Z)*(p127 v N Y Z) = (p128 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p127 p128 p93 p128part0 p128part1 p128part2 p93part0 p93part1 p93part2
  ring

#print axioms node58_num

theorem node58_den (v N Y Z : K) : (p94 v N Y Z)*(p1 v N Y Z) = (p94 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p94 p94part0 p94part1 p94part2
  ring

#print axioms node58_den

theorem node59_num (v N Y Z : K) : (p122 v N Y Z)*(p94 v N Y Z)+(p128 v N Y Z)*(p123 v N Y Z) = (p130 v N Y Z)*(p123 v N Y Z) := by
  unfold p122 p123 p128 p130 p94 p122part0 p122part1 p122part2 p122part3 p122part4 p122part5 p122part6 p123part0 p123part1 p123part2 p128part0 p128part1 p128part2 p130part0 p130part1 p130part2 p130part3 p130part4 p130part5 p130part6 p130part7 p130part8 p130part9 p94part0 p94part1 p94part2
  ring

#print axioms node59_num

theorem node59_den (v N Y Z : K) : (p123 v N Y Z)*(p94 v N Y Z) = (p94 v N Y Z)*(p123 v N Y Z) := by
  unfold p123 p94 p123part0 p123part1 p123part2 p94part0 p94part1 p94part2
  ring

#print axioms node59_den

theorem node60_num (v N Y Z : K) : (p1 v N Y Z)*(p119 v N Y Z) = (p119 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p119
  ring

#print axioms node60_num

theorem node60_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node60_den

theorem node61_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p119 v N Y Z)*(p1 v N Y Z) = (p119 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p119
  ring

#print axioms node61_num

theorem node61_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node61_den

theorem node62_num (v N Y Z : K) : (p130 v N Y Z)*(p1 v N Y Z) = (p130 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p130 p130part0 p130part1 p130part2 p130part3 p130part4 p130part5 p130part6 p130part7 p130part8 p130part9
  ring

#print axioms node62_num

theorem node62_den (v N Y Z : K) : (p94 v N Y Z)*(p119 v N Y Z) = (p134 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p119 p134 p94 p134part0 p134part1 p134part2 p94part0 p94part1 p94part2
  ring

#print axioms node62_den

theorem factor3 (v N Y Z : K) : p3 v N Y Z = ((((f1 v N Y Z)^1*(f0 v N Y Z)^2)*((f2 v N Y Z)^1*(f3 v N Y Z)^1))*(((f7 v N Y Z)^1*(f8 v N Y Z)^1)*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 f7 f8 p3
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

theorem factor16 (v N Y Z : K) : p16 v N Y Z = (((f0 v N Y Z)^4*(f1 v N Y Z)^9)*((f7 v N Y Z)^1*((f8 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f4 f7 f8 p16
  ring

#print axioms factor16

theorem factor19 (v N Y Z : K) : p19 v N Y Z = (f6 v N Y Z)^2 := by
  unfold f6 p19
  ring

#print axioms factor19

theorem factor26 (v N Y Z : K) : p26 v N Y Z = (((f0 v N Y Z)^6*((f1 v N Y Z)^8*(f2 v N Y Z)^1))*(((f3 v N Y Z)^1*(f7 v N Y Z)^1)*((f8 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f7 f8 p26
  ring

#print axioms factor26

theorem factor29 (v N Y Z : K) : p29 v N Y Z = (((f0 v N Y Z)^8*((f1 v N Y Z)^10*(f2 v N Y Z)^1))*(((f3 v N Y Z)^1*(f7 v N Y Z)^1)*((f8 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f7 f8 p29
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

theorem factor44 (v N Y Z : K) : p44 v N Y Z = ((((-1 : K)/(1 : K))*(f13 v N Y Z)^1)*((f6 v N Y Z)^2*((f7 v N Y Z)^1*(f8 v N Y Z)^1))) := by
  unfold f13 f6 f7 f8 p44
  ring

#print axioms factor44

theorem factor53 (v N Y Z : K) : p53 v N Y Z = ((((f9 v N Y Z)^1*(f1 v N Y Z)^1)*((f0 v N Y Z)^2*(f2 v N Y Z)^1))*(((f3 v N Y Z)^1*(f7 v N Y Z)^1)*((f8 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f7 f8 f9 p53
  ring

#print axioms factor53

theorem factor56 (v N Y Z : K) : p56 v N Y Z = ((((f9 v N Y Z)^1*(f1 v N Y Z)^3)*((f0 v N Y Z)^4*(f2 v N Y Z)^1))*(((f3 v N Y Z)^1*(f7 v N Y Z)^1)*((f8 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f7 f8 f9 p56
  ring

#print axioms factor56

theorem factor68 (v N Y Z : K) : p68 v N Y Z = (((((-1 : K)/(1 : K))*(f14 v N Y Z)^1)*((f0 v N Y Z)^2*(f1 v N Y Z)^2))*(((f13 v N Y Z)^1*(f6 v N Y Z)^2)*((f7 v N Y Z)^1*(f8 v N Y Z)^1))) := by
  unfold f0 f1 f13 f14 f6 f7 f8 p68
  ring

#print axioms factor68

theorem factor77 (v N Y Z : K) : p77 v N Y Z = (((((-1 : K)/(1 : K))*(f9 v N Y Z)^1)*((f11 v N Y Z)^1*(f12 v N Y Z)^1))*(((f2 v N Y Z)^2*(f3 v N Y Z)^2)*((f7 v N Y Z)^2*((f8 v N Y Z)^2*(f4 v N Y Z)^1)))) := by
  unfold f11 f12 f2 f3 f4 f7 f8 f9 p77 p77part0 p77part1 p77part2
  ring

#print axioms factor77

theorem factor80 (v N Y Z : K) : p80 v N Y Z = (((((-1 : K)/(1 : K))*(f9 v N Y Z)^1)*((f1 v N Y Z)^1*((f0 v N Y Z)^2*(f11 v N Y Z)^1)))*(((f12 v N Y Z)^1*((f2 v N Y Z)^2*(f3 v N Y Z)^2))*((f7 v N Y Z)^2*((f8 v N Y Z)^2*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f11 f12 f2 f3 f4 f7 f8 f9 p80 p80part0 p80part1 p80part2
  ring

#print axioms factor80

theorem factor94 (v N Y Z : K) : p94 v N Y Z = ((((f9 v N Y Z)^1*(f1 v N Y Z)^3)*((f0 v N Y Z)^4*((f11 v N Y Z)^1*(f12 v N Y Z)^1)))*(((f2 v N Y Z)^2*(f3 v N Y Z)^2)*((f7 v N Y Z)^2*((f8 v N Y Z)^2*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f11 f12 f2 f3 f4 f7 f8 f9 p94 p94part0 p94part1 p94part2
  ring

#print axioms factor94

theorem factor111 (v N Y Z : K) : p111 v N Y Z = (((f0 v N Y Z)^2*(f1 v N Y Z)^2)*((f13 v N Y Z)^1*(f6 v N Y Z)^2)) := by
  unfold f0 f1 f13 f6 p111
  ring

#print axioms factor111

theorem factor119 (v N Y Z : K) : p119 v N Y Z = (f10 v N Y Z)^1 := by
  unfold f10 p119
  ring

#print axioms factor119

theorem factorCommon (v N Y Z : K) : p137 v N Y Z = ((((f0 v N Y Z)^6*((f1 v N Y Z)^5*(f2 v N Y Z)^2))*((f3 v N Y Z)^2*((f4 v N Y Z)^1*(f5 v N Y Z)^1)))*(((f6 v N Y Z)^2*((f7 v N Y Z)^2*(f8 v N Y Z)^2))*(((f9 v N Y Z)^1*(f10 v N Y Z)^1)*((f11 v N Y Z)^1*(f12 v N Y Z)^1)))) := by
  unfold f0 f1 f10 f11 f12 f2 f3 f4 f5 f6 f7 f8 f9 p137 p137part0 p137part1 p137part2 p137part3 p137part4 p137part5 p137part6 p137part7 p137part8 p137part9 p137part10 p137part11 p137part12
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p11 v N Y Z)*(p136 v N Y Z) = p137 v N Y Z := by
  unfold p11 p136 p137 p136part0 p136part1 p136part2 p136part3 p137part0 p137part1 p137part2 p137part3 p137part4 p137part5 p137part6 p137part7 p137part8 p137part9 p137part10 p137part11 p137part12
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p21 v N Y Z)*(p139 v N Y Z) = p137 v N Y Z := by
  unfold p137 p139 p21 p137part0 p137part1 p137part2 p137part3 p137part4 p137part5 p137part6 p137part7 p137part8 p137part9 p137part10 p137part11 p137part12 p139part0 p139part1 p139part2
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : (p47 v N Y Z)*(p141 v N Y Z) = p137 v N Y Z := by
  unfold p137 p141 p47 p137part0 p137part1 p137part2 p137part3 p137part4 p137part5 p137part6 p137part7 p137part8 p137part9 p137part10 p137part11 p137part12 p47part0 p47part1 p47part2
  ring

#print axioms common2

theorem common3 (v N Y Z : K) : (p71 v N Y Z)*(p143 v N Y Z) = p137 v N Y Z := by
  unfold p137 p143 p71 p137part0 p137part1 p137part2 p137part3 p137part4 p137part5 p137part6 p137part7 p137part8 p137part9 p137part10 p137part11 p137part12 p71part0 p71part1 p71part2 p71part3
  ring

#print axioms common3

theorem common4 (v N Y Z : K) : (p114 v N Y Z)*(p145 v N Y Z) = p137 v N Y Z := by
  unfold p114 p137 p145 p114part0 p114part1 p114part2 p114part3 p114part4 p114part5 p114part6 p114part7 p137part0 p137part1 p137part2 p137part3 p137part4 p137part5 p137part6 p137part7 p137part8 p137part9 p137part10 p137part11 p137part12
  ring

#print axioms common4

theorem common5 (v N Y Z : K) : (p134 v N Y Z)*(p147 v N Y Z) = p137 v N Y Z := by
  unfold p134 p137 p147 p134part0 p134part1 p134part2 p137part0 p137part1 p137part2 p137part3 p137part4 p137part5 p137part6 p137part7 p137part8 p137part9 p137part10 p137part11 p137part12
  ring

#print axioms common5

theorem common6 (v N Y Z : K) : (p3 v N Y Z)*(p149 v N Y Z) = p137 v N Y Z := by
  unfold p137 p149 p3 p137part0 p137part1 p137part2 p137part3 p137part4 p137part5 p137part6 p137part7 p137part8 p137part9 p137part10 p137part11 p137part12 p149part0 p149part1 p149part2
  ring

#print axioms common6

theorem cleared_sum (v N Y Z : K) : ((((p5 v N Y Z)*(p136 v N Y Z))+(((p15 v N Y Z)*(p139 v N Y Z))+((p46 v N Y Z)*(p141 v N Y Z))))+((((p70 v N Y Z)*(p143 v N Y Z))+((p113 v N Y Z)*(p145 v N Y Z)))+(-((p130 v N Y Z)*(p147 v N Y Z))+-((p2 v N Y Z)*(p149 v N Y Z))))) = 0 := by
  unfold p113 p130 p136 p139 p141 p143 p145 p147 p149 p15 p2 p46 p5 p70 p113part0 p113part1 p113part2 p113part3 p113part4 p113part5 p113part6 p113part7 p113part8 p113part9 p113part10 p113part11 p113part12 p113part13 p113part14 p113part15 p113part16 p113part17 p113part18 p113part19 p113part20 p113part21 p113part22 p130part0 p130part1 p130part2 p130part3 p130part4 p130part5 p130part6 p130part7 p130part8 p130part9 p136part0 p136part1 p136part2 p136part3 p139part0 p139part1 p139part2 p149part0 p149part1 p149part2 p46part0 p46part1 p46part2 p46part3 p70part0 p70part1 p70part2
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal42Polynomial811
