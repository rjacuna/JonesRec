import JonesRec.Skein.K811PhysicalSecondLocal22Data811

/-! Generated from original selected local class exact DAG SHA256 677d45f53e155f4bcae68ff8685e43ee56e5751d116508843365d2ed5a828762. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal22Polynomial811
open K811PhysicalSecondLocal22Data811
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

theorem node21_num (v N Y Z : K) : (p1 v N Y Z)*(p41 v N Y Z) = (p41 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p41
  ring

#print axioms node21_num

theorem node21_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node21_den

theorem node22_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p41 v N Y Z)*(p1 v N Y Z) = (p41 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p41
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

theorem node23_den (v N Y Z : K) : (p43 v N Y Z)*(p41 v N Y Z) = (p50 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p41 p43 p50
  ring

#print axioms node23_den

theorem node24_num (v N Y Z : K) : p52 v N Y Z = (p52 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p52
  ring

#print axioms node24_num

theorem node24_den (v N Y Z : K) : p53 v N Y Z = (p53 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p53
  ring

#print axioms node24_den

theorem node25_num (v N Y Z : K) : (p46 v N Y Z)*(p52 v N Y Z) = (p55 v N Y Z)*(p57 v N Y Z) := by
  unfold p46 p52 p55 p57
  ring

#print axioms node25_num

theorem node25_den (v N Y Z : K) : (p50 v N Y Z)*(p53 v N Y Z) = (p56 v N Y Z)*(p57 v N Y Z) := by
  unfold p50 p53 p56 p57
  ring

#print axioms node25_den

theorem node26_num (v N Y Z : K) : p61 v N Y Z = (p61 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p61
  ring

#print axioms node26_num

theorem node26_den (v N Y Z : K) : p62 v N Y Z = (p62 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p62
  ring

#print axioms node26_den

theorem node27_num (v N Y Z : K) : (p61 v N Y Z)*(p1 v N Y Z) = (p61 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p61
  ring

#print axioms node27_num

theorem node27_den (v N Y Z : K) : (p62 v N Y Z)*(p1 v N Y Z) = (p62 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p62
  ring

#print axioms node27_den

theorem node28_num (v N Y Z : K) : (p0 v N Y Z)*(p62 v N Y Z)+(p61 v N Y Z)*(p1 v N Y Z) = (p61 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p61 p62
  ring

#print axioms node28_num

theorem node28_den (v N Y Z : K) : (p1 v N Y Z)*(p62 v N Y Z) = (p62 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p62
  ring

#print axioms node28_den

theorem node29_num (v N Y Z : K) : p64 v N Y Z = (p64 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p64
  ring

#print axioms node29_num

theorem node29_den (v N Y Z : K) : p65 v N Y Z = (p65 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p65
  ring

#print axioms node29_den

theorem node30_num (v N Y Z : K) : (p64 v N Y Z)*(p41 v N Y Z) = (p67 v N Y Z)*(p18 v N Y Z) := by
  unfold p18 p41 p64 p67
  ring

#print axioms node30_num

theorem node30_den (v N Y Z : K) : (p65 v N Y Z)*(p1 v N Y Z) = (p68 v N Y Z)*(p18 v N Y Z) := by
  unfold p1 p18 p65 p68
  ring

#print axioms node30_den

theorem node31_num (v N Y Z : K) : (p61 v N Y Z)*(p68 v N Y Z)+(p67 v N Y Z)*(p62 v N Y Z) = (p71 v N Y Z)*(p73 v N Y Z) := by
  unfold p61 p62 p67 p68 p71 p73
  ring

#print axioms node31_num

theorem node31_den (v N Y Z : K) : (p62 v N Y Z)*(p68 v N Y Z) = (p72 v N Y Z)*(p73 v N Y Z) := by
  unfold p62 p68 p72 p73
  ring

#print axioms node31_den

theorem node32_num (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node32_num

theorem node32_den (v N Y Z : K) : p1 v N Y Z = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node32_den

theorem node33_num (v N Y Z : K) : (p1 v N Y Z)*(p41 v N Y Z) = (p41 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p41
  ring

#print axioms node33_num

theorem node33_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node33_den

theorem node34_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p41 v N Y Z)*(p1 v N Y Z) = (p41 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p41
  ring

#print axioms node34_num

theorem node34_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node34_den

theorem node35_num (v N Y Z : K) : (p71 v N Y Z)*(p1 v N Y Z) = (p71 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p71
  ring

#print axioms node35_num

theorem node35_den (v N Y Z : K) : (p72 v N Y Z)*(p41 v N Y Z) = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p41 p72 p77
  ring

#print axioms node35_den

theorem node36_num (v N Y Z : K) : p79 v N Y Z = (p79 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p79
  ring

#print axioms node36_num

theorem node36_den (v N Y Z : K) : p80 v N Y Z = (p80 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p80
  ring

#print axioms node36_den

theorem node37_num (v N Y Z : K) : (p71 v N Y Z)*(p79 v N Y Z) = (p82 v N Y Z)*(p84 v N Y Z) := by
  unfold p71 p79 p82 p84
  ring

#print axioms node37_num

theorem node37_den (v N Y Z : K) : (p77 v N Y Z)*(p80 v N Y Z) = (p83 v N Y Z)*(p84 v N Y Z) := by
  unfold p77 p80 p83 p84
  ring

#print axioms node37_den

theorem node39_num (v N Y Z : K) : (p61 v N Y Z)*(p1 v N Y Z) = (p61 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p61
  ring

#print axioms node39_num

theorem node39_den (v N Y Z : K) : (p62 v N Y Z)*(p1 v N Y Z) = (p62 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p62
  ring

#print axioms node39_den

theorem node40_num (v N Y Z : K) : (p0 v N Y Z)*(p62 v N Y Z)+(p61 v N Y Z)*(p1 v N Y Z) = (p61 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p61 p62
  ring

#print axioms node40_num

theorem node40_den (v N Y Z : K) : (p1 v N Y Z)*(p62 v N Y Z) = (p62 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p62
  ring

#print axioms node40_den

theorem node42_num (v N Y Z : K) : (p64 v N Y Z)*(p88 v N Y Z) = (p67 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p64 p67 p88
  ring

#print axioms node42_num

theorem node42_den (v N Y Z : K) : (p65 v N Y Z)*(p1 v N Y Z) = (p65 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p65
  ring

#print axioms node42_den

theorem node43_num (v N Y Z : K) : (p61 v N Y Z)*(p65 v N Y Z)+(p67 v N Y Z)*(p62 v N Y Z) = (p89 v N Y Z)*(p73 v N Y Z) := by
  unfold p61 p62 p65 p67 p73 p89
  ring

#print axioms node43_num

theorem node43_den (v N Y Z : K) : (p62 v N Y Z)*(p65 v N Y Z) = (p90 v N Y Z)*(p73 v N Y Z) := by
  unfold p62 p65 p73 p90
  ring

#print axioms node43_den

theorem node44_num (v N Y Z : K) : (p1 v N Y Z)*(p88 v N Y Z) = (p88 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p88
  ring

#print axioms node44_num

theorem node44_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node44_den

theorem node45_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p88 v N Y Z)*(p1 v N Y Z) = (p88 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p88
  ring

#print axioms node45_num

theorem node45_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node45_den

theorem node46_num (v N Y Z : K) : (p89 v N Y Z)*(p1 v N Y Z) = (p89 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p89
  ring

#print axioms node46_num

theorem node46_den (v N Y Z : K) : (p90 v N Y Z)*(p88 v N Y Z) = (p77 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p77 p88 p90
  ring

#print axioms node46_den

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

theorem factor16 (v N Y Z : K) : p16 v N Y Z = ((f0 v N Y Z)^12*((f1 v N Y Z)^20*(f4 v N Y Z)^1)) := by
  unfold f0 f1 f4 p16
  ring

#print axioms factor16

theorem factor19 (v N Y Z : K) : p19 v N Y Z = (f6 v N Y Z)^1 := by
  unfold f6 p19
  ring

#print axioms factor19

theorem factor26 (v N Y Z : K) : p26 v N Y Z = ((f0 v N Y Z)^12*((f1 v N Y Z)^22*(f4 v N Y Z)^1)) := by
  unfold f0 f1 f4 p26
  ring

#print axioms factor26

theorem factor29 (v N Y Z : K) : p29 v N Y Z = (f6 v N Y Z)^2 := by
  unfold f6 p29
  ring

#print axioms factor29

theorem factor36 (v N Y Z : K) : p36 v N Y Z = (((f0 v N Y Z)^6*(f1 v N Y Z)^8)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p36
  ring

#print axioms factor36

theorem factor39 (v N Y Z : K) : p39 v N Y Z = (((f0 v N Y Z)^8*(f1 v N Y Z)^10)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p39
  ring

#print axioms factor39

theorem factor1 (v N Y Z : K) : p1 v N Y Z = 1 := by
  unfold p1
  ring

#print axioms factor1

theorem factor41 (v N Y Z : K) : p41 v N Y Z = ((f7 v N Y Z)^1*(f1 v N Y Z)^2) := by
  unfold f1 f7 p41
  ring

#print axioms factor41

theorem factor53 (v N Y Z : K) : p53 v N Y Z = ((((-1 : K)/(1 : K))*(f0 v N Y Z)^4)*((f1 v N Y Z)^4*((f8 v N Y Z)^1*(f6 v N Y Z)^2))) := by
  unfold f0 f1 f6 f8 p53
  ring

#print axioms factor53

theorem factor62 (v N Y Z : K) : p62 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^8*(f1 v N Y Z)^12))*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p62
  ring

#print axioms factor62

theorem factor65 (v N Y Z : K) : p65 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^10*(f1 v N Y Z)^14))*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p65
  ring

#print axioms factor65

theorem factor80 (v N Y Z : K) : p80 v N Y Z = ((((-1 : K)/(1 : K))*(f0 v N Y Z)^2)*((f1 v N Y Z)^2*((f8 v N Y Z)^1*(f6 v N Y Z)^1))) := by
  unfold f0 f1 f6 f8 p80
  ring

#print axioms factor80

theorem factor88 (v N Y Z : K) : p88 v N Y Z = (f7 v N Y Z)^1 := by
  unfold f7 p88
  ring

#print axioms factor88

theorem factorCommon (v N Y Z : K) : p96 v N Y Z = ((((f0 v N Y Z)^12*(f1 v N Y Z)^18)*((f2 v N Y Z)^1*(f3 v N Y Z)^1))*(((f4 v N Y Z)^1*(f5 v N Y Z)^1)*((f6 v N Y Z)^2*(f7 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 f6 f7 p96
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p11 v N Y Z)*(p95 v N Y Z) = p96 v N Y Z := by
  unfold p11 p95 p96
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p21 v N Y Z)*(p98 v N Y Z) = p96 v N Y Z := by
  unfold p21 p96 p98
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : (p31 v N Y Z)*(p100 v N Y Z) = p96 v N Y Z := by
  unfold p100 p31 p96
  ring

#print axioms common2

theorem common3 (v N Y Z : K) : (p56 v N Y Z)*(p102 v N Y Z) = p96 v N Y Z := by
  unfold p102 p56 p96
  ring

#print axioms common3

theorem common4 (v N Y Z : K) : (p83 v N Y Z)*(p104 v N Y Z) = p96 v N Y Z := by
  unfold p104 p83 p96
  ring

#print axioms common4

theorem common5 (v N Y Z : K) : (p77 v N Y Z)*(p106 v N Y Z) = p96 v N Y Z := by
  unfold p106 p77 p96
  ring

#print axioms common5

theorem common6 (v N Y Z : K) : (p3 v N Y Z)*(p108 v N Y Z) = p96 v N Y Z := by
  unfold p108 p3 p96
  ring

#print axioms common6

theorem cleared_sum (v N Y Z : K) : ((((p5 v N Y Z)*(p95 v N Y Z))+(((p15 v N Y Z)*(p98 v N Y Z))+((p25 v N Y Z)*(p100 v N Y Z))))+((((p55 v N Y Z)*(p102 v N Y Z))+((p82 v N Y Z)*(p104 v N Y Z)))+(-((p89 v N Y Z)*(p106 v N Y Z))+-((p2 v N Y Z)*(p108 v N Y Z))))) = 0 := by
  unfold p100 p102 p104 p106 p108 p15 p2 p25 p5 p55 p82 p89 p95 p98
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal22Polynomial811
