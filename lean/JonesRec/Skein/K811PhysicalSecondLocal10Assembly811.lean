import JonesRec.Skein.K811PhysicalSecondLocal10Guards811
import JonesRec.Holonomic.PhysicalSecondLocalRational
import Mathlib.Tactic.FinCases

namespace JonesRec.Skein.K811PhysicalSecondLocal10Assembly811
open JonesRec.Holonomic
open K811PhysicalSecondLocal10Data811 K811PhysicalSecondLocal10Polynomial811
open scoped BigOperators
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node0_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode0 v N Y Z = (p0 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode0,p0,p1]

theorem node1_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode1 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode1,p1,p1]

theorem node2_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode2 v N Y Z = (p2 v N Y Z)/(p3 v N Y Z) ∧ p3 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard3
    (node2_num v N Y Z) (node2_den v N Y Z)

theorem node3_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode3 v N Y Z = (p5 v N Y Z)/(p6 v N Y Z) ∧ p6 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard6
    (node3_num v N Y Z) (node3_den v N Y Z)

theorem node4_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode4 v N Y Z = (p8 v N Y Z)/(p9 v N Y Z) ∧ p9 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard9
    (node4_num v N Y Z) (node4_den v N Y Z)

theorem node5_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode5 v N Y Z = (p5 v N Y Z)/(p11 v N Y Z) ∧ p11 v N Y Z ≠ 0 := by
  have ha := node3_reduced v N Y Z h
  have hb := node4_reduced v N Y Z h
  rw [originalNode5,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node5_num v N Y Z) (node5_den v N Y Z)

theorem node6_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode6 v N Y Z = (p15 v N Y Z)/(p16 v N Y Z) ∧ p16 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard16
    (node6_num v N Y Z) (node6_den v N Y Z)

theorem node7_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode7 v N Y Z = (p18 v N Y Z)/(p19 v N Y Z) ∧ p19 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard19
    (node7_num v N Y Z) (node7_den v N Y Z)

theorem node8_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode8 v N Y Z = (p15 v N Y Z)/(p21 v N Y Z) ∧ p21 v N Y Z ≠ 0 := by
  have ha := node6_reduced v N Y Z h
  have hb := node7_reduced v N Y Z h
  rw [originalNode8,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node8_num v N Y Z) (node8_den v N Y Z)

theorem node9_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode9 v N Y Z = (p25 v N Y Z)/(p26 v N Y Z) ∧ p26 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard26
    (node9_num v N Y Z) (node9_den v N Y Z)

theorem node10_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode10 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode10,p1,p1]

theorem node11_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode11 v N Y Z = (p25 v N Y Z)/(p26 v N Y Z) ∧ p26 v N Y Z ≠ 0 := by
  have ha := node9_reduced v N Y Z h
  have hb := node10_reduced v N Y Z h
  rw [originalNode11,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node11_num v N Y Z) (node11_den v N Y Z)

theorem node12_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode12 v N Y Z = (p25 v N Y Z)/(p26 v N Y Z) ∧ p26 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node11_reduced v N Y Z h
  rw [originalNode12,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node12_num v N Y Z) (node12_den v N Y Z)

theorem node13_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode13 v N Y Z = (p28 v N Y Z)/(p29 v N Y Z) ∧ p29 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard29
    (node13_num v N Y Z) (node13_den v N Y Z)

theorem node14_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode14 v N Y Z = (p31 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode14,p31,p1]

theorem node15_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode15 v N Y Z = (p32 v N Y Z)/(p33 v N Y Z) ∧ p33 v N Y Z ≠ 0 := by
  have ha := node13_reduced v N Y Z h
  have hb := node14_reduced v N Y Z h
  rw [originalNode15,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node15_num v N Y Z) (node15_den v N Y Z)

theorem node16_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode16 v N Y Z = (p37 v N Y Z)/(p33 v N Y Z) ∧ p33 v N Y Z ≠ 0 := by
  have ha := node12_reduced v N Y Z h
  have hb := node15_reduced v N Y Z h
  rw [originalNode16,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node16_num v N Y Z) (node16_den v N Y Z)

theorem node17_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode17 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard1
    (node17_num v N Y Z) (node17_den v N Y Z)

theorem node18_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode18 v N Y Z = (p31 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node17_reduced v N Y Z h
  have hb := node14_reduced v N Y Z h
  rw [originalNode18,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node18_num v N Y Z) (node18_den v N Y Z)

theorem node19_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode19 v N Y Z = (p31 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node18_reduced v N Y Z h
  rw [originalNode19,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node19_num v N Y Z) (node19_den v N Y Z)

theorem node20_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode20 v N Y Z = (p37 v N Y Z)/(p41 v N Y Z) ∧ p41 v N Y Z ≠ 0 := by
  have ha := node16_reduced v N Y Z h
  have hb := node19_reduced v N Y Z h
  rw [originalNode20,ha.1,hb.1]
  exact PhysicalSecondLocalRational.divide_reduced _ _ _ _ _ _ _ ha.2 h.originalGuard31 hb.2
    (node20_num v N Y Z) (node20_den v N Y Z)

theorem node21_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode21 v N Y Z = (p43 v N Y Z)/(p44 v N Y Z) ∧ p44 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard44
    (node21_num v N Y Z) (node21_den v N Y Z)

theorem node22_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode22 v N Y Z = (p46 v N Y Z)/(p47 v N Y Z) ∧ p47 v N Y Z ≠ 0 := by
  have ha := node20_reduced v N Y Z h
  have hb := node21_reduced v N Y Z h
  rw [originalNode22,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node22_num v N Y Z) (node22_den v N Y Z)

theorem node23_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode23 v N Y Z = (p52 v N Y Z)/(p53 v N Y Z) ∧ p53 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard53
    (node23_num v N Y Z) (node23_den v N Y Z)

theorem node24_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode24 v N Y Z = (p52 v N Y Z)/(p53 v N Y Z) ∧ p53 v N Y Z ≠ 0 := by
  have ha := node23_reduced v N Y Z h
  have hb := node10_reduced v N Y Z h
  rw [originalNode24,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node24_num v N Y Z) (node24_den v N Y Z)

theorem node25_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode25 v N Y Z = (p52 v N Y Z)/(p53 v N Y Z) ∧ p53 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node24_reduced v N Y Z h
  rw [originalNode25,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node25_num v N Y Z) (node25_den v N Y Z)

theorem node26_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode26 v N Y Z = (p55 v N Y Z)/(p6 v N Y Z) ∧ p6 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard6
    (node26_num v N Y Z) (node26_den v N Y Z)

theorem node27_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode27 v N Y Z = (p57 v N Y Z)/(p58 v N Y Z) ∧ p58 v N Y Z ≠ 0 := by
  have ha := node26_reduced v N Y Z h
  have hb := node14_reduced v N Y Z h
  rw [originalNode27,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node27_num v N Y Z) (node27_den v N Y Z)

theorem node28_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode28 v N Y Z = (p61 v N Y Z)/(p58 v N Y Z) ∧ p58 v N Y Z ≠ 0 := by
  have ha := node25_reduced v N Y Z h
  have hb := node27_reduced v N Y Z h
  rw [originalNode28,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node28_num v N Y Z) (node28_den v N Y Z)

theorem node29_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode29 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard1
    (node29_num v N Y Z) (node29_den v N Y Z)

theorem node30_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode30 v N Y Z = (p31 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node29_reduced v N Y Z h
  have hb := node14_reduced v N Y Z h
  rw [originalNode30,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node30_num v N Y Z) (node30_den v N Y Z)

theorem node31_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode31 v N Y Z = (p31 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node30_reduced v N Y Z h
  rw [originalNode31,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node31_num v N Y Z) (node31_den v N Y Z)

theorem node32_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode32 v N Y Z = (p61 v N Y Z)/(p65 v N Y Z) ∧ p65 v N Y Z ≠ 0 := by
  have ha := node28_reduced v N Y Z h
  have hb := node31_reduced v N Y Z h
  rw [originalNode32,ha.1,hb.1]
  exact PhysicalSecondLocalRational.divide_reduced _ _ _ _ _ _ _ ha.2 h.originalGuard31 hb.2
    (node32_num v N Y Z) (node32_den v N Y Z)

theorem node33_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode33 v N Y Z = (p67 v N Y Z)/(p68 v N Y Z) ∧ p68 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard68
    (node33_num v N Y Z) (node33_den v N Y Z)

theorem node34_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode34 v N Y Z = (p70 v N Y Z)/(p47 v N Y Z) ∧ p47 v N Y Z ≠ 0 := by
  have ha := node32_reduced v N Y Z h
  have hb := node33_reduced v N Y Z h
  rw [originalNode34,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node34_num v N Y Z) (node34_den v N Y Z)

theorem node35_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode35 v N Y Z = (p75 v N Y Z)/(p76 v N Y Z) ∧ p76 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard76
    (node35_num v N Y Z) (node35_den v N Y Z)

theorem node36_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode36 v N Y Z = (p75 v N Y Z)/(p76 v N Y Z) ∧ p76 v N Y Z ≠ 0 := by
  have ha := node35_reduced v N Y Z h
  have hb := node10_reduced v N Y Z h
  rw [originalNode36,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node36_num v N Y Z) (node36_den v N Y Z)

theorem node37_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode37 v N Y Z = (p75 v N Y Z)/(p76 v N Y Z) ∧ p76 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node36_reduced v N Y Z h
  rw [originalNode37,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node37_num v N Y Z) (node37_den v N Y Z)

theorem node38_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode38 v N Y Z = (p78 v N Y Z)/(p79 v N Y Z) ∧ p79 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard79
    (node38_num v N Y Z) (node38_den v N Y Z)

theorem node39_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode39 v N Y Z = (p81 v N Y Z)/(p82 v N Y Z) ∧ p82 v N Y Z ≠ 0 := by
  have ha := node38_reduced v N Y Z h
  have hb := node14_reduced v N Y Z h
  rw [originalNode39,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node39_num v N Y Z) (node39_den v N Y Z)

theorem node40_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode40 v N Y Z = (p85 v N Y Z)/(p82 v N Y Z) ∧ p82 v N Y Z ≠ 0 := by
  have ha := node37_reduced v N Y Z h
  have hb := node39_reduced v N Y Z h
  rw [originalNode40,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node40_num v N Y Z) (node40_den v N Y Z)

theorem node41_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode41 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard1
    (node41_num v N Y Z) (node41_den v N Y Z)

theorem node42_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode42 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node41_reduced v N Y Z h
  have hb := node10_reduced v N Y Z h
  rw [originalNode42,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node42_num v N Y Z) (node42_den v N Y Z)

theorem node43_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode43 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node42_reduced v N Y Z h
  rw [originalNode43,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node43_num v N Y Z) (node43_den v N Y Z)

theorem node44_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode44 v N Y Z = (p85 v N Y Z)/(p82 v N Y Z) ∧ p82 v N Y Z ≠ 0 := by
  have ha := node40_reduced v N Y Z h
  have hb := node43_reduced v N Y Z h
  rw [originalNode44,ha.1,hb.1]
  exact PhysicalSecondLocalRational.divide_reduced _ _ _ _ _ _ _ ha.2 h.originalGuard1 hb.2
    (node44_num v N Y Z) (node44_den v N Y Z)

theorem node45_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode45 v N Y Z = (p90 v N Y Z)/(p91 v N Y Z) ∧ p91 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard91
    (node45_num v N Y Z) (node45_den v N Y Z)

theorem node46_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode46 v N Y Z = (p93 v N Y Z)/(p94 v N Y Z) ∧ p94 v N Y Z ≠ 0 := by
  have ha := node44_reduced v N Y Z h
  have hb := node45_reduced v N Y Z h
  rw [originalNode46,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node46_num v N Y Z) (node46_den v N Y Z)

theorem node47_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode47 v N Y Z = (p99 v N Y Z)/(p100 v N Y Z) ∧ p100 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard100
    (node47_num v N Y Z) (node47_den v N Y Z)

theorem node48_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode48 v N Y Z = (p99 v N Y Z)/(p100 v N Y Z) ∧ p100 v N Y Z ≠ 0 := by
  have ha := node47_reduced v N Y Z h
  have hb := node10_reduced v N Y Z h
  rw [originalNode48,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node48_num v N Y Z) (node48_den v N Y Z)

theorem node49_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode49 v N Y Z = (p99 v N Y Z)/(p100 v N Y Z) ∧ p100 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node48_reduced v N Y Z h
  rw [originalNode49,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node49_num v N Y Z) (node49_den v N Y Z)

theorem node50_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode50 v N Y Z = (p102 v N Y Z)/(p103 v N Y Z) ∧ p103 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard103
    (node50_num v N Y Z) (node50_den v N Y Z)

theorem node51_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode51 v N Y Z = (p105 v N Y Z)/(p106 v N Y Z) ∧ p106 v N Y Z ≠ 0 := by
  have ha := node50_reduced v N Y Z h
  have hb := node14_reduced v N Y Z h
  rw [originalNode51,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node51_num v N Y Z) (node51_den v N Y Z)

theorem node52_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode52 v N Y Z = (p109 v N Y Z)/(p106 v N Y Z) ∧ p106 v N Y Z ≠ 0 := by
  have ha := node49_reduced v N Y Z h
  have hb := node51_reduced v N Y Z h
  rw [originalNode52,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node52_num v N Y Z) (node52_den v N Y Z)

theorem node53_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode53 v N Y Z = (p113 v N Y Z)/(p114 v N Y Z) ∧ p114 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard114
    (node53_num v N Y Z) (node53_den v N Y Z)

theorem node54_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode54 v N Y Z = (p116 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode54,p116,p1]

theorem node55_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode55 v N Y Z = (p117 v N Y Z)/(p118 v N Y Z) ∧ p118 v N Y Z ≠ 0 := by
  have ha := node53_reduced v N Y Z h
  have hb := node54_reduced v N Y Z h
  rw [originalNode55,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node55_num v N Y Z) (node55_den v N Y Z)

theorem node56_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode56 v N Y Z = (p121 v N Y Z)/(p118 v N Y Z) ∧ p118 v N Y Z ≠ 0 := by
  have ha := node52_reduced v N Y Z h
  have hb := node55_reduced v N Y Z h
  rw [originalNode56,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node56_num v N Y Z) (node56_den v N Y Z)

theorem node57_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode57 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard1
    (node57_num v N Y Z) (node57_den v N Y Z)

theorem node58_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode58 v N Y Z = (p31 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node57_reduced v N Y Z h
  have hb := node14_reduced v N Y Z h
  rw [originalNode58,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node58_num v N Y Z) (node58_den v N Y Z)

theorem node59_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode59 v N Y Z = (p31 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node58_reduced v N Y Z h
  rw [originalNode59,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node59_num v N Y Z) (node59_den v N Y Z)

theorem node60_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode60 v N Y Z = (p121 v N Y Z)/(p125 v N Y Z) ∧ p125 v N Y Z ≠ 0 := by
  have ha := node56_reduced v N Y Z h
  have hb := node59_reduced v N Y Z h
  rw [originalNode60,ha.1,hb.1]
  exact PhysicalSecondLocalRational.divide_reduced _ _ _ _ _ _ _ ha.2 h.originalGuard31 hb.2
    (node60_num v N Y Z) (node60_den v N Y Z)

theorem node61_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode61 v N Y Z = (p127 v N Y Z)/(p128 v N Y Z) ∧ p128 v N Y Z ≠ 0 := by
  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard128
    (node61_num v N Y Z) (node61_den v N Y Z)

theorem node62_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode62 v N Y Z = (p130 v N Y Z)/(p131 v N Y Z) ∧ p131 v N Y Z ≠ 0 := by
  have ha := node60_reduced v N Y Z h
  have hb := node61_reduced v N Y Z h
  rw [originalNode62,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node62_num v N Y Z) (node62_den v N Y Z)

theorem node63_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode63 v N Y Z = (p1 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode63,p1,p1]

theorem node64_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode64 v N Y Z = (p99 v N Y Z)/(p100 v N Y Z) ∧ p100 v N Y Z ≠ 0 := by
  have ha := node47_reduced v N Y Z h
  have hb := node63_reduced v N Y Z h
  rw [originalNode64,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node64_num v N Y Z) (node64_den v N Y Z)

theorem node65_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode65 v N Y Z = (p99 v N Y Z)/(p100 v N Y Z) ∧ p100 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node64_reduced v N Y Z h
  rw [originalNode65,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node65_num v N Y Z) (node65_den v N Y Z)

theorem node66_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode66 v N Y Z = (p136 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode66,p136,p1]

theorem node67_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode67 v N Y Z = (p105 v N Y Z)/(p103 v N Y Z) ∧ p103 v N Y Z ≠ 0 := by
  have ha := node50_reduced v N Y Z h
  have hb := node66_reduced v N Y Z h
  rw [originalNode67,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node67_num v N Y Z) (node67_den v N Y Z)

theorem node68_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode68 v N Y Z = (p137 v N Y Z)/(p103 v N Y Z) ∧ p103 v N Y Z ≠ 0 := by
  have ha := node65_reduced v N Y Z h
  have hb := node67_reduced v N Y Z h
  rw [originalNode68,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node68_num v N Y Z) (node68_den v N Y Z)

theorem node69_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode69 v N Y Z = (p141 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  constructor <;> simp [originalNode69,p141,p1]

theorem node70_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode70 v N Y Z = (p117 v N Y Z)/(p114 v N Y Z) ∧ p114 v N Y Z ≠ 0 := by
  have ha := node53_reduced v N Y Z h
  have hb := node69_reduced v N Y Z h
  rw [originalNode70,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node70_num v N Y Z) (node70_den v N Y Z)

theorem node71_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode71 v N Y Z = (p142 v N Y Z)/(p114 v N Y Z) ∧ p114 v N Y Z ≠ 0 := by
  have ha := node68_reduced v N Y Z h
  have hb := node70_reduced v N Y Z h
  rw [originalNode71,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node71_num v N Y Z) (node71_den v N Y Z)

theorem node72_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode72 v N Y Z = (p136 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node57_reduced v N Y Z h
  have hb := node66_reduced v N Y Z h
  rw [originalNode72,ha.1,hb.1]
  exact PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node72_num v N Y Z) (node72_den v N Y Z)

theorem node73_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode73 v N Y Z = (p136 v N Y Z)/(p1 v N Y Z) ∧ p1 v N Y Z ≠ 0 := by
  have ha := node0_reduced v N Y Z h
  have hb := node72_reduced v N Y Z h
  rw [originalNode73,ha.1,hb.1]
  exact PhysicalSecondLocalRational.add_reduced _ _ _ _ _ _ _ ha.2 hb.2
    (node73_num v N Y Z) (node73_den v N Y Z)

theorem node74_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    originalNode74 v N Y Z = (p142 v N Y Z)/(p146 v N Y Z) ∧ p146 v N Y Z ≠ 0 := by
  have ha := node71_reduced v N Y Z h
  have hb := node73_reduced v N Y Z h
  rw [originalNode74,ha.1,hb.1]
  exact PhysicalSecondLocalRational.divide_reduced _ _ _ _ _ _ _ ha.2 h.originalGuard136 hb.2
    (node74_num v N Y Z) (node74_den v N Y Z)

theorem common_nonzero (v N Y Z : K) (h : OriginalRegular v N Y Z) : p149 v N Y Z ≠ 0 := by
  rw [factorCommon]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 h.atom0) (mul_ne_zero (pow_ne_zero 10 h.atom1) (pow_ne_zero 2 h.atom2))) (mul_ne_zero (pow_ne_zero 2 h.atom3) (mul_ne_zero (pow_ne_zero 1 h.atom4) (pow_ne_zero 1 h.atom5)))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h.atom6) (mul_ne_zero (pow_ne_zero 1 h.atom7) (pow_ne_zero 1 h.atom8))) (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 h.atom9) (pow_ne_zero 1 h.atom10)) (mul_ne_zero (pow_ne_zero 1 h.atom11) (pow_ne_zero 1 h.atom12)))))

theorem original_signed_identity (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    (∑ i : Fin 8, originalSignedTerms v N Y Z i)=0 := by
  have hr5 := node5_reduced v N Y Z h
  have hr8 := node8_reduced v N Y Z h
  have hr22 := node22_reduced v N Y Z h
  have hr34 := node34_reduced v N Y Z h
  have hr46 := node46_reduced v N Y Z h
  have hr62 := node62_reduced v N Y Z h
  have hr74 := node74_reduced v N Y Z h
  have hr2 := node2_reduced v N Y Z h
  have hb (i : Fin 8) : finalDenominators v N Y Z i ≠ 0 := by
    fin_cases i
    · exact hr5.2
    · exact hr8.2
    · exact hr22.2
    · exact hr34.2
    · exact hr46.2
    · exact hr62.2
    · exact hr74.2
    · exact hr2.2
  have hc (i : Fin 8) : finalDenominators v N Y Z i*finalQuotients v N Y Z i = p149 v N Y Z := by
    fin_cases i
    · exact common0 v N Y Z
    · exact common1 v N Y Z
    · exact common2 v N Y Z
    · exact common3 v N Y Z
    · exact common4 v N Y Z
    · exact common5 v N Y Z
    · exact common6 v N Y Z
    · exact common7 v N Y Z
  have hz : (∑ i : Fin 8, finalNumerators v N Y Z i*finalQuotients v N Y Z i)=0 := by
    simpa [finalNumerators,finalQuotients,Fin.sum_univ_succ,add_assoc] using cleared_sum v N Y Z
  have hs := FirstFluxCommonDenominator.finite_sum
    (finalNumerators v N Y Z) (finalDenominators v N Y Z) (finalQuotients v N Y Z)
    (p149 v N Y Z) hb (common_nonzero v N Y Z h) hc
  rw [hz,zero_div] at hs
  simpa [originalSignedTerms,finalNumerators,finalDenominators,Fin.sum_univ_succ,
    hr5.1,hr8.1,hr22.1,hr34.1,hr46.1,hr62.1,hr74.1,hr2.1,neg_div] using hs

theorem literal_coefficient_at [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2 < n) :
    (∑ i : Fin 8, originalSignedTerms v (v^n) ((v^k2)^2) ((v^k3)^2) i)=0 :=
  original_signed_identity _ _ _ _ (K811PhysicalSecondLocal10Guards811.original_regular_at v hv n k2 k3 hk)

#print axioms common_nonzero
#print axioms original_signed_identity
#print axioms literal_coefficient_at
#print axioms node0_reduced
#print axioms node1_reduced
#print axioms node2_reduced
#print axioms node3_reduced
#print axioms node4_reduced
#print axioms node5_reduced
#print axioms node6_reduced
#print axioms node7_reduced
#print axioms node8_reduced
#print axioms node9_reduced
#print axioms node10_reduced
#print axioms node11_reduced
#print axioms node12_reduced
#print axioms node13_reduced
#print axioms node14_reduced
#print axioms node15_reduced
#print axioms node16_reduced
#print axioms node17_reduced
#print axioms node18_reduced
#print axioms node19_reduced
#print axioms node20_reduced
#print axioms node21_reduced
#print axioms node22_reduced
#print axioms node23_reduced
#print axioms node24_reduced
#print axioms node25_reduced
#print axioms node26_reduced
#print axioms node27_reduced
#print axioms node28_reduced
#print axioms node29_reduced
#print axioms node30_reduced
#print axioms node31_reduced
#print axioms node32_reduced
#print axioms node33_reduced
#print axioms node34_reduced
#print axioms node35_reduced
#print axioms node36_reduced
#print axioms node37_reduced
#print axioms node38_reduced
#print axioms node39_reduced
#print axioms node40_reduced
#print axioms node41_reduced
#print axioms node42_reduced
#print axioms node43_reduced
#print axioms node44_reduced
#print axioms node45_reduced
#print axioms node46_reduced
#print axioms node47_reduced
#print axioms node48_reduced
#print axioms node49_reduced
#print axioms node50_reduced
#print axioms node51_reduced
#print axioms node52_reduced
#print axioms node53_reduced
#print axioms node54_reduced
#print axioms node55_reduced
#print axioms node56_reduced
#print axioms node57_reduced
#print axioms node58_reduced
#print axioms node59_reduced
#print axioms node60_reduced
#print axioms node61_reduced
#print axioms node62_reduced
#print axioms node63_reduced
#print axioms node64_reduced
#print axioms node65_reduced
#print axioms node66_reduced
#print axioms node67_reduced
#print axioms node68_reduced
#print axioms node69_reduced
#print axioms node70_reduced
#print axioms node71_reduced
#print axioms node72_reduced
#print axioms node73_reduced
#print axioms node74_reduced
end JonesRec.Skein.K811PhysicalSecondLocal10Assembly811
