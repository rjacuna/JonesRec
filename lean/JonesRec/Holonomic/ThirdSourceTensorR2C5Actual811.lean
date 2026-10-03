import JonesRec.Holonomic.ThirdSourceTensorR2C5Arithmetic811
import JonesRec.Holonomic.ThirdSourceTensorTopDiagonalReuse811
import JonesRec.Holonomic.ThirdSourceTensorNodeAffine811
namespace JonesRec.Holonomic.ThirdSourceTensorR2C5Actual811
open ThirdSourceTensorR2C5Arithmetic811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 2000000
theorem right_denominator0_factor (v N Y Z : K) : right_denominator0 v N Y Z = (v^2*Y-1)^2 := by
  simp [right_denominator0,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator1_factor (v N Y Z : K) : right_denominator1 v N Y Z = Z*N^2*(v^2*Y-1)^2*(v^6*N^4-1) := by
  simp [right_denominator1,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator2_factor (v N Y Z : K) : right_denominator2 v N Y Z = N^2*(v^2*Y-1)^2 := by
  simp [right_denominator2,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator3_factor (v N Y Z : K) : right_denominator3 v N Y Z = Y*Z*N^4*v^4*(v^2*Y-1)^2*(v^6*N^4-1) := by
  simp [right_denominator3,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator4_factor (v N Y Z : K) : right_denominator4 v N Y Z = N^4*v^4*(v^2*Y-1)^2 := by
  simp [right_denominator4,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator5_factor (v N Y Z : K) : right_denominator5 v N Y Z = Y*(N^2-Z)*(v^2*Z-1)^2*(v^6*N^4-1) := by
  simp [right_denominator5,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem actual_selected48 (v N Y Z : K) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y 48 5 =
      right_numerator0 v N Y Z / right_denominator0 v N Y Z := by
  change ThirdSourceMoments811.literalShape v N Y 3 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,right_numerator0,right_denominator0,xs,Recon.PolynomialCircuit.eval,div_eq_mul_inv] <;> ring_nf <;> simp
theorem actual_weight045 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 0 v N Y Z 4 5 = right_numerator1 v N Y Z / right_denominator1 v N Y Z := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 0 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 0 1 -
    0 = _
  rw [right_denominator1_factor]
  simp [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,SecondSourceTwoPrimitive811.primitive,right_numerator1,xs,Recon.PolynomialCircuit.eval]
  have hsmall : 1-v^2*Y*2+v^4*Y^2 ≠ 0 := by
    convert pow_ne_zero 2 hMoment.self using 1 <;> ring
  have hbig : -1+v^2*Y*2+v^4*N^2*Y-v^4*Y^2-v^6*N^2*Y^2*2+v^8*N^2*Y^3 ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 2 hMoment.self) hMoment.mixed using 1 <;> ring
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hOuter.color3,hMoment.self,hMoment.mixed,hY]
  all_goals ring_nf
  all_goals
    have hsmallY : 1-Y*v^2*2+Y^2*v^4 ≠ 0 := by
      convert hsmall using 1 <;> ring
    have hbigY : -1+Y*v^2*2+Y*v^4*N^2-Y^2*v^4-Y^2*v^6*N^2*2+Y^3*v^8*N^2 ≠ 0 := by
      convert hbig using 1 <;> ring
    field_simp [hsmall,hbig,hsmallY,hbigY] <;> ring
theorem actual_weight055 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 0 v N Y Z 5 5 = right_numerator2 v N Y Z / right_denominator2 v N Y Z := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 0 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 -
    SecondSourceTwoPrimitive811.primitive 0 v N Y = _
  rw [right_denominator2_factor]
  simp [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,SecondSourceTwoPrimitive811.primitive,right_numerator2,xs,Recon.PolynomialCircuit.eval]
  have hsmall : 1-v^2*Y*2+v^4*Y^2 ≠ 0 := by
    convert pow_ne_zero 2 hMoment.self using 1 <;> ring
  have hbig : -1+v^2*Y*2+v^4*N^2*Y-v^4*Y^2-v^6*N^2*Y^2*2+v^8*N^2*Y^3 ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 2 hMoment.self) hMoment.mixed using 1 <;> ring
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hOuter.color3,hMoment.self,hMoment.mixed,hY]
  all_goals ring_nf
  all_goals
    have hsmallY : 1-Y*v^2*2+Y^2*v^4 ≠ 0 := by
      convert hsmall using 1 <;> ring
    have hbigY : -1+Y*v^2*2+Y*v^4*N^2-Y^2*v^4-Y^2*v^6*N^2*2+Y^3*v^8*N^2 ≠ 0 := by
      convert hbig using 1 <;> ring
    field_simp [hsmall,hbig,hsmallY,hbigY] <;> ring
theorem actual_weight145 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 1 v N Y Z 4 5 = right_numerator3 v N Y Z / right_denominator3 v N Y Z := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 0 1 -
    0 = _
  rw [right_denominator3_factor]
  simp [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,SecondSourceTwoPrimitive811.primitive,right_numerator3,xs,Recon.PolynomialCircuit.eval]
  have hsmall : 1-v^2*Y*2+v^4*Y^2 ≠ 0 := by
    convert pow_ne_zero 2 hMoment.self using 1 <;> ring
  have hbig : -1+v^2*Y*2+v^4*N^2*Y-v^4*Y^2-v^6*N^2*Y^2*2+v^8*N^2*Y^3 ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 2 hMoment.self) hMoment.mixed using 1 <;> ring
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hOuter.color3,hMoment.self,hMoment.mixed,hY]
  all_goals ring_nf
  all_goals
    have hsmallY : 1-Y*v^2*2+Y^2*v^4 ≠ 0 := by
      convert hsmall using 1 <;> ring
    have hbigY : -1+Y*v^2*2+Y*v^4*N^2-Y^2*v^4-Y^2*v^6*N^2*2+Y^3*v^8*N^2 ≠ 0 := by
      convert hbig using 1 <;> ring
    field_simp [hsmall,hbig,hsmallY,hbigY] <;> ring
theorem actual_weight155 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 1 v N Y Z 5 5 = right_numerator4 v N Y Z / right_denominator4 v N Y Z := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 1 1 -
    SecondSourceTwoPrimitive811.primitive 1 v N Y = _
  rw [right_denominator4_factor]
  simp [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,SecondSourceTwoPrimitive811.primitive,right_numerator4,xs,Recon.PolynomialCircuit.eval]
  have hsmall : 1-v^2*Y*2+v^4*Y^2 ≠ 0 := by
    convert pow_ne_zero 2 hMoment.self using 1 <;> ring
  have hbig : -1+v^2*Y*2+v^4*N^2*Y-v^4*Y^2-v^6*N^2*Y^2*2+v^8*N^2*Y^3 ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 2 hMoment.self) hMoment.mixed using 1 <;> ring
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hOuter.color3,hMoment.self,hMoment.mixed,hY]
  all_goals ring_nf
  all_goals
    have hsmallY : 1-Y*v^2*2+Y^2*v^4 ≠ 0 := by
      convert hsmall using 1 <;> ring
    have hbigY : -1+Y*v^2*2+Y*v^4*N^2-Y^2*v^4-Y^2*v^6*N^2*2+Y^3*v^8*N^2 ≠ 0 := by
      convert hbig using 1 <;> ring
    field_simp [hsmall,hbig,hsmallY,hbigY] <;> ring
theorem actual_target (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z) (hY : Y ≠ 0) :
    right_numerator5 v N Y Z / right_denominator5 v N Y Z = ThirdSourceTensorNodeAffine811.b1 v N Z / Y := by
  rw [right_denominator5_factor]
  simp [right_numerator5,xs,Recon.PolynomialCircuit.eval,ThirdSourceTensorNodeAffine811.b1,ThirdSourceIndex811.indexFactor,ThirdSourceIndex811.leafFlat,ChannelState811.upper]
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hOuter.self,hOuter.mixed,hOuter.interior,hOuter.color3,hY] <;> ring
def coefficient (i : Fin 5) (v N Y Z : K) : K :=
  left_numerator v N Y Z i.castSucc / left_denominator v N Y Z i.castSucc

theorem actual_balance (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient 0 v N Y Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 48 5 +
      coefficient 1 v N Y Z * coreWeight 0 v N Y Z 4 5 +
      coefficient 2 v N Y Z * coreWeight 0 v N Y Z 5 5 +
      coefficient 3 v N Y Z * coreWeight 1 v N Y Z 4 5 +
      coefficient 4 v N Y Z * coreWeight 1 v N Y Z 5 5 =
        ThirdSourceTensorNodeAffine811.b1 v N Z / Y := by
  have h := original_fraction_balance v N Y Z hOuter hMoment hY hProjection
  simp only [Fin.sum_univ_succ,left_numerator,left_denominator,right_numerator,right_denominator,Matrix.cons_val_zero,Matrix.cons_val_succ] at h
  rw [← actual_selected48,← actual_weight045 v N Y Z hOuter hMoment hY,
    ← actual_weight055 v N Y Z hOuter hMoment hY,
    ← actual_weight145 v N Y Z hOuter hMoment hY,
    ← actual_weight155 v N Y Z hOuter hMoment hY,actual_target v N Y Z hOuter hY] at h
  simp [left_numerator5,left_denominator5,xs,Recon.PolynomialCircuit.eval] at h
  unfold coefficient
  simp [left_numerator,left_denominator,Fin.castSucc]
  linear_combination h

def evenColumn : Fin 6 → Fin 22 := ![4,6,14,16,18,20]
def oddColumn : Fin 6 → Fin 22 := ![5,7,15,17,19,21]
def selectedRow : Fin 6 → Fin 65 := ![48,50,58,60,62,64]

theorem coefficient_independent (i : Fin 5) (v N Y Z : K) :
    coefficient i v N Y Z = coefficient i v N 1 Z := by
  fin_cases i <;> rfl

theorem actual_sixfold_balance (family : Fin 6) (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient 0 v N Y Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow family) (oddColumn family) +
      coefficient 1 v N Y Z * coreWeight 0 v N Y Z (evenColumn family) (oddColumn family) +
      coefficient 2 v N Y Z * coreWeight 0 v N Y Z (oddColumn family) (oddColumn family) +
      coefficient 3 v N Y Z * coreWeight 1 v N Y Z (evenColumn family) (oddColumn family) +
      coefficient 4 v N Y Z * coreWeight 1 v N Y Z (oddColumn family) (oddColumn family) =
        ThirdSourceTensorNodeAffine811.b1 v N Z / Y := by
  fin_cases family <;> exact actual_balance v N Y Z hOuter hMoment hY hProjection

#print axioms actual_balance
#print axioms actual_sixfold_balance
#print axioms coefficient_independent
#print axioms actual_selected48
#print axioms actual_weight045
#print axioms actual_weight055
#print axioms actual_weight145
#print axioms actual_weight155
#print axioms actual_target
end
end JonesRec.Holonomic.ThirdSourceTensorR2C5Actual811
