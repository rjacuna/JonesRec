import JonesRec.Holonomic.ThirdSourceTensorR2C4Arithmetic811
import JonesRec.Holonomic.ThirdSourceTensorTopDiagonalReuse811
import JonesRec.Holonomic.ThirdSourceTensorNodeAffine811
namespace JonesRec.Holonomic.ThirdSourceTensorR2C4Actual811
open ThirdSourceTensorR2C4Arithmetic811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
theorem right_denominator0_factor (v N Y Z : K) : right_denominator0 v N Y Z = v^2*Y-1 := by
  simp [right_denominator0,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator1_factor (v N Y Z : K) : right_denominator1 v N Y Z = (v^2*Y-1)^2 := by
  simp [right_denominator1,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator2_factor (v N Y Z : K) : right_denominator2 v N Y Z = Z*(v^2*Y-1)^2 := by
  simp [right_denominator2,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator3_factor (v N Y Z : K) : right_denominator3 v N Y Z = v^2*N^2*Z*Y*(v^2*Y-1)^2 := by
  simp [right_denominator3,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem right_denominator4_factor (v N Y Z : K) : right_denominator4 v N Y Z = Y*(v^2*Z-1)^2*(N^2-Z) := by
  simp [right_denominator4,xs,Recon.PolynomialCircuit.eval] <;> ring
theorem actual_selected31 (v N Y Z : K) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y 31 4 =
      right_numerator0 v N Y Z / right_denominator0 v N Y Z := by
  change ThirdSourceMoments811.literalShape v N Y 2 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,right_numerator0,right_denominator0,xs,Recon.PolynomialCircuit.eval,div_eq_mul_inv] <;> ring_nf <;> simp
theorem actual_selected47 (v N Y Z : K) :
    ThirdSourceTensorSelectedBinding811.coreSelected v N Y 47 4 =
      right_numerator1 v N Y Z / right_denominator1 v N Y Z := by
  change ThirdSourceMoments811.literalShape v N Y 3 = _
  simp [ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,right_numerator1,right_denominator1,xs,Recon.PolynomialCircuit.eval,div_eq_mul_inv] <;> ring_nf <;> simp
theorem actual_weight044 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 0 v N Y Z 4 4 = right_numerator2 v N Y Z / right_denominator2 v N Y Z := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 0 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 0 0 -
    SecondSourceTwoPrimitive811.primitive 0 v N Y = _
  rw [right_denominator2_factor]
  simp [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,SecondSourceTwoPrimitive811.primitive,right_numerator2,xs,Recon.PolynomialCircuit.eval]
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hMoment.self,hMoment.mixed,hY] <;> ring
theorem actual_weight144 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 1 v N Y Z 4 4 = right_numerator3 v N Y Z / right_denominator3 v N Y Z := by
  change SecondSourceTwoPrimitiveCanceled811.weightedIndex 1 v N Y *
    RankFourPrimitive811.topMultiplier v N Y * ThirdSourceIndex811.nodeFlat v N Z Y 0 0 -
    SecondSourceTwoPrimitive811.primitive 1 v N Y = _
  rw [right_denominator3_factor]
  simp [SecondSourceTwoPrimitiveCanceled811.weightedIndex,RankFourPrimitive811.topMultiplier,ThirdSourceIndex811.nodeFlat,ChannelState811.upper,SecondSourceTwoPrimitive811.primitive,right_numerator3,xs,Recon.PolynomialCircuit.eval]
  have hsmall : 1-v^2*Y*2+v^4*Y^2 ≠ 0 := by
    convert pow_ne_zero 2 hMoment.self using 1 <;> ring
  have hbig : -1+v^2*Y*2+v^4*N^2*Y-v^4*Y^2-v^6*N^2*Y^2*2+v^8*N^2*Y^3 ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 2 hMoment.self) hMoment.mixed using 1 <;> ring
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hMoment.self,hMoment.mixed,hY]
  ring_nf
  field_simp [hsmall,hbig] <;> ring
theorem actual_target (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z) (hY : Y ≠ 0) :
    right_numerator4 v N Y Z / right_denominator4 v N Y Z = ThirdSourceTensorNodeAffine811.a1 v N Z / Y := by
  rw [right_denominator4_factor]
  simp [right_numerator4,xs,Recon.PolynomialCircuit.eval,ThirdSourceTensorNodeAffine811.a1,ThirdSourceIndex811.indexFactor,ThirdSourceIndex811.leafFlat,ChannelState811.upper]
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hOuter.self,hOuter.mixed,hOuter.interior,hY] <;> ring
def coefficient (i : Fin 4) (v N Y Z : K) : K := left_numerator v N Y Z i.castSucc / left_denominator v N Y Z i.castSucc
theorem actual_balance (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hFrame : 2*Z-1 ≠ 0) :
    coefficient 0 v N Y Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 31 4 +
      coefficient 1 v N Y Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 47 4 +
      coefficient 2 v N Y Z * coreWeight 0 v N Y Z 4 4 +
      coefficient 3 v N Y Z * coreWeight 1 v N Y Z 4 4 = ThirdSourceTensorNodeAffine811.a1 v N Z / Y := by
  have h := original_fraction_balance v N Y Z hOuter hMoment hY hFrame
  simp only [Fin.sum_univ_succ,left_numerator,left_denominator,right_numerator,right_denominator,Matrix.cons_val_zero,Matrix.cons_val_succ] at h
  rw [← actual_selected31,← actual_selected47,← actual_weight044 v N Y Z hOuter hMoment hY,
    ← actual_weight144 v N Y Z hOuter hMoment hY, actual_target v N Y Z hOuter hY] at h
  simp [left_numerator4,left_denominator4,xs,Recon.PolynomialCircuit.eval] at h
  unfold coefficient
  simp [left_numerator,left_denominator,Fin.castSucc]
  linear_combination h
def familyColumn : Fin 6 → Fin 22 := ![4,6,14,16,18,20]
def familySelected1 : Fin 6 → Fin 65 := ![31,32,39,40,41,42]
def familySelected2 : Fin 6 → Fin 65 := ![47,49,57,59,61,63]

theorem coefficient_independent (i : Fin 4) (v N Y Z : K) :
    coefficient i v N Y Z = coefficient i v N 1 Z := by
  fin_cases i <;> rfl

theorem actual_sixfold_balance (family : Fin 6) (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hFrame : 2*Z-1 ≠ 0) :
    coefficient 0 v N Y Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (familySelected1 family) (familyColumn family) +
      coefficient 1 v N Y Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (familySelected2 family) (familyColumn family) +
      coefficient 2 v N Y Z * coreWeight 0 v N Y Z (familyColumn family) (familyColumn family) +
      coefficient 3 v N Y Z * coreWeight 1 v N Y Z (familyColumn family) (familyColumn family) =
      ThirdSourceTensorNodeAffine811.a1 v N Z / Y := by
  fin_cases family <;> exact actual_balance v N Y Z hOuter hMoment hY hFrame

#print axioms actual_sixfold_balance
#print axioms coefficient_independent

#print axioms actual_balance
end
end JonesRec.Holonomic.ThirdSourceTensorR2C4Actual811
