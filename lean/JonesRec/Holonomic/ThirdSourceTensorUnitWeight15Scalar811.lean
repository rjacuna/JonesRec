import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Numerator811
import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
import JonesRec.Holonomic.ThirdSourceMoments811
import Mathlib.Tactic.FieldSimp
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Scalar811
open FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811 SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
theorem scalar115 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    weightedCoefficient7 1 v N Y*ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 =
    -(v^2*N^2-1)*(v^2*N^2-Y)^2/(v^2*N^4*(v^2*Y-1)^2*(v^6*N^4-1)^2) := by
  change (-numerator7 v N Y/(v^2*Y*N^2*reducedDenominator7 v N Y))*
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-0 = _
  rw [ThirdSourceTensorUnitWeight15Numerator811.factor7]
  unfold reducedDenominator7
  have hmix : v^4*(N^2*Y)-1 ≠ 0 := by convert hm.mixed using 1 <;> ring
  have hprod : (v^2*Y-1)^2*(v^4*N^2*Y-1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.self) hm.mixed
  have hprod2 : (v^2*Y-1)^2*(v^4*(N^2*Y)-1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.self) hmix
  have hmn := hm.mixed
  have hpn := hprod
  ring_nf at hmn hpn
  field_simp [hmn,hpn,hmix,hprod,hprod2,ho.v_ne,ho.N_ne,hY,hm.self,hm.mixed,ho.quantum,ho.color3] <;> ring_nf <;> field_simp [hmn,hpn] <;> ring
#print axioms scalar115

theorem reduced915 (v N Y : K) (hv : v≠0) (hN : N≠0) (hY : Y≠0)
    (hs : v^2*Y-1≠0) (hm : v^4*N^2*Y-1≠0) (hc : v^6*N^4-1≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    weightedCoefficient12 1 v N Y - weightedCoefficient14 1 v N Y*RankFourPrimitive811.gConst v N =
    v*Y*(v^2-1)^2*(v^4*N^2-1)*(v^2*N^2-Y)/((v^2*Y-1)^2*(v^6*N^4-1)*(v^4*N^2*Y-1)) := by
  change -numerator12 v N Y/(v^2*Y*N^2*reducedDenominator12 v N Y) -
    (-numerator14 v N Y/(v^2*Y*N^2*reducedDenominator14 v N Y))*_ = _
  rw [ThirdSourceTensorUnitWeight15Numerator811.factor12,ThirdSourceTensorUnitWeight15Numerator811.factor14]
  unfold reducedDenominator12 reducedDenominator14 RankFourPrimitive811.gConst RankFourPrimitive811.common
  field_simp [hv,hN,hY,hs,hm,hc,hc1,hc2] <;> ring
#print axioms reduced915

theorem scalar915 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    (weightedCoefficient12 1 v N Y-weightedCoefficient14 1 v N Y*RankFourPrimitive811.gConst v N)*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 =
    (v^4*N^2-1)*(v^2*N^2-Y)^2/(N^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  rw [reduced915 v N Y ho.v_ne ho.N_ne hY hm.self hm.mixed ho.color3 hc1 hc2]
  change (v*Y*(v^2-1)^2*(v^4*N^2-1)*(v^2*N^2-Y)/((v^2*Y-1)^2*(v^6*N^4-1)*(v^4*N^2*Y-1)))*
      ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-0 = _
  have hmix : v^4*(N^2*Y)-1 ≠ 0 := by convert hm.mixed using 1 <;> ring
  have hprod : (v^2*Y-1)^2*(v^4*N^2*Y-1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.self) hm.mixed
  have hprod2 : (v^2*Y-1)^2*(v^4*(N^2*Y)-1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.self) hmix
  have hmn := hm.mixed
  have hpn := hprod
  ring_nf at hmn hpn
  field_simp [hmn,hpn,hmix,hprod,hprod2,ho.v_ne,ho.N_ne,hY,hm.self,hm.mixed,ho.quantum,ho.color3] <;> ring_nf <;> field_simp [hmn,hpn] <;> ring
#print axioms scalar915
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Scalar811
