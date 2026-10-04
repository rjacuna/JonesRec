import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
import JonesRec.Holonomic.ThirdSourceMoments811
import Mathlib.Tactic.FieldSimp
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight15DirectScalar811
open SecondSourceTwoPrimitiveCanceled811 SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
theorem cancel_top (v N Y s m u c C t : K)
    (hv : v≠0) (hN : N≠0) (hY : Y≠0) (hs : s≠0) (hm : m≠0) (hu : u≠0) (hC : C≠0) :
    (-Y*u^4/(v^2*s^2*m))*(v^5*c*t/(u^2*C))*(t*m/(N^2*Y*v*u^2)) =
    -v^2*c*t^2/(N^2*s^2*C) := by
  field_simp [hv,hN,hY,hs,hm,hu,hC] <;> ring
#print axioms cancel_top

theorem scalar1115 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    weightedIndex 1 v N Y*(-topCoefficient v N Y)*ThirdSourceIndex811.nodeFlat v N Z Y 1 1-0 =
    -v^2*(v^2*N^2-1)*(v^2*N^2-Y)^2/(N^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  change (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1)))*
    (-(-v^5*(v^2*N^2-1)*(v^2*N^2-Y)/((v^2-1)^2*(v^6*N^4-1))))*
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-0 = _
  simp only [neg_mul,neg_div,neg_neg,sub_zero]
  simpa only [neg_mul,neg_div,neg_neg,sub_zero] using cancel_top v N Y (v^2*Y-1) (v^4*N^2*Y-1) (v^2-1)
    (v^2*N^2-1) (v^6*N^4-1) (v^2*N^2-Y)
    ho.v_ne ho.N_ne hY hm.self hm.mixed ho.quantum ho.color3
#print axioms scalar1115

theorem scalar1515_zero (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    weightedIndex 0 v N Y*RankFourPrimitive811.topMultiplier v N Y*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-SecondSourceTwoPrimitive811.primitive 0 v N Y =
    (v^2*N^2-Y)*(v^6*N^4*Y-2*v^2*N^2*Y-v^2*N^2+N^2+Y)/(N^2*(v^2*Y-1)^2) := by
  change (v^2*N^2*Y^2*(v^2-1)^4/((v^2*Y-1)^2*(v^4*N^2*Y-1)))*
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-(Y-v^2*N^2) = _
  have hmix : v^4*(N^2*Y)-1 ≠ 0 := by convert hm.mixed using 1 <;> ring
  have hprod : (v^2*Y-1)^2*(v^4*N^2*Y-1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.self) hm.mixed
  have hprod2 : (v^2*Y-1)^2*(v^4*(N^2*Y)-1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.self) hmix
  have hsp : (1-v^2*Y*2+v^4*Y^2 : K)≠0 := by
    convert pow_ne_zero 2 hm.self using 1 <;> ring
  have hpd : (-1+v^2*Y*2+v^4*Y*N^2-v^4*Y^2-v^6*Y^2*N^2*2+v^8*Y^3*N^2 : K)≠0 := by
    convert hprod using 1 <;> ring
  have hmn := hm.mixed
  have hpn := hprod
  ring_nf at hmn hpn
  field_simp [hsp,hpd,hmn,hpn,hmix,hprod,hprod2,ho.v_ne,ho.N_ne,hY,hm.self,hm.mixed,ho.quantum] <;> ring_nf <;> field_simp [hsp,hpd,hmn,hpn] <;> ring
#print axioms scalar1515_zero

theorem scalar1515_one (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    weightedIndex 1 v N Y*RankFourPrimitive811.topMultiplier v N Y*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1-SecondSourceTwoPrimitive811.primitive 1 v N Y =
    -(v^2*N^2-Y)*(v^6*N^4+v^6*N^2*Y-v^4*N^2*Y-2*v^4*N^2+1)/(v^4*N^4*(v^2*Y-1)^2) := by
  change (-Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1)))*
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))-(1/Y-1/(v^2*N^2)) = _
  have hmix : v^4*(N^2*Y)-1 ≠ 0 := by convert hm.mixed using 1 <;> ring
  have hprod : (v^2*Y-1)^2*(v^4*N^2*Y-1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.self) hm.mixed
  have hprod2 : (v^2*Y-1)^2*(v^4*(N^2*Y)-1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.self) hmix
  have hsp : (1-v^2*Y*2+v^4*Y^2 : K)≠0 := by
    convert pow_ne_zero 2 hm.self using 1 <;> ring
  have hpd : (-1+v^2*Y*2+v^4*Y*N^2-v^4*Y^2-v^6*Y^2*N^2*2+v^8*Y^3*N^2 : K)≠0 := by
    convert hprod using 1 <;> ring
  have hmn := hm.mixed
  have hpn := hprod
  ring_nf at hmn hpn
  field_simp [hsp,hpd,hmn,hpn,hmix,hprod,hprod2,ho.v_ne,ho.N_ne,hY,hm.self,hm.mixed,ho.quantum] <;> ring_nf <;> field_simp [hsp,hpd,hmn,hpn] <;> ring
#print axioms scalar1515_one
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight15DirectScalar811
