import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
import JonesRec.Holonomic.ThirdSourceMoments811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Binding811
open ThirdSourceTensorCanonicalBinding811 FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
/-- Actual canceled weighted row; valid also on the original closed upper face. -/
theorem actual_weight19 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 1 v N Y Z 1 9 =
      -Y*(v^2*N^2-1)*(v^2*N^2-Y)/(v^2*N^4*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  change (-numerator4 v N Y/(v^2*Y*N^2*reducedDenominator4 v N Y)) *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)) - 0 = _
  rw [sub_zero]
  unfold reducedDenominator4 numerator4
  field_simp [hOuter.v_ne,hOuter.N_ne,hY,hOuter.quantum,hMoment.self,hMoment.mixed,hOuter.color3]
  ring_nf
  have hm : -1+Y*v^4*N^2≠0 := by
    convert hMoment.mixed using 1 <;> ring
  have hsmall : 1-Y*v^2*2+Y^2*v^4≠0 := by
    convert pow_ne_zero 2 hMoment.self using 1 <;> ring
  have hbig : -1+Y*v^2*2+Y*v^4*N^2-Y^2*v^4-Y^2*v^6*N^2*2+Y^3*v^8*N^2≠0 := by
    convert mul_ne_zero (pow_ne_zero 2 hMoment.self) hMoment.mixed using 1 <;> ring
  have hm2 : -1+v^4*N^2*Y≠0 := by
    convert hMoment.mixed using 1 <;> ring
  field_simp [hm,hsmall,hbig,hm2]
  ring
#print axioms actual_weight19
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Binding811
