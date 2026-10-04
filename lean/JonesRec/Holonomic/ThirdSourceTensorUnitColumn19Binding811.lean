import JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Scalar811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Binding811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitColumn19Binding811
open ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem actual_weight119 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 1 19=-(v^4*N^2-1)^2*(v^2*N^2-Y)^2/(N^2*v^2*(v^2*Y-1)^2*(v^6*N^4-1)^2) := by
  exact (ThirdSourceTensorUnitWeight19Structure811.canonical119 v N Y Z).trans
    (ThirdSourceTensorUnitWeight19Scalar811.scalar119 v N Y Z ho hm hY)
#print axioms actual_weight119

theorem actual_weight919 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    coreWeight 1 v N Y Z 9 19=-(v^4*N^2-1)^2*(v^2*N^2-Y)^2/(N^2*v^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  exact (ThirdSourceTensorUnitWeight19Structure811.canonical919 v N Y Z).trans
    (ThirdSourceTensorUnitWeight19Scalar811.scalar919 v N Y Z ho hm hY hc1 hc2)
#print axioms actual_weight919

theorem cross1319 (v N Y Z : K) : coreWeight 1 v N Y Z 13 19=
    -(v^2*N^2-1/v^2)*coreWeight 1 v N Y Z 13 15 := by
  rw [ThirdSourceTensorUnitWeight19Structure811.canonical1319,
    ThirdSourceTensorUnitWeight15Structure811.canonical1315]
  ring
#print axioms cross1319

theorem actual_weight1319 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 13 19=(v^2*N^2-1)*(v^4*N^2-1)*(v^2*N^2-Y)^2/(N^2*(v^2*Y-1)^2*(v^6*N^4-1)) := by
  rw [cross1319,ThirdSourceTensorUnitWeight15Binding811.actual_weight1315 v N Y Z ho hm hY]
  have hsn : (1-v^2*Y*2+v^4*Y^2 : K)≠0 := by convert pow_ne_zero 2 hm.self using 1 <;> ring
  field_simp [ho.v_ne,ho.N_ne,hm.self,ho.color3,hsn] <;> ring_nf <;> field_simp [hsn] <;> ring
#print axioms actual_weight1319
end
end JonesRec.Holonomic.ThirdSourceTensorUnitColumn19Binding811
