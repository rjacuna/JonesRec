import JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Structure811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Scalar811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Binding811
open ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem actual_weight117 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 1 17 = (v^2*N^2-Y)^2/(v^6*N^6*(v^2*Y-1)^2) := by
  exact (ThirdSourceTensorUnitWeight17Structure811.canonical117 v N Y Z).trans
    (ThirdSourceTensorUnitWeight17Scalar811.scalar117 v N Y Z ho hm hY)
#print axioms actual_weight117

theorem cross1117 (v N Y Z : K) : coreWeight 1 v N Y Z 11 17 =
    -(v^2*N^2-1/(v^4*N^2))*coreWeight 1 v N Y Z 11 15 := by
  rw [ThirdSourceTensorUnitWeight17Structure811.canonical1117,
    ThirdSourceTensorUnitWeight15Structure811.canonical1115]
  ring
#print axioms cross1117

theorem actual_weight1117 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    coreWeight 1 v N Y Z 11 17 = (v^2*N^2-1)*(v^2*N^2-Y)^2/(v^2*N^4*(v^2*Y-1)^2) := by
  rw [cross1117,ThirdSourceTensorUnitWeight15Binding811.actual_weight1115 v N Y Z ho hm hY]
  have hsn : (1-v^2*Y*2+v^4*Y^2 : K)≠0 := by convert pow_ne_zero 2 hm.self using 1 <;> ring
  field_simp [ho.v_ne,ho.N_ne,hm.self,ho.color3,hsn] <;> ring_nf <;> field_simp [hsn] <;> ring
#print axioms actual_weight1117
end
end JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Binding811
