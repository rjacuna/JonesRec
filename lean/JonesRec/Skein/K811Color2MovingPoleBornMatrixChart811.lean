import JonesRec.Skein.K811Color2MovingPoleBornDirectChart811

/-! Full fixed-shape decomposition of the canceled, scaled born matrix. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornMatrixChart811
open Holonomic K811Color2MovingPoleBornCubicChart811 K811Color2MovingPoleBornDirectChart811
open K811Color2MovingPoleBornRankFourChart811 K811Color2MovingPoleBornFutureReduction811
open K811Color2MovingPoleBornReducedReadout811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000

def incidentWeights (v N : K) : Fin 8 → Fin 10 → Fin 5 → K :=
  let a := scalarWeights v N
  ![![a 0,a 1,-a 3,(v^2*N^2-1/(v^4*N^2)) • a 3,0,0,0,0,0,0],
    ![0,0,a 4,0,0,0,0,0,0,0],
    ![0,0,0,a 4,0,0,0,0,0,0],
    ![0,0,0,0,a 0,a 1,0,-a 3,(v^2*N^2-1/(v^4*N^2)) • a 3,0],
    ![0,0,0,0,a 0,0,a 2,-a 3,0,(v^2*N^2-1/v^2) • a 3],
    ![0,0,0,0,0,0,0,a 4,0,0],
    ![0,0,0,0,0,0,0,0,a 4,0],
    ![0,0,0,0,0,0,0,0,0,a 4]]

theorem incident_chart (v N Y : K) (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : gap v N≠0) (i : Fin 8) (j : Fin 10) :
    raisedFactor v N Y*K811Color2MovingPoleBornCanceledMatrix811.indexFactor v N Y*
      SecondSourceDirectVolume811.incidentMatrix v N Y i j =
      dotProduct (incidentWeights v N i j) (shapes v N Y) := by
  have h0 := scalar_chart v N Y h hc ha 0
  have h1 := scalar_chart v N Y h hc ha 1
  have h2 := scalar_chart v N Y h hc ha 2
  have h3 := scalar_chart v N Y h hc ha 3
  have h4 := scalar_chart v N Y h hc ha 4
  simp only [scalars,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] at h0 h1 h2 h3 h4
  fin_cases i <;> fin_cases j <;>
    simp [SecondSourceDirectVolume811.incidentMatrix,incidentWeights,
      neg_dotProduct,smul_dotProduct,smul_eq_mul,← h0,← h1,← h2,← h3,← h4] <;> ring

def directWeights (v N : K) (i : Fin 8) (j : Fin 11) : Fin 5 → K :=
  if h : j.val<10 then incidentWeights v N i ⟨j.val,h⟩ else 0

theorem direct_chart (v N Y : K) (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : gap v N≠0) (i : Fin 8) (j : Fin 11) :
    raisedFactor v N Y*K811Color2MovingPoleBornCanceledMatrix811.direct v N Y i j =
      dotProduct (directWeights v N i j) (shapes v N Y) := by
  unfold K811Color2MovingPoleBornCanceledMatrix811.direct directWeights
  split_ifs
  · rw [← mul_assoc]
    exact incident_chart v N Y h hc ha i _
  · simp

def matrixWeights (v N : K) : Fin 11 → Fin 11 → Fin 5 → K :=
  fun r j => ![reducedWeights v N 0 j,
    directWeights v N 0 j,directWeights v N 1 j,directWeights v N 2 j,
    reducedWeights v N 1 j,
    directWeights v N 3 j,directWeights v N 4 j,directWeights v N 5 j,
    directWeights v N 6 j,directWeights v N 7 j,
    if j=10 then scalarWeights v N 4 else 0] r

theorem matrix_chart (v N Y : K) (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : gap v N≠0) (i j : Fin 11) :
    raisedFactor v N Y*core v N Y i j =
      dotProduct (matrixWeights v N i j) (shapes v N Y) := by
  fin_cases i <;>
    simp [core,matrixWeights,reduced_chart v N Y h.v_ne h.X_ne h.mixed h.self,
      direct_chart v N Y h hc ha,mul_ite,child_chart v N Y h hc ha]
  split_ifs <;> simp

#print axioms incident_chart
#print axioms matrix_chart
end
end JonesRec.Skein.K811Color2MovingPoleBornMatrixChart811
