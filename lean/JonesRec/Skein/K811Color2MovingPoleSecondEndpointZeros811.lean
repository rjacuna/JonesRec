import JonesRec.Skein.K811Color2MovingPoleSecondResidue811

/-! Exact endpoint zeros in the original rank-four coefficient numerators. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondEndpointZeros811
open Holonomic FirstK2CoefficientRecipes811
open K811Color2MovingPoleBornCanceledCoefficients811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem coefficient1_zero (v N : K) :
    canceledCoefficient1 v N (v^2*N^2)=0 := by
  have hn : numerator1 v N (v^2*N^2)=0 := by
    unfold numerator1
    ring
  simp only [canceledCoefficient1,hn,zero_div]

theorem coefficient2_zero (v N : K) :
    canceledCoefficient2 v N (v^2*N^2)=0 := by
  have hn : numerator2 v N (v^2*N^2)=0 := by
    unfold numerator2
    ring
  simp only [canceledCoefficient2,hn,zero_div]

theorem coefficient3_zero (v N : K) :
    canceledCoefficient3 v N (v^2*N^2)=0 := by
  have hn : numerator3 v N (v^2*N^2)=0 := by
    unfold numerator3
    ring
  simp only [canceledCoefficient3,hn,zero_div]

theorem coefficient5_zero (v N : K) :
    canceledCoefficient5 v N (v^2*N^2)=0 := by
  have hn : numerator5 v N (v^2*N^2)=0 := by
    unfold numerator5
    ring
  simp only [canceledCoefficient5,hn,zero_div]

theorem coefficient7_zero (v N : K) :
    canceledCoefficient7 v N (v^2*N^2)=0 := by
  have hn : numerator7 v N (v^2*N^2)=0 := by
    unfold numerator7
    ring
  simp only [canceledCoefficient7,hn,zero_div]

theorem coefficient8_zero (v N : K) :
    canceledCoefficient8 v N (v^2*N^2)=0 := by
  have hn : numerator8 v N (v^2*N^2)=0 := by
    unfold numerator8
    ring
  simp only [canceledCoefficient8,hn,zero_div]

theorem coefficient9_zero (v N : K) :
    canceledCoefficient9 v N (v^2*N^2)=0 := by
  have hn : numerator9 v N (v^2*N^2)=0 := by
    unfold numerator9
    ring
  simp only [canceledCoefficient9,hn,zero_div]

theorem coefficient12_zero (v N : K) :
    canceledCoefficient12 v N (v^2*N^2)=0 := by
  have hn : numerator12 v N (v^2*N^2)=0 := by
    unfold numerator12
    ring
  simp only [canceledCoefficient12,hn,zero_div]

theorem coefficient13_zero (v N : K) :
    canceledCoefficient13 v N (v^2*N^2)=0 := by
  have hn : numerator13 v N (v^2*N^2)=0 := by
    unfold numerator13
    ring
  simp only [canceledCoefficient13,hn,zero_div]

theorem coefficient14_zero (v N : K) :
    canceledCoefficient14 v N (v^2*N^2)=0 := by
  have hn : numerator14 v N (v^2*N^2)=0 := by
    unfold numerator14
    ring
  simp only [canceledCoefficient14,hn,zero_div]

open K811Color2MovingPoleBornCanceledMatrix811 K811Color2MovingPoleBornReducedReadout811

theorem core_endpoint_sparse (v N : K) (i j : Fin 11)
    (h0 : j≠0) (h4 : j≠4) (h6 : j≠6) :
    core v N (v^2*N^2) i j=0 := by
  have he : v^2*(v^2*N^2)-v^4*N^2=0 := by ring
  fin_cases i <;> fin_cases j <;>
    simp_all [core,reduced,K811Color2MovingPoleBornCanceledMatrix811.coefficientMatrix,direct,
      SecondSourceDirectVolume811.incidentMatrix,
      SecondSourceDirectVolume811.mixedCoefficient,
      SecondSourceDirectVolume811.topCoefficient,RankFourPrimitive811.topMultiplier,
      childScalar,coefficient1_zero,coefficient2_zero,coefficient3_zero,
      coefficient5_zero,coefficient7_zero,coefficient8_zero,coefficient9_zero,
      coefficient12_zero,coefficient13_zero,coefficient14_zero]

#print axioms core_endpoint_sparse
#print axioms coefficient1_zero
#print axioms coefficient2_zero
#print axioms coefficient3_zero
#print axioms coefficient5_zero
#print axioms coefficient7_zero
#print axioms coefficient8_zero
#print axioms coefficient9_zero
#print axioms coefficient12_zero
#print axioms coefficient13_zero
#print axioms coefficient14_zero
end
end JonesRec.Skein.K811Color2MovingPoleSecondEndpointZeros811
