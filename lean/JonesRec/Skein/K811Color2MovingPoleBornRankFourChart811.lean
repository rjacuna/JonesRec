import JonesRec.Skein.K811Color2MovingPoleBornCubicChart811

/-! Fixed-shape assembly of both rank-four rows, including the child column. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornRankFourChart811
open Holonomic K811Color2MovingPoleBornCubic811 K811Color2MovingPoleBornCubicChart811
open K811Color2MovingPoleBornFutureReduction811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def coefficientWeights (v N : K) : Fin 2 → Fin 13 → Fin 5 → K :=
  ![![weights v (normalizer0 v N) (coefficients0 v N),weights v (normalizer1 v N) (coefficients1 v N),weights v (normalizer2 v N) (coefficients2 v N),0,weights v (normalizer3 v N) (coefficients3 v N),weights v (normalizer4 v N) (coefficients4 v N),weights v (normalizer5 v N) (coefficients5 v N),weights v (normalizer6 v N) (coefficients6 v N),weights v (normalizer7 v N) (coefficients7 v N),0,weights v (normalizer8 v N) (coefficients8 v N),weights v (normalizer9 v N) (coefficients9 v N),0],
    ![0,0,0,0,0,weights v (normalizer10 v N) (coefficients10 v N),0,weights v (normalizer11 v N) (coefficients11 v N),weights v (normalizer12 v N) (coefficients12 v N),0,0,weights v (normalizer13 v N) (coefficients13 v N),weights v (normalizer14 v N) (coefficients14 v N)]]

theorem coefficient_chart (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) (r : Fin 2) (j : Fin 13) :
    raisedFactor v N Y*K811Color2MovingPoleBornCanceledMatrix811.coefficientMatrix v N Y r j =
      dotProduct (coefficientWeights v N r j) (shapes v N Y) := by
  fin_cases r <;> fin_cases j <;>
    simp [coefficientWeights,K811Color2MovingPoleBornCanceledMatrix811.coefficientMatrix,
      scaled_chart0 v N Y hv hy hm hs,scaled_chart1 v N Y hv hy hm hs,scaled_chart2 v N Y hv hy hm hs,scaled_chart3 v N Y hv hy hm hs,scaled_chart4 v N Y hv hy hm hs,scaled_chart5 v N Y hv hy hm hs,scaled_chart6 v N Y hv hy hm hs,scaled_chart7 v N Y hv hy hm hs,scaled_chart8 v N Y hv hy hm hs,scaled_chart9 v N Y hv hy hm hs,scaled_chart10 v N Y hv hy hm hs,scaled_chart11 v N Y hv hy hm hs,scaled_chart12 v N Y hv hy hm hs,scaled_chart13 v N Y hv hy hm hs,scaled_chart14 v N Y hv hy hm hs]

def reducedWeights (v N : K) (r : Fin 2) : Fin 11 → Fin 5 → K :=
  let a := coefficientWeights v N r
  ![a 0,a 1,a 2,a 4,a 5,a 6,a 7,
    a 8-RankFourPrimitive811.gConst v N • a 12,a 10,
    a 11-RankFourPrimitive811.gSelf v N • a 12,
    (-RankFourPrimitiveBinding811.literalBirth v N) • a 12]

theorem reduced_chart (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) (r : Fin 2) (j : Fin 11) :
    raisedFactor v N Y*K811Color2MovingPoleBornCanceledMatrix811.reduced v N Y r j =
      dotProduct (reducedWeights v N r j) (shapes v N Y) := by
  have h := coefficient_chart v N Y hv hy hm hs r
  fin_cases j <;>
    simp [K811Color2MovingPoleBornCanceledMatrix811.reduced,reducedWeights,
      sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_sub,mul_neg,
      ← mul_assoc,← h] <;> ring

/-- These are the existing actual born moment shapes, in the same order. -/
theorem actual_shapes (n k : ℕ) :
    shapes ActualMomentSource811.v (ActualMomentSource811.v^n) ((ActualMomentSource811.v^k)^2) =
      ActualMomentSource811.bornShape n k := rfl

#print axioms coefficient_chart
#print axioms reduced_chart
end
end JonesRec.Skein.K811Color2MovingPoleBornRankFourChart811
