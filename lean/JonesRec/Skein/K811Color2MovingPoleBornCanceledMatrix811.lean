import JonesRec.Skein.K811Color2MovingPoleBornCanceledCoefficients811

/-! The full born transport matrix after canceling its terminal pole. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornCanceledMatrix811
open Holonomic Born3SecondBinding811 FirstK2CoefficientRecipes811
open K811Color2MovingPoleBornCanceledCoefficients811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000

def coefficientMatrix (v N Y : K) : Matrix (Fin 2) (Fin 13) K :=
  ![![canceledCoefficient0 v N Y,canceledCoefficient1 v N Y,canceledCoefficient2 v N Y,0,canceledCoefficient3 v N Y,canceledCoefficient4 v N Y,canceledCoefficient5 v N Y,canceledCoefficient6 v N Y,canceledCoefficient7 v N Y,0,canceledCoefficient8 v N Y,canceledCoefficient9 v N Y,0],
    ![0,0,0,0,0,canceledCoefficient10 v N Y,0,canceledCoefficient11 v N Y,canceledCoefficient12 v N Y,0,0,canceledCoefficient13 v N Y,canceledCoefficient14 v N Y]]

theorem coefficient_binding (v N Y : K) (hi : N^2-Y≠0) (r : Fin 2) (j : Fin 13) :
    (N^2-Y)*FirstK2CoefficientRecipes811.coefficientMatrix v N Y r j =
      coefficientMatrix v N Y r j := by
  fin_cases r <;> fin_cases j <;>
    simp [coefficientMatrix,FirstK2CoefficientRecipes811.coefficientMatrix,
      canceled_binding0 v N Y hi,canceled_binding1 v N Y hi,canceled_binding2 v N Y hi,canceled_binding3 v N Y hi,canceled_binding4 v N Y hi,canceled_binding5 v N Y hi,canceled_binding6 v N Y hi,canceled_binding7 v N Y hi,canceled_binding8 v N Y hi,canceled_binding9 v N Y hi,canceled_binding10 v N Y hi,canceled_binding11 v N Y hi,canceled_binding12 v N Y hi,canceled_binding13 v N Y hi,canceled_binding14 v N Y hi]

def reduced (v N Y : K) (r : Fin 2) : Fin 11 → K :=
  let a := coefficientMatrix v N Y r
  ![a 0,a 1,a 2,a 4,a 5,a 6,a 7,
    a 8-a 12*RankFourPrimitive811.gConst v N,a 10,
    a 11-a 12*RankFourPrimitive811.gSelf v N,
    -a 12*RankFourPrimitiveBinding811.literalBirth v N]

theorem reduced_binding (v N Y : K) (hi : N^2-Y≠0) (r : Fin 2) (j : Fin 11) :
    (N^2-Y)*FirstK2RankFour811.reducedCoefficients v N Y r j = reduced v N Y r j := by
  fin_cases j <;>
    simp [FirstK2RankFour811.reducedCoefficients,reduced,
      Matrix.cons_val_zero,Matrix.cons_val_succ,mul_sub,mul_neg,← mul_assoc,
      coefficient_binding v N Y hi]

def indexFactor (v N Y : K) : K :=
  -N^2*Y^2*(v^2-1)^4/((v^2*Y-1)^2*(v^4*N^2*Y-1))
def childScalar (v N Y : K) : K :=
  -Y*(v^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2)

private theorem cancel_factor (a b d : K) (hd : d≠0) :
    d*(a/(b*d))=a/b := by
  calc
    _ = (d*d⁻¹)*(a*b⁻¹) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ = _ := by rw [mul_inv_cancel₀ hd,one_mul,div_eq_mul_inv]

theorem index_binding (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*ThirdSourceIndex811.indexFactor v N Y = indexFactor v N Y := by
  unfold ThirdSourceIndex811.indexFactor indexFactor
  rw [show (v^2*Y-1)^2*(N^2-Y)*(v^4*N^2*Y-1) =
    ((v^2*Y-1)^2*(v^4*N^2*Y-1))*(N^2-Y) by ring]
  exact cancel_factor _ _ _ hi

theorem child_binding (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*SecondSourceChild811.childScalar v N Y = childScalar v N Y := by
  exact cancel_factor _ _ _ hi

def direct (v N Y : K) (i : Fin 8) (j : Fin 11) : K :=
  if h : j.val<10 then indexFactor v N Y *
    SecondSourceDirectVolume811.incidentMatrix v N Y i ⟨j.val,h⟩ else 0

theorem direct_binding (v N Y : K) (hi : N^2-Y≠0) (i : Fin 8) (j : Fin 11) :
    (N^2-Y)*directEntry v N Y i j = direct v N Y i j := by
  unfold directEntry direct
  split_ifs <;> simp only [← mul_assoc,index_binding v N Y hi,mul_zero]

def matrix (v N Y : K) : Matrix (Fin 11) (Fin 11) K :=
  fun r j => ![reduced v N Y 0 j,
    direct v N Y 0 j,direct v N Y 1 j,direct v N Y 2 j,
    reduced v N Y 1 j,
    direct v N Y 3 j,direct v N Y 4 j,direct v N Y 5 j,
    direct v N Y 6 j,direct v N Y 7 j,
    if j=10 then childScalar v N Y else 0] r*nodeD v N Y

theorem matrix_binding (v N Y : K) (hi : N^2-Y≠0) (r j : Fin 11) :
    (N^2-Y)*compactK11 v N Y r j = matrix v N Y r j := by
  fin_cases r <;>
    simp [compactK11,matrix,Matrix.cons_val_zero,Matrix.cons_val_succ,
      ← mul_assoc,reduced_binding v N Y hi,direct_binding v N Y hi,
      mul_ite,child_binding v N Y hi]

/-- Shifted flux times transport, canceled before endpoint evaluation. -/
theorem shifted_product (v N Y : K) (hi : N^2-Y≠0)
    (hY : K811Color2MovingPoleBornPartialFractions811.futurePoint v N-v^2*Y≠0)
    (hN : K811Color2MovingPoleBornPartialFractions811.futurePoint v N-
      K811Color2MovingPoleBornFutureFlux811.normalizationPoint v N≠0) :
    K811Color2MovingPoleBornFutureFlux811.flux v N (v^2*Y) ᵥ* compactK11 v N Y =
      K811Color2MovingPoleBornFutureFlux811.dividedShift v N Y ᵥ* matrix v N Y := by
  ext j
  unfold Matrix.vecMul dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change K811Color2MovingPoleBornFutureFlux811.flux v N (v^2*Y) i * compactK11 v N Y i j =
    K811Color2MovingPoleBornFutureFlux811.dividedShift v N Y i * matrix v N Y i j
  rw [K811Color2MovingPoleBornFutureFlux811.shifted_factor v N Y hY hN i,
    ← matrix_binding v N Y hi i j]
  ring

#print axioms shifted_product
#print axioms matrix_binding
end
end JonesRec.Skein.K811Color2MovingPoleBornCanceledMatrix811
