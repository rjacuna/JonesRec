import JonesRec.Skein.K811Color2MovingPoleBornFutureFlux811

/-! Rank-four coefficient rows with the terminal factor canceled before
specialization. Original numerators are reused verbatim. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornCanceledCoefficients811
open Holonomic Holonomic.FirstK2CoefficientRecipes811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem cancel_fraction (a d b : K) (hd : d≠0) :
    d*(a/(d*b))=a/b := by
  calc
    _ = (d*d⁻¹)*(a*b⁻¹) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hd,one_mul,div_eq_mul_inv]

def canceledDenominator0 (v N Y : K) : K := -((1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1))
def canceledCoefficient0 (v N Y : K) : K :=
  numerator0 v N Y / canceledDenominator0 v N Y

theorem canceled_binding0 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient0 v N Y = canceledCoefficient0 v N Y := by
  have hd : denominator0 v N Y = (N^2-Y)*canceledDenominator0 v N Y := by
    rw [denominator_binding0]
    unfold factorDenominator0 canceledDenominator0
    ring
  unfold coefficient0 canceledCoefficient0
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator1 (v N Y : K) : K := -((1 : K)*v^3*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1))
def canceledCoefficient1 (v N Y : K) : K :=
  numerator1 v N Y / canceledDenominator1 v N Y

theorem canceled_binding1 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient1 v N Y = canceledCoefficient1 v N Y := by
  have hd : denominator1 v N Y = (N^2-Y)*canceledDenominator1 v N Y := by
    rw [denominator_binding1]
    unfold factorDenominator1 canceledDenominator1
    ring
  unfold coefficient1 canceledCoefficient1
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator2 (v N Y : K) : K := -((-1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1))
def canceledCoefficient2 (v N Y : K) : K :=
  numerator2 v N Y / canceledDenominator2 v N Y

theorem canceled_binding2 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient2 v N Y = canceledCoefficient2 v N Y := by
  have hd : denominator2 v N Y = (N^2-Y)*canceledDenominator2 v N Y := by
    rw [denominator_binding2]
    unfold factorDenominator2 canceledDenominator2
    ring
  unfold coefficient2 canceledCoefficient2
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator3 (v N Y : K) : K := -((1 : K)*v^3*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1))
def canceledCoefficient3 (v N Y : K) : K :=
  numerator3 v N Y / canceledDenominator3 v N Y

theorem canceled_binding3 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient3 v N Y = canceledCoefficient3 v N Y := by
  have hd : denominator3 v N Y = (N^2-Y)*canceledDenominator3 v N Y := by
    rw [denominator_binding3]
    unfold factorDenominator3 canceledDenominator3
    ring
  unfold coefficient3 canceledCoefficient3
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator4 (v N Y : K) : K := -((1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1))
def canceledCoefficient4 (v N Y : K) : K :=
  numerator4 v N Y / canceledDenominator4 v N Y

theorem canceled_binding4 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient4 v N Y = canceledCoefficient4 v N Y := by
  have hd : denominator4 v N Y = (N^2-Y)*canceledDenominator4 v N Y := by
    rw [denominator_binding4]
    unfold factorDenominator4 canceledDenominator4
    ring
  unfold coefficient4 canceledCoefficient4
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator5 (v N Y : K) : K := -((1 : K)*v^3*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1))
def canceledCoefficient5 (v N Y : K) : K :=
  numerator5 v N Y / canceledDenominator5 v N Y

theorem canceled_binding5 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient5 v N Y = canceledCoefficient5 v N Y := by
  have hd : denominator5 v N Y = (N^2-Y)*canceledDenominator5 v N Y := by
    rw [denominator_binding5]
    unfold factorDenominator5 canceledDenominator5
    ring
  unfold coefficient5 canceledCoefficient5
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator6 (v N Y : K) : K := -((-1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1))
def canceledCoefficient6 (v N Y : K) : K :=
  numerator6 v N Y / canceledDenominator6 v N Y

theorem canceled_binding6 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient6 v N Y = canceledCoefficient6 v N Y := by
  have hd : denominator6 v N Y = (N^2-Y)*canceledDenominator6 v N Y := by
    rw [denominator_binding6]
    unfold factorDenominator6 canceledDenominator6
    ring
  unfold coefficient6 canceledCoefficient6
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator7 (v N Y : K) : K := -((1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^2*(v^4*N^2*Y-1))
def canceledCoefficient7 (v N Y : K) : K :=
  numerator7 v N Y / canceledDenominator7 v N Y

theorem canceled_binding7 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient7 v N Y = canceledCoefficient7 v N Y := by
  have hd : denominator7 v N Y = (N^2-Y)*canceledDenominator7 v N Y := by
    rw [denominator_binding7]
    unfold factorDenominator7 canceledDenominator7
    ring
  unfold coefficient7 canceledCoefficient7
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator8 (v N Y : K) : K := -((-1 : K)*v^3*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1))
def canceledCoefficient8 (v N Y : K) : K :=
  numerator8 v N Y / canceledDenominator8 v N Y

theorem canceled_binding8 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient8 v N Y = canceledCoefficient8 v N Y := by
  have hd : denominator8 v N Y = (N^2-Y)*canceledDenominator8 v N Y := by
    rw [denominator_binding8]
    unfold factorDenominator8 canceledDenominator8
    ring
  unfold coefficient8 canceledCoefficient8
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator9 (v N Y : K) : K := -((-1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^2*(v^4*N^2*Y-1))
def canceledCoefficient9 (v N Y : K) : K :=
  numerator9 v N Y / canceledDenominator9 v N Y

theorem canceled_binding9 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient9 v N Y = canceledCoefficient9 v N Y := by
  have hd : denominator9 v N Y = (N^2-Y)*canceledDenominator9 v N Y := by
    rw [denominator_binding9]
    unfold factorDenominator9 canceledDenominator9
    ring
  unfold coefficient9 canceledCoefficient9
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator10 (v N Y : K) : K := -((1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1))
def canceledCoefficient10 (v N Y : K) : K :=
  numerator10 v N Y / canceledDenominator10 v N Y

theorem canceled_binding10 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient10 v N Y = canceledCoefficient10 v N Y := by
  have hd : denominator10 v N Y = (N^2-Y)*canceledDenominator10 v N Y := by
    rw [denominator_binding10]
    unfold factorDenominator10 canceledDenominator10
    ring
  unfold coefficient10 canceledCoefficient10
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator11 (v N Y : K) : K := -((-1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1))
def canceledCoefficient11 (v N Y : K) : K :=
  numerator11 v N Y / canceledDenominator11 v N Y

theorem canceled_binding11 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient11 v N Y = canceledCoefficient11 v N Y := by
  have hd : denominator11 v N Y = (N^2-Y)*canceledDenominator11 v N Y := by
    rw [denominator_binding11]
    unfold factorDenominator11 canceledDenominator11
    ring
  unfold coefficient11 canceledCoefficient11
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator12 (v N Y : K) : K := -((1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1))
def canceledCoefficient12 (v N Y : K) : K :=
  numerator12 v N Y / canceledDenominator12 v N Y

theorem canceled_binding12 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient12 v N Y = canceledCoefficient12 v N Y := by
  have hd : denominator12 v N Y = (N^2-Y)*canceledDenominator12 v N Y := by
    rw [denominator_binding12]
    unfold factorDenominator12 canceledDenominator12
    ring
  unfold coefficient12 canceledCoefficient12
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator13 (v N Y : K) : K := -((1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1))
def canceledCoefficient13 (v N Y : K) : K :=
  numerator13 v N Y / canceledDenominator13 v N Y

theorem canceled_binding13 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient13 v N Y = canceledCoefficient13 v N Y := by
  have hd : denominator13 v N Y = (N^2-Y)*canceledDenominator13 v N Y := by
    rw [denominator_binding13]
    unfold factorDenominator13 canceledDenominator13
    ring
  unfold coefficient13 canceledCoefficient13
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominator14 (v N Y : K) : K := -((-1 : K)*v^1*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1))
def canceledCoefficient14 (v N Y : K) : K :=
  numerator14 v N Y / canceledDenominator14 v N Y

theorem canceled_binding14 (v N Y : K) (hi : N^2-Y≠0) :
    (N^2-Y)*coefficient14 v N Y = canceledCoefficient14 v N Y := by
  have hd : denominator14 v N Y = (N^2-Y)*canceledDenominator14 v N Y := by
    rw [denominator_binding14]
    unfold factorDenominator14 canceledDenominator14
    ring
  unfold coefficient14 canceledCoefficient14
  rw [hd]
  exact cancel_fraction _ _ _ hi

def canceledDenominators (v N Y : K) : Fin 15 → K :=
  ![canceledDenominator0 v N Y,canceledDenominator1 v N Y,canceledDenominator2 v N Y,canceledDenominator3 v N Y,canceledDenominator4 v N Y,canceledDenominator5 v N Y,canceledDenominator6 v N Y,canceledDenominator7 v N Y,canceledDenominator8 v N Y,canceledDenominator9 v N Y,canceledDenominator10 v N Y,canceledDenominator11 v N Y,canceledDenominator12 v N Y,canceledDenominator13 v N Y,canceledDenominator14 v N Y]

/-- All fifteen canceled denominators remain nonzero at the terminal index. -/
theorem actual_terminal_guards (v : K) [Ore.QGeneric v] (n : ℕ) (i : Fin 15) :
    canceledDenominators v (v^n) ((v^n)^2) i ≠ 0 := by
  have h := RankFourPrimitive811.regular_lattice v n n
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  fin_cases i <;>
    simp only [canceledDenominators,Matrix.cons_val_zero,Matrix.cons_val_succ,
      canceledDenominator0,canceledDenominator1,canceledDenominator2,canceledDenominator3,canceledDenominator4,canceledDenominator5,canceledDenominator6,canceledDenominator7,canceledDenominator8,canceledDenominator9,canceledDenominator10,canceledDenominator11,canceledDenominator12,canceledDenominator13,canceledDenominator14] <;>
    repeat' first | apply neg_ne_zero.mpr | apply mul_ne_zero | apply pow_ne_zero |
      (norm_num; done) | exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact hc

#print axioms actual_terminal_guards
#print axioms canceled_binding0
#print axioms canceled_binding1
#print axioms canceled_binding2
#print axioms canceled_binding3
#print axioms canceled_binding4
#print axioms canceled_binding5
#print axioms canceled_binding6
#print axioms canceled_binding7
#print axioms canceled_binding8
#print axioms canceled_binding9
#print axioms canceled_binding10
#print axioms canceled_binding11
#print axioms canceled_binding12
#print axioms canceled_binding13
#print axioms canceled_binding14
end
end JonesRec.Skein.K811Color2MovingPoleBornCanceledCoefficients811
