import JonesRec.Holonomic.FirstK2TermComparisons811

/-! The original first-K2 products interpreted as actual incident matrices.
All first endpoints are included; only the second index is strict. -/
namespace JonesRec.Holonomic.FirstK2IncidentModel811
open Recon.PolynomialCircuit FirstK2TermComparisons811 JonesRec.Ore.Check.A811FirstK2Scalar
open FirstK2CoefficientRecipes811 FirstK2Flux811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def fraction (v N Y X : K) (a b : Expr 4) : K := eval ![v,N,Y,X] a/eval ![v,N,Y,X] b
def leaf (v N Y X : K) : Matrix (Fin 2) (Fin 2) K := ChannelState811.upper
  (fraction v N Y X leafNum0 leafDen0) (fraction v N Y X leafNum1 leafDen1)
  (fraction v N Y X leafNum3 leafDen3)
def nodeFirst (v N Y X : K) : Matrix (Fin 2) (Fin 2) K := ChannelState811.upper
  (fraction v N Y X node1Num0 node1Den0) (fraction v N Y X node1Num1 node1Den1)
  (fraction v N Y X node1Num3 node1Den3)
def nodeSecond (v N Y X : K) : Matrix (Fin 2) (Fin 2) K := ChannelState811.upper
  (fraction v N Y X node2Num0 node2Den0) (fraction v N Y X node2Num1 node2Den1)
  (fraction v N Y X node2Num3 node2Den3)
def firstMatrix (v N Y X : K) : Matrix (Fin 4) (Fin 4) K :=
  fun c d => leaf v N Y X ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm c).1 ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm d).1*
    nodeFirst v N Y X ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm c).2 ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm d).2

def sourceRow (v N Y X : K) : Matrix (Fin 2) (Fin 4) K :=
  fun r c => if ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm c).1=r then
    fraction v N Y X indexNum indexDen*nodeSecond v N Y X 0 ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm c).2 else 0

theorem flux_regular (v N Y X : K) (h : Regular v N Y X) :
    FirstK2FluxBinding811.Regular v N X Y :=
  ⟨⟨h.v_ne,h.N_ne,one_ne_zero,h.Y_ne,h.S_ne,h.C_ne,h.R2_ne,h.H2_ne,h.I2_ne⟩,
    h.X_ne,h.R1_ne,h.H1_ne⟩

theorem bNum_binding0 (v N Y X : K) : eval ![v,N,Y,X] bNum0=FirstK2FluxBinding811.literalNumerator0 v N X Y := by
  simp [bNum0,FirstK2FluxBinding811.literalNumerator0,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem bDen_binding0 (v N Y X : K) : eval ![v,N,Y,X] bDen0=FirstK2FluxBinding811.factorDenominator0 v N X Y := by
  simp [bDen0,I2,R2,R1,H2,H1,C,FirstK2FluxBinding811.factorDenominator0,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem b_fraction0 (v N Y X : K) (h : Regular v N Y X) : fraction v N Y X bNum0 bDen0=incidentFlux v N X Y 0 0 := by
  unfold fraction
  rw [bNum_binding0,bDen_binding0,← FirstK2FluxBinding811.denominator_binding0]
  exact FirstK2FluxBinding811.fraction_binding0 v N X Y (flux_regular v N Y X h)

theorem bNum_binding1 (v N Y X : K) : eval ![v,N,Y,X] bNum1=FirstK2FluxBinding811.literalNumerator1 v N X Y := by
  simp [bNum1,FirstK2FluxBinding811.literalNumerator1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem bDen_binding1 (v N Y X : K) : eval ![v,N,Y,X] bDen1=FirstK2FluxBinding811.factorDenominator1 v N X Y := by
  simp [bDen1,I2,R2,R1,H2,H1,C,FirstK2FluxBinding811.factorDenominator1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem b_fraction1 (v N Y X : K) (h : Regular v N Y X) : fraction v N Y X bNum1 bDen1=incidentFlux v N X Y 0 1 := by
  unfold fraction
  rw [bNum_binding1,bDen_binding1,← FirstK2FluxBinding811.denominator_binding1]
  exact FirstK2FluxBinding811.fraction_binding1 v N X Y (flux_regular v N Y X h)

theorem cNum_binding0 (v N Y X : K) : eval ![v,N,Y,X] cNum0=FirstK2FluxBinding811.literalNumerator4 v N X Y := by
  simp [cNum0,FirstK2FluxBinding811.literalNumerator4,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem cDen_binding0 (v N Y X : K) : eval ![v,N,Y,X] cDen0=FirstK2FluxBinding811.factorDenominator4 v N X Y := by
  simp [cDen0,I2,R2,R1,H2,H1,C,FirstK2FluxBinding811.factorDenominator4,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem c_fraction0 (v N Y X : K) (h : Regular v N Y X) : fraction v N Y X cNum0 cDen0=incidentDividedFlux v N X Y 0 0 := by
  unfold fraction
  rw [cNum_binding0,cDen_binding0,← FirstK2FluxBinding811.denominator_binding4]
  exact FirstK2FluxBinding811.fraction_binding4 v N X Y (flux_regular v N Y X h)

theorem cNum_binding1 (v N Y X : K) : eval ![v,N,Y,X] cNum1=FirstK2FluxBinding811.literalNumerator5 v N X Y := by
  simp [cNum1,FirstK2FluxBinding811.literalNumerator5,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem cDen_binding1 (v N Y X : K) : eval ![v,N,Y,X] cDen1=FirstK2FluxBinding811.factorDenominator5 v N X Y := by
  simp [cDen1,I2,R2,R1,H2,H1,C,FirstK2FluxBinding811.factorDenominator5,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem c_fraction1 (v N Y X : K) (h : Regular v N Y X) : fraction v N Y X cNum1 cDen1=incidentDividedFlux v N X Y 0 1 := by
  unfold fraction
  rw [cNum_binding1,cDen_binding1,← FirstK2FluxBinding811.denominator_binding5]
  exact FirstK2FluxBinding811.fraction_binding5 v N X Y (flux_regular v N Y X h)

theorem aNum_binding0 (v N Y X : K) : eval ![v,N,Y,X] aNum0=numerator0 v N Y := by
  simp [aNum0,numerator0,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding0 (v N Y X : K) : eval ![v,N,Y,X] aDen0=FirstK2CoefficientRecipes811.factorDenominator0 v N Y := by
  simp [aDen0,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator0,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction0 (v N Y X : K) : fraction v N Y X aNum0 aDen0=coefficient0 v N Y := by
  unfold fraction coefficient0
  rw [aNum_binding0,aDen_binding0,← FirstK2CoefficientRecipes811.denominator_binding0]

theorem aNum_binding1 (v N Y X : K) : eval ![v,N,Y,X] aNum1=numerator1 v N Y := by
  simp [aNum1,numerator1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding1 (v N Y X : K) : eval ![v,N,Y,X] aDen1=FirstK2CoefficientRecipes811.factorDenominator1 v N Y := by
  simp [aDen1,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction1 (v N Y X : K) : fraction v N Y X aNum1 aDen1=coefficient1 v N Y := by
  unfold fraction coefficient1
  rw [aNum_binding1,aDen_binding1,← FirstK2CoefficientRecipes811.denominator_binding1]

theorem aNum_binding2 (v N Y X : K) : eval ![v,N,Y,X] aNum2=numerator2 v N Y := by
  simp [aNum2,numerator2,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding2 (v N Y X : K) : eval ![v,N,Y,X] aDen2=FirstK2CoefficientRecipes811.factorDenominator2 v N Y := by
  simp [aDen2,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator2,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction2 (v N Y X : K) : fraction v N Y X aNum2 aDen2=coefficient2 v N Y := by
  unfold fraction coefficient2
  rw [aNum_binding2,aDen_binding2,← FirstK2CoefficientRecipes811.denominator_binding2]

theorem aNum_binding3 (v N Y X : K) : eval ![v,N,Y,X] aNum3=numerator3 v N Y := by
  simp [aNum3,numerator3,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding3 (v N Y X : K) : eval ![v,N,Y,X] aDen3=FirstK2CoefficientRecipes811.factorDenominator3 v N Y := by
  simp [aDen3,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator3,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction3 (v N Y X : K) : fraction v N Y X aNum3 aDen3=coefficient3 v N Y := by
  unfold fraction coefficient3
  rw [aNum_binding3,aDen_binding3,← FirstK2CoefficientRecipes811.denominator_binding3]

theorem aNum_binding4 (v N Y X : K) : eval ![v,N,Y,X] aNum4=numerator4 v N Y := by
  simp [aNum4,numerator4,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding4 (v N Y X : K) : eval ![v,N,Y,X] aDen4=FirstK2CoefficientRecipes811.factorDenominator4 v N Y := by
  simp [aDen4,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator4,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction4 (v N Y X : K) : fraction v N Y X aNum4 aDen4=coefficient4 v N Y := by
  unfold fraction coefficient4
  rw [aNum_binding4,aDen_binding4,← FirstK2CoefficientRecipes811.denominator_binding4]

theorem aNum_binding5 (v N Y X : K) : eval ![v,N,Y,X] aNum5=numerator5 v N Y := by
  simp [aNum5,numerator5,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding5 (v N Y X : K) : eval ![v,N,Y,X] aDen5=FirstK2CoefficientRecipes811.factorDenominator5 v N Y := by
  simp [aDen5,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator5,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction5 (v N Y X : K) : fraction v N Y X aNum5 aDen5=coefficient5 v N Y := by
  unfold fraction coefficient5
  rw [aNum_binding5,aDen_binding5,← FirstK2CoefficientRecipes811.denominator_binding5]

theorem aNum_binding6 (v N Y X : K) : eval ![v,N,Y,X] aNum6=numerator6 v N Y := by
  simp [aNum6,numerator6,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding6 (v N Y X : K) : eval ![v,N,Y,X] aDen6=FirstK2CoefficientRecipes811.factorDenominator6 v N Y := by
  simp [aDen6,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator6,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction6 (v N Y X : K) : fraction v N Y X aNum6 aDen6=coefficient6 v N Y := by
  unfold fraction coefficient6
  rw [aNum_binding6,aDen_binding6,← FirstK2CoefficientRecipes811.denominator_binding6]

theorem aNum_binding7 (v N Y X : K) : eval ![v,N,Y,X] aNum7=numerator7 v N Y := by
  simp [aNum7,numerator7,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding7 (v N Y X : K) : eval ![v,N,Y,X] aDen7=FirstK2CoefficientRecipes811.factorDenominator7 v N Y := by
  simp [aDen7,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator7,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction7 (v N Y X : K) : fraction v N Y X aNum7 aDen7=coefficient7 v N Y := by
  unfold fraction coefficient7
  rw [aNum_binding7,aDen_binding7,← FirstK2CoefficientRecipes811.denominator_binding7]

theorem aNum_binding8 (v N Y X : K) : eval ![v,N,Y,X] aNum8=numerator8 v N Y := by
  simp [aNum8,numerator8,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding8 (v N Y X : K) : eval ![v,N,Y,X] aDen8=FirstK2CoefficientRecipes811.factorDenominator8 v N Y := by
  simp [aDen8,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator8,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction8 (v N Y X : K) : fraction v N Y X aNum8 aDen8=coefficient8 v N Y := by
  unfold fraction coefficient8
  rw [aNum_binding8,aDen_binding8,← FirstK2CoefficientRecipes811.denominator_binding8]

theorem aNum_binding9 (v N Y X : K) : eval ![v,N,Y,X] aNum9=numerator9 v N Y := by
  simp [aNum9,numerator9,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding9 (v N Y X : K) : eval ![v,N,Y,X] aDen9=FirstK2CoefficientRecipes811.factorDenominator9 v N Y := by
  simp [aDen9,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator9,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction9 (v N Y X : K) : fraction v N Y X aNum9 aDen9=coefficient9 v N Y := by
  unfold fraction coefficient9
  rw [aNum_binding9,aDen_binding9,← FirstK2CoefficientRecipes811.denominator_binding9]

theorem aNum_binding10 (v N Y X : K) : eval ![v,N,Y,X] aNum10=numerator10 v N Y := by
  simp [aNum10,numerator10,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding10 (v N Y X : K) : eval ![v,N,Y,X] aDen10=FirstK2CoefficientRecipes811.factorDenominator10 v N Y := by
  simp [aDen10,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator10,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction10 (v N Y X : K) : fraction v N Y X aNum10 aDen10=coefficient10 v N Y := by
  unfold fraction coefficient10
  rw [aNum_binding10,aDen_binding10,← FirstK2CoefficientRecipes811.denominator_binding10]

theorem aNum_binding11 (v N Y X : K) : eval ![v,N,Y,X] aNum11=numerator11 v N Y := by
  simp [aNum11,numerator11,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding11 (v N Y X : K) : eval ![v,N,Y,X] aDen11=FirstK2CoefficientRecipes811.factorDenominator11 v N Y := by
  simp [aDen11,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator11,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction11 (v N Y X : K) : fraction v N Y X aNum11 aDen11=coefficient11 v N Y := by
  unfold fraction coefficient11
  rw [aNum_binding11,aDen_binding11,← FirstK2CoefficientRecipes811.denominator_binding11]

theorem aNum_binding12 (v N Y X : K) : eval ![v,N,Y,X] aNum12=numerator12 v N Y := by
  simp [aNum12,numerator12,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding12 (v N Y X : K) : eval ![v,N,Y,X] aDen12=FirstK2CoefficientRecipes811.factorDenominator12 v N Y := by
  simp [aDen12,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator12,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction12 (v N Y X : K) : fraction v N Y X aNum12 aDen12=coefficient12 v N Y := by
  unfold fraction coefficient12
  rw [aNum_binding12,aDen_binding12,← FirstK2CoefficientRecipes811.denominator_binding12]

theorem aNum_binding13 (v N Y X : K) : eval ![v,N,Y,X] aNum13=numerator13 v N Y := by
  simp [aNum13,numerator13,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding13 (v N Y X : K) : eval ![v,N,Y,X] aDen13=FirstK2CoefficientRecipes811.factorDenominator13 v N Y := by
  simp [aDen13,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator13,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction13 (v N Y X : K) : fraction v N Y X aNum13 aDen13=coefficient13 v N Y := by
  unfold fraction coefficient13
  rw [aNum_binding13,aDen_binding13,← FirstK2CoefficientRecipes811.denominator_binding13]

theorem aNum_binding14 (v N Y X : K) : eval ![v,N,Y,X] aNum14=numerator14 v N Y := by
  simp [aNum14,numerator14,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem aDen_binding14 (v N Y X : K) : eval ![v,N,Y,X] aDen14=FirstK2CoefficientRecipes811.factorDenominator14 v N Y := by
  simp [aDen14,YmN,R2,H2,C,FirstK2CoefficientRecipes811.factorDenominator14,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,Int.cast_neg,Int.cast_one,mul_one,one_mul,neg_one_mul]
  all_goals ring

theorem a_fraction14 (v N Y X : K) : fraction v N Y X aNum14 aDen14=coefficient14 v N Y := by
  unfold fraction coefficient14
  rw [aNum_binding14,aDen_binding14,← FirstK2CoefficientRecipes811.denominator_binding14]

theorem index_binding (v N Y X : K) :
    fraction v N Y X indexNum indexDen=ThirdSourceIndex811.indexFactor v N Y := by
  simp [fraction,indexNum,indexDen,S,R2,I2,H2,eval,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Int.cast_neg,Int.cast_one,neg_one_mul]
  simp [ThirdSourceIndex811.indexFactor,mul_assoc,sub_eq_add_neg]

theorem leaf_binding (v N V1 V2 : K) :
    leaf v N (V2^2) (V1^2)=ChannelLocalRational811.leafKExpanded true v N V1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leaf,fraction,leafNum0,leafDen0,leafNum1,leafDen1,leafNum3,leafDen3,S,C,R1,R2,H1,H2,A1,A2,Q,eval,ChannelState811.upper,ChannelLocalRational811.leafKExpanded,mul_assoc] <;> ring

theorem node_first_binding (v N V1 V2 : K) :
    nodeFirst v N (V2^2) (V1^2)=ChannelLocalRational811.nodeKExpanded false v N V1 V2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nodeFirst,fraction,node1Num0,node1Den0,node1Num1,node1Den1,node1Num3,node1Den3,S,C,R1,R2,H1,H2,A1,A2,Q,eval,ChannelState811.upper,ChannelLocalRational811.nodeKExpanded,mul_assoc] <;> ring

theorem node_second_binding (v N V1 V2 : K) :
    nodeSecond v N (V2^2) (V1^2)=ChannelLocalRational811.nodeKExpanded false v N V2 V1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nodeSecond,fraction,node2Num0,node2Den0,node2Num1,node2Den1,node2Num3,node2Den3,S,C,R1,R2,H1,H2,A1,A2,Q,eval,ChannelState811.upper,ChannelLocalRational811.nodeKExpanded,mul_assoc] <;> ring

theorem model_R0C0T0 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C0T0.numerator R0C0T0.denominator=sourceRow v N Y X 0 0 := by
  unfold fraction
  simp only [R0C0T0.numerator,R0C0T0.denominator,eval]
  rw [← div_mul_div_comm]
  rfl

theorem term_R0C0T0 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 0=sourceRow v N Y X 0 0 := by
  exact (R0C0T0.fraction_binding v N Y X h).trans (model_R0C0T0 v N Y X h)

theorem model_R0C0T1 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C0T1.numerator R0C0T1.denominator=incidentDividedFlux v N X Y 0 0*firstMatrix v N Y X 0 0 := by
  unfold fraction
  simp only [R0C0T1.numerator,R0C0T1.denominator,eval]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] cNum0/eval ![v,N,Y,X] cDen0=incidentDividedFlux v N X Y 0 0 from c_fraction0 v N Y X h]
  rfl

theorem term_R0C0T1 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 1=incidentDividedFlux v N X Y 0 0*firstMatrix v N Y X 0 0 := by
  exact (R0C0T1.fraction_binding v N Y X h).trans (model_R0C0T1 v N Y X h)

theorem model_R0C0T5 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C0T5.numerator R0C0T5.denominator=incidentFlux v N X Y 0 0 := by
  simpa only [fraction,R0C0T5.numerator,R0C0T5.denominator,eval,Int.cast_one,mul_one] using b_fraction0 v N Y X h

theorem term_R0C0T5 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 5=incidentFlux v N X Y 0 0 := by
  exact (R0C0T5.fraction_binding v N Y X h).trans (model_R0C0T5 v N Y X h)

theorem model_R0C0T6 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C0T6.numerator R0C0T6.denominator=-(coefficientMatrix v N Y 0 0*basis13 v N X 0 0) := by
  unfold fraction
  simp only [R0C0T6.numerator,R0C0T6.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum0/eval ![v,N,Y,X] aDen0=coefficient0 v N Y from a_fraction0 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum0,shapeDen0,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C0T6 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 6=-(coefficientMatrix v N Y 0 0*basis13 v N X 0 0) := by
  exact (R0C0T6.fraction_binding v N Y X h).trans (model_R0C0T6 v N Y X h)

theorem model_R0C0T7 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C0T7.numerator R0C0T7.denominator=-(coefficientMatrix v N Y 0 1*basis13 v N X 1 0) := by
  unfold fraction
  simp only [R0C0T7.numerator,R0C0T7.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum1/eval ![v,N,Y,X] aDen1=coefficient1 v N Y from a_fraction1 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum1,shapeDen1,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C0T7 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 0 7=-(coefficientMatrix v N Y 0 1*basis13 v N X 1 0) := by
  exact (R0C0T7.fraction_binding v N Y X h).trans (model_R0C0T7 v N Y X h)

theorem model_R0C1T0 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C1T0.numerator R0C1T0.denominator=sourceRow v N Y X 0 1 := by
  unfold fraction
  simp only [R0C1T0.numerator,R0C1T0.denominator,eval]
  rw [← div_mul_div_comm]
  rfl

theorem term_R0C1T0 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 0=sourceRow v N Y X 0 1 := by
  exact (R0C1T0.fraction_binding v N Y X h).trans (model_R0C1T0 v N Y X h)

theorem model_R0C1T1 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C1T1.numerator R0C1T1.denominator=incidentDividedFlux v N X Y 0 0*firstMatrix v N Y X 0 1 := by
  unfold fraction
  simp only [R0C1T1.numerator,R0C1T1.denominator,eval]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] cNum0/eval ![v,N,Y,X] cDen0=incidentDividedFlux v N X Y 0 0 from c_fraction0 v N Y X h]
  rfl

theorem term_R0C1T1 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 1=incidentDividedFlux v N X Y 0 0*firstMatrix v N Y X 0 1 := by
  exact (R0C1T1.fraction_binding v N Y X h).trans (model_R0C1T1 v N Y X h)

theorem model_R0C1T2 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C1T2.numerator R0C1T2.denominator=incidentDividedFlux v N X Y 0 1*firstMatrix v N Y X 1 1 := by
  unfold fraction
  simp only [R0C1T2.numerator,R0C1T2.denominator,eval]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] cNum1/eval ![v,N,Y,X] cDen1=incidentDividedFlux v N X Y 0 1 from c_fraction1 v N Y X h]
  rfl

theorem term_R0C1T2 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 2=incidentDividedFlux v N X Y 0 1*firstMatrix v N Y X 1 1 := by
  exact (R0C1T2.fraction_binding v N Y X h).trans (model_R0C1T2 v N Y X h)

theorem model_R0C1T5 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C1T5.numerator R0C1T5.denominator=incidentFlux v N X Y 0 1 := by
  simpa only [fraction,R0C1T5.numerator,R0C1T5.denominator,eval,Int.cast_one,mul_one] using b_fraction1 v N Y X h

theorem term_R0C1T5 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 5=incidentFlux v N X Y 0 1 := by
  exact (R0C1T5.fraction_binding v N Y X h).trans (model_R0C1T5 v N Y X h)

theorem model_R0C1T8 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C1T8.numerator R0C1T8.denominator=-(coefficientMatrix v N Y 0 2*basis13 v N X 2 1) := by
  unfold fraction
  simp only [R0C1T8.numerator,R0C1T8.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum2/eval ![v,N,Y,X] aDen2=coefficient2 v N Y from a_fraction2 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum2,shapeDen2,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C1T8 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 8=-(coefficientMatrix v N Y 0 2*basis13 v N X 2 1) := by
  exact (R0C1T8.fraction_binding v N Y X h).trans (model_R0C1T8 v N Y X h)

theorem model_R0C1T10 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C1T10.numerator R0C1T10.denominator=-(coefficientMatrix v N Y 0 4*basis13 v N X 4 1) := by
  unfold fraction
  simp only [R0C1T10.numerator,R0C1T10.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum3/eval ![v,N,Y,X] aDen3=coefficient3 v N Y from a_fraction3 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum4,shapeDen4,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C1T10 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 1 10=-(coefficientMatrix v N Y 0 4*basis13 v N X 4 1) := by
  exact (R0C1T10.fraction_binding v N Y X h).trans (model_R0C1T10 v N Y X h)

theorem model_R0C2T1 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C2T1.numerator R0C2T1.denominator=incidentDividedFlux v N X Y 0 0*firstMatrix v N Y X 0 2 := by
  unfold fraction
  simp only [R0C2T1.numerator,R0C2T1.denominator,eval]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] cNum0/eval ![v,N,Y,X] cDen0=incidentDividedFlux v N X Y 0 0 from c_fraction0 v N Y X h]
  rfl

theorem term_R0C2T1 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 2 1=incidentDividedFlux v N X Y 0 0*firstMatrix v N Y X 0 2 := by
  exact (R0C2T1.fraction_binding v N Y X h).trans (model_R0C2T1 v N Y X h)

theorem model_R0C2T11 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C2T11.numerator R0C2T11.denominator=-(coefficientMatrix v N Y 0 5*basis13 v N X 5 2) := by
  unfold fraction
  simp only [R0C2T11.numerator,R0C2T11.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum4/eval ![v,N,Y,X] aDen4=coefficient4 v N Y from a_fraction4 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum5,shapeDen5,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C2T11 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 2 11=-(coefficientMatrix v N Y 0 5*basis13 v N X 5 2) := by
  exact (R0C2T11.fraction_binding v N Y X h).trans (model_R0C2T11 v N Y X h)

theorem model_R0C2T12 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C2T12.numerator R0C2T12.denominator=-(coefficientMatrix v N Y 0 6*basis13 v N X 6 2) := by
  unfold fraction
  simp only [R0C2T12.numerator,R0C2T12.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum5/eval ![v,N,Y,X] aDen5=coefficient5 v N Y from a_fraction5 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum6,shapeDen6,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C2T12 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 2 12=-(coefficientMatrix v N Y 0 6*basis13 v N X 6 2) := by
  exact (R0C2T12.fraction_binding v N Y X h).trans (model_R0C2T12 v N Y X h)

theorem model_R0C2T13 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C2T13.numerator R0C2T13.denominator=-(coefficientMatrix v N Y 0 7*basis13 v N X 7 2) := by
  unfold fraction
  simp only [R0C2T13.numerator,R0C2T13.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum6/eval ![v,N,Y,X] aDen6=coefficient6 v N Y from a_fraction6 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum7,shapeDen7,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C2T13 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 2 13=-(coefficientMatrix v N Y 0 7*basis13 v N X 7 2) := by
  exact (R0C2T13.fraction_binding v N Y X h).trans (model_R0C2T13 v N Y X h)

theorem model_R0C3T1 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C3T1.numerator R0C3T1.denominator=incidentDividedFlux v N X Y 0 0*firstMatrix v N Y X 0 3 := by
  unfold fraction
  simp only [R0C3T1.numerator,R0C3T1.denominator,eval]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] cNum0/eval ![v,N,Y,X] cDen0=incidentDividedFlux v N X Y 0 0 from c_fraction0 v N Y X h]
  rfl

theorem term_R0C3T1 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 1=incidentDividedFlux v N X Y 0 0*firstMatrix v N Y X 0 3 := by
  exact (R0C3T1.fraction_binding v N Y X h).trans (model_R0C3T1 v N Y X h)

theorem model_R0C3T2 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C3T2.numerator R0C3T2.denominator=incidentDividedFlux v N X Y 0 1*firstMatrix v N Y X 1 3 := by
  unfold fraction
  simp only [R0C3T2.numerator,R0C3T2.denominator,eval]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] cNum1/eval ![v,N,Y,X] cDen1=incidentDividedFlux v N X Y 0 1 from c_fraction1 v N Y X h]
  rfl

theorem term_R0C3T2 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 2=incidentDividedFlux v N X Y 0 1*firstMatrix v N Y X 1 3 := by
  exact (R0C3T2.fraction_binding v N Y X h).trans (model_R0C3T2 v N Y X h)

theorem model_R0C3T14 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C3T14.numerator R0C3T14.denominator=-(coefficientMatrix v N Y 0 8*basis13 v N X 8 3) := by
  unfold fraction
  simp only [R0C3T14.numerator,R0C3T14.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum7/eval ![v,N,Y,X] aDen7=coefficient7 v N Y from a_fraction7 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum8,shapeDen8,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C3T14 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 14=-(coefficientMatrix v N Y 0 8*basis13 v N X 8 3) := by
  exact (R0C3T14.fraction_binding v N Y X h).trans (model_R0C3T14 v N Y X h)

theorem model_R0C3T16 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C3T16.numerator R0C3T16.denominator=-(coefficientMatrix v N Y 0 10*basis13 v N X 10 3) := by
  unfold fraction
  simp only [R0C3T16.numerator,R0C3T16.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum8/eval ![v,N,Y,X] aDen8=coefficient8 v N Y from a_fraction8 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum10,shapeDen10,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C3T16 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 16=-(coefficientMatrix v N Y 0 10*basis13 v N X 10 3) := by
  exact (R0C3T16.fraction_binding v N Y X h).trans (model_R0C3T16 v N Y X h)

theorem model_R0C3T17 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R0C3T17.numerator R0C3T17.denominator=-(coefficientMatrix v N Y 0 11*basis13 v N X 11 3) := by
  unfold fraction
  simp only [R0C3T17.numerator,R0C3T17.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum9/eval ![v,N,Y,X] aDen9=coefficient9 v N Y from a_fraction9 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum11,shapeDen11,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R0C3T17 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 0 3 17=-(coefficientMatrix v N Y 0 11*basis13 v N X 11 3) := by
  exact (R0C3T17.fraction_binding v N Y X h).trans (model_R0C3T17 v N Y X h)

theorem model_R1C2T0 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C2T0.numerator R1C2T0.denominator=sourceRow v N Y X 1 2 := by
  unfold fraction
  simp only [R1C2T0.numerator,R1C2T0.denominator,eval]
  rw [← div_mul_div_comm]
  rfl

theorem term_R1C2T0 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 0=sourceRow v N Y X 1 2 := by
  exact (R1C2T0.fraction_binding v N Y X h).trans (model_R1C2T0 v N Y X h)

theorem model_R1C2T3 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C2T3.numerator R1C2T3.denominator=incidentDividedFlux v N X Y 1 2*firstMatrix v N Y X 2 2 := by
  unfold fraction
  simp only [R1C2T3.numerator,R1C2T3.denominator,eval]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] cNum0/eval ![v,N,Y,X] cDen0=incidentDividedFlux v N X Y 0 0 from c_fraction0 v N Y X h]
  rfl

theorem term_R1C2T3 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 3=incidentDividedFlux v N X Y 1 2*firstMatrix v N Y X 2 2 := by
  exact (R1C2T3.fraction_binding v N Y X h).trans (model_R1C2T3 v N Y X h)

theorem model_R1C2T5 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C2T5.numerator R1C2T5.denominator=incidentFlux v N X Y 1 2 := by
  simpa [fraction,R1C2T5.numerator,R1C2T5.denominator,eval,Int.cast_one,mul_one,incidentFlux] using b_fraction0 v N Y X h

theorem term_R1C2T5 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 5=incidentFlux v N X Y 1 2 := by
  exact (R1C2T5.fraction_binding v N Y X h).trans (model_R1C2T5 v N Y X h)

theorem model_R1C2T11 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C2T11.numerator R1C2T11.denominator=-(coefficientMatrix v N Y 1 5*basis13 v N X 5 2) := by
  unfold fraction
  simp only [R1C2T11.numerator,R1C2T11.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum10/eval ![v,N,Y,X] aDen10=coefficient10 v N Y from a_fraction10 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum5,shapeDen5,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R1C2T11 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 11=-(coefficientMatrix v N Y 1 5*basis13 v N X 5 2) := by
  exact (R1C2T11.fraction_binding v N Y X h).trans (model_R1C2T11 v N Y X h)

theorem model_R1C2T13 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C2T13.numerator R1C2T13.denominator=-(coefficientMatrix v N Y 1 7*basis13 v N X 7 2) := by
  unfold fraction
  simp only [R1C2T13.numerator,R1C2T13.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum11/eval ![v,N,Y,X] aDen11=coefficient11 v N Y from a_fraction11 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum7,shapeDen7,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R1C2T13 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 2 13=-(coefficientMatrix v N Y 1 7*basis13 v N X 7 2) := by
  exact (R1C2T13.fraction_binding v N Y X h).trans (model_R1C2T13 v N Y X h)

theorem model_R1C3T0 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C3T0.numerator R1C3T0.denominator=sourceRow v N Y X 1 3 := by
  unfold fraction
  simp only [R1C3T0.numerator,R1C3T0.denominator,eval]
  rw [← div_mul_div_comm]
  rfl

theorem term_R1C3T0 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 0=sourceRow v N Y X 1 3 := by
  exact (R1C3T0.fraction_binding v N Y X h).trans (model_R1C3T0 v N Y X h)

theorem model_R1C3T3 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C3T3.numerator R1C3T3.denominator=incidentDividedFlux v N X Y 1 2*firstMatrix v N Y X 2 3 := by
  unfold fraction
  simp only [R1C3T3.numerator,R1C3T3.denominator,eval]
  rw [← div_mul_div_comm,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] cNum0/eval ![v,N,Y,X] cDen0=incidentDividedFlux v N X Y 0 0 from c_fraction0 v N Y X h]
  rfl

theorem term_R1C3T3 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 3=incidentDividedFlux v N X Y 1 2*firstMatrix v N Y X 2 3 := by
  exact (R1C3T3.fraction_binding v N Y X h).trans (model_R1C3T3 v N Y X h)

theorem model_R1C3T14 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C3T14.numerator R1C3T14.denominator=-(coefficientMatrix v N Y 1 8*basis13 v N X 8 3) := by
  unfold fraction
  simp only [R1C3T14.numerator,R1C3T14.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum12/eval ![v,N,Y,X] aDen12=coefficient12 v N Y from a_fraction12 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum8,shapeDen8,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R1C3T14 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 14=-(coefficientMatrix v N Y 1 8*basis13 v N X 8 3) := by
  exact (R1C3T14.fraction_binding v N Y X h).trans (model_R1C3T14 v N Y X h)

theorem model_R1C3T17 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C3T17.numerator R1C3T17.denominator=-(coefficientMatrix v N Y 1 11*basis13 v N X 11 3) := by
  unfold fraction
  simp only [R1C3T17.numerator,R1C3T17.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum13/eval ![v,N,Y,X] aDen13=coefficient13 v N Y from a_fraction13 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum11,shapeDen11,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R1C3T17 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 17=-(coefficientMatrix v N Y 1 11*basis13 v N X 11 3) := by
  exact (R1C3T17.fraction_binding v N Y X h).trans (model_R1C3T17 v N Y X h)

theorem model_R1C3T18 (v N Y X : K) (h : Regular v N Y X) :
    fraction v N Y X R1C3T18.numerator R1C3T18.denominator=-(coefficientMatrix v N Y 1 12*basis13 v N X 12 3) := by
  unfold fraction
  simp only [R1C3T18.numerator,R1C3T18.denominator,eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,← div_mul_div_comm]
  rw [show eval ![v,N,Y,X] aNum14/eval ![v,N,Y,X] aDen14=coefficient14 v N Y from a_fraction14 v N Y X]
  simp [coefficientMatrix,basis13,shape13,Boundary13State811.incident,shapeNum12,shapeDen12,H1,R1,eval,mul_assoc,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]

theorem term_R1C3T18 (v N Y X : K) (h : Regular v N Y X) :
    originalTerm v N Y X 1 3 18=-(coefficientMatrix v N Y 1 12*basis13 v N X 12 3) := by
  exact (R1C3T18.fraction_binding v N Y X h).trans (model_R1C3T18 v N Y X h)

theorem original_local_row (v N Y X : K) (h : Regular v N Y X) (r : Fin 2) (c : Fin 4) :
    sourceRow v N Y X r c=
      (∑ i : Fin 13, coefficientMatrix v N Y r i*basis13 v N X i c) +
        ((-incidentDividedFlux v N X Y r) ᵥ* firstMatrix v N Y X - incidentFlux v N X Y r) c := by
  fin_cases r <;> fin_cases c
  · have hs := original_scalar_sum v N Y X h 0 0
    change sourceRow v N Y X 0 0=
      (∑ i : Fin 13, coefficientMatrix v N Y 0 i*basis13 v N X i 0)+
      ((-incidentDividedFlux v N X Y 0) ᵥ* firstMatrix v N Y X-incidentFlux v N X Y 0) 0
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hs
    change originalTerm v N Y X 0 0 0+(originalTerm v N Y X 0 0 1+(originalTerm v N Y X 0 0 2+(originalTerm v N Y X 0 0 3+(originalTerm v N Y X 0 0 4+(originalTerm v N Y X 0 0 5+(originalTerm v N Y X 0 0 6+(originalTerm v N Y X 0 0 7+(originalTerm v N Y X 0 0 8+(originalTerm v N Y X 0 0 9+(originalTerm v N Y X 0 0 10+(originalTerm v N Y X 0 0 11+(originalTerm v N Y X 0 0 12+(originalTerm v N Y X 0 0 13+(originalTerm v N Y X 0 0 14+(originalTerm v N Y X 0 0 15+(originalTerm v N Y X 0 0 16+(originalTerm v N Y X 0 0 17+(originalTerm v N Y X 0 0 18))))))))))))))))))=0 at hs
    rw [term_R0C0T0 v N Y X h] at hs
    rw [term_R0C0T1 v N Y X h] at hs
    rw [term_R0C0T5 v N Y X h] at hs
    rw [term_R0C0T6 v N Y X h] at hs
    rw [term_R0C0T7 v N Y X h] at hs
    simp only [originalTerm,originalNumerator,FULLINCIDENT_K2_0_C0.originalNumeratorCircuits,FULLINCIDENT_K2_0_C0.p3,eval,Int.cast_zero,zero_div,zero_add,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] at hs
    simp [sourceRow,coefficientMatrix,basis13,Boundary13State811.incident,incidentDividedFlux,incidentFlux,firstMatrix,leaf,nodeFirst,ChannelState811.upper,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg] at hs ⊢
    have hz : eval (![v,N,Y,X] : Fin 4 → K) (Expr.int 0)=0 := by norm_num [eval]
    simp only [hz,zero_div,zero_add,add_zero] at hs
    linear_combination hs
  · have hs := original_scalar_sum v N Y X h 0 1
    change sourceRow v N Y X 0 1=
      (∑ i : Fin 13, coefficientMatrix v N Y 0 i*basis13 v N X i 1)+
      ((-incidentDividedFlux v N X Y 0) ᵥ* firstMatrix v N Y X-incidentFlux v N X Y 0) 1
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hs
    change originalTerm v N Y X 0 1 0+(originalTerm v N Y X 0 1 1+(originalTerm v N Y X 0 1 2+(originalTerm v N Y X 0 1 3+(originalTerm v N Y X 0 1 4+(originalTerm v N Y X 0 1 5+(originalTerm v N Y X 0 1 6+(originalTerm v N Y X 0 1 7+(originalTerm v N Y X 0 1 8+(originalTerm v N Y X 0 1 9+(originalTerm v N Y X 0 1 10+(originalTerm v N Y X 0 1 11+(originalTerm v N Y X 0 1 12+(originalTerm v N Y X 0 1 13+(originalTerm v N Y X 0 1 14+(originalTerm v N Y X 0 1 15+(originalTerm v N Y X 0 1 16+(originalTerm v N Y X 0 1 17+(originalTerm v N Y X 0 1 18))))))))))))))))))=0 at hs
    rw [term_R0C1T0 v N Y X h] at hs
    rw [term_R0C1T1 v N Y X h] at hs
    rw [term_R0C1T2 v N Y X h] at hs
    rw [term_R0C1T5 v N Y X h] at hs
    rw [term_R0C1T8 v N Y X h] at hs
    rw [term_R0C1T10 v N Y X h] at hs
    simp only [originalTerm,originalNumerator,FULLINCIDENT_K2_0_C1.originalNumeratorCircuits,FULLINCIDENT_K2_0_C1.p4,eval,Int.cast_zero,zero_div,zero_add,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] at hs
    simp [sourceRow,coefficientMatrix,basis13,Boundary13State811.incident,incidentDividedFlux,incidentFlux,firstMatrix,leaf,nodeFirst,ChannelState811.upper,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg] at hs ⊢
    have hz : eval (![v,N,Y,X] : Fin 4 → K) (Expr.int 0)=0 := by norm_num [eval]
    simp only [hz,zero_div,zero_add,add_zero] at hs
    linear_combination hs
  · have hs := original_scalar_sum v N Y X h 0 2
    change sourceRow v N Y X 0 2=
      (∑ i : Fin 13, coefficientMatrix v N Y 0 i*basis13 v N X i 2)+
      ((-incidentDividedFlux v N X Y 0) ᵥ* firstMatrix v N Y X-incidentFlux v N X Y 0) 2
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hs
    change originalTerm v N Y X 0 2 0+(originalTerm v N Y X 0 2 1+(originalTerm v N Y X 0 2 2+(originalTerm v N Y X 0 2 3+(originalTerm v N Y X 0 2 4+(originalTerm v N Y X 0 2 5+(originalTerm v N Y X 0 2 6+(originalTerm v N Y X 0 2 7+(originalTerm v N Y X 0 2 8+(originalTerm v N Y X 0 2 9+(originalTerm v N Y X 0 2 10+(originalTerm v N Y X 0 2 11+(originalTerm v N Y X 0 2 12+(originalTerm v N Y X 0 2 13+(originalTerm v N Y X 0 2 14+(originalTerm v N Y X 0 2 15+(originalTerm v N Y X 0 2 16+(originalTerm v N Y X 0 2 17+(originalTerm v N Y X 0 2 18))))))))))))))))))=0 at hs
    rw [term_R0C2T1 v N Y X h] at hs
    rw [term_R0C2T11 v N Y X h] at hs
    rw [term_R0C2T12 v N Y X h] at hs
    rw [term_R0C2T13 v N Y X h] at hs
    simp only [originalTerm,originalNumerator,FULLINCIDENT_K2_0_C2.originalNumeratorCircuits,FULLINCIDENT_K2_0_C2.p1,eval,Int.cast_zero,zero_div,zero_add,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] at hs
    simp [sourceRow,coefficientMatrix,basis13,Boundary13State811.incident,incidentDividedFlux,incidentFlux,firstMatrix,leaf,nodeFirst,ChannelState811.upper,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg] at hs ⊢
    have hz : eval (![v,N,Y,X] : Fin 4 → K) (Expr.int 0)=0 := by norm_num [eval]
    simp only [hz,zero_div,zero_add,add_zero] at hs
    linear_combination hs
  · have hs := original_scalar_sum v N Y X h 0 3
    change sourceRow v N Y X 0 3=
      (∑ i : Fin 13, coefficientMatrix v N Y 0 i*basis13 v N X i 3)+
      ((-incidentDividedFlux v N X Y 0) ᵥ* firstMatrix v N Y X-incidentFlux v N X Y 0) 3
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hs
    change originalTerm v N Y X 0 3 0+(originalTerm v N Y X 0 3 1+(originalTerm v N Y X 0 3 2+(originalTerm v N Y X 0 3 3+(originalTerm v N Y X 0 3 4+(originalTerm v N Y X 0 3 5+(originalTerm v N Y X 0 3 6+(originalTerm v N Y X 0 3 7+(originalTerm v N Y X 0 3 8+(originalTerm v N Y X 0 3 9+(originalTerm v N Y X 0 3 10+(originalTerm v N Y X 0 3 11+(originalTerm v N Y X 0 3 12+(originalTerm v N Y X 0 3 13+(originalTerm v N Y X 0 3 14+(originalTerm v N Y X 0 3 15+(originalTerm v N Y X 0 3 16+(originalTerm v N Y X 0 3 17+(originalTerm v N Y X 0 3 18))))))))))))))))))=0 at hs
    rw [term_R0C3T1 v N Y X h] at hs
    rw [term_R0C3T2 v N Y X h] at hs
    rw [term_R0C3T14 v N Y X h] at hs
    rw [term_R0C3T16 v N Y X h] at hs
    rw [term_R0C3T17 v N Y X h] at hs
    simp only [originalTerm,originalNumerator,FULLINCIDENT_K2_0_C3.originalNumeratorCircuits,FULLINCIDENT_K2_0_C3.p1,eval,Int.cast_zero,zero_div,zero_add,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] at hs
    simp [sourceRow,coefficientMatrix,basis13,Boundary13State811.incident,incidentDividedFlux,incidentFlux,firstMatrix,leaf,nodeFirst,ChannelState811.upper,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg] at hs ⊢
    have hz : eval (![v,N,Y,X] : Fin 4 → K) (Expr.int 0)=0 := by norm_num [eval]
    simp only [hz,zero_div,zero_add,add_zero] at hs
    linear_combination hs
  · simp [sourceRow,coefficientMatrix,basis13,Boundary13State811.incident,incidentDividedFlux,incidentFlux,firstMatrix,leaf,nodeFirst,ChannelState811.upper,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]
  · simp [sourceRow,coefficientMatrix,basis13,Boundary13State811.incident,incidentDividedFlux,incidentFlux,firstMatrix,leaf,nodeFirst,ChannelState811.upper,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg]
  · have hs := original_scalar_sum v N Y X h 1 2
    change sourceRow v N Y X 1 2=
      (∑ i : Fin 13, coefficientMatrix v N Y 1 i*basis13 v N X i 2)+
      ((-incidentDividedFlux v N X Y 1) ᵥ* firstMatrix v N Y X-incidentFlux v N X Y 1) 2
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hs
    change originalTerm v N Y X 1 2 0+(originalTerm v N Y X 1 2 1+(originalTerm v N Y X 1 2 2+(originalTerm v N Y X 1 2 3+(originalTerm v N Y X 1 2 4+(originalTerm v N Y X 1 2 5+(originalTerm v N Y X 1 2 6+(originalTerm v N Y X 1 2 7+(originalTerm v N Y X 1 2 8+(originalTerm v N Y X 1 2 9+(originalTerm v N Y X 1 2 10+(originalTerm v N Y X 1 2 11+(originalTerm v N Y X 1 2 12+(originalTerm v N Y X 1 2 13+(originalTerm v N Y X 1 2 14+(originalTerm v N Y X 1 2 15+(originalTerm v N Y X 1 2 16+(originalTerm v N Y X 1 2 17+(originalTerm v N Y X 1 2 18))))))))))))))))))=0 at hs
    rw [term_R1C2T0 v N Y X h] at hs
    rw [term_R1C2T3 v N Y X h] at hs
    rw [term_R1C2T5 v N Y X h] at hs
    rw [term_R1C2T11 v N Y X h] at hs
    rw [term_R1C2T13 v N Y X h] at hs
    simp only [originalTerm,originalNumerator,FULLINCIDENT_K2_5_C2.originalNumeratorCircuits,FULLINCIDENT_K2_5_C2.p2,eval,Int.cast_zero,zero_div,zero_add,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] at hs
    simp [sourceRow,coefficientMatrix,basis13,Boundary13State811.incident,incidentDividedFlux,incidentFlux,firstMatrix,leaf,nodeFirst,ChannelState811.upper,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg] at hs ⊢
    have hz : eval (![v,N,Y,X] : Fin 4 → K) (Expr.int 0)=0 := by norm_num [eval]
    simp only [hz,zero_div,zero_add,add_zero] at hs
    linear_combination hs
  · have hs := original_scalar_sum v N Y X h 1 3
    change sourceRow v N Y X 1 3=
      (∑ i : Fin 13, coefficientMatrix v N Y 1 i*basis13 v N X i 3)+
      ((-incidentDividedFlux v N X Y 1) ᵥ* firstMatrix v N Y X-incidentFlux v N X Y 1) 3
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hs
    change originalTerm v N Y X 1 3 0+(originalTerm v N Y X 1 3 1+(originalTerm v N Y X 1 3 2+(originalTerm v N Y X 1 3 3+(originalTerm v N Y X 1 3 4+(originalTerm v N Y X 1 3 5+(originalTerm v N Y X 1 3 6+(originalTerm v N Y X 1 3 7+(originalTerm v N Y X 1 3 8+(originalTerm v N Y X 1 3 9+(originalTerm v N Y X 1 3 10+(originalTerm v N Y X 1 3 11+(originalTerm v N Y X 1 3 12+(originalTerm v N Y X 1 3 13+(originalTerm v N Y X 1 3 14+(originalTerm v N Y X 1 3 15+(originalTerm v N Y X 1 3 16+(originalTerm v N Y X 1 3 17+(originalTerm v N Y X 1 3 18))))))))))))))))))=0 at hs
    rw [term_R1C3T0 v N Y X h] at hs
    rw [term_R1C3T3 v N Y X h] at hs
    rw [term_R1C3T14 v N Y X h] at hs
    rw [term_R1C3T17 v N Y X h] at hs
    rw [term_R1C3T18 v N Y X h] at hs
    simp only [originalTerm,originalNumerator,FULLINCIDENT_K2_5_C3.originalNumeratorCircuits,FULLINCIDENT_K2_5_C3.p2,eval,Int.cast_zero,zero_div,zero_add,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] at hs
    simp [sourceRow,coefficientMatrix,basis13,Boundary13State811.incident,incidentDividedFlux,incidentFlux,firstMatrix,leaf,nodeFirst,ChannelState811.upper,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat,sub_eq_add_neg] at hs ⊢
    have hz : eval (![v,N,Y,X] : Fin 4 → K) (Expr.int 0)=0 := by norm_num [eval]
    simp only [hz,zero_div,zero_add,add_zero] at hs
    linear_combination hs
#print axioms flux_regular
#print axioms index_binding
#print axioms leaf_binding
#print axioms node_first_binding
#print axioms node_second_binding
#print axioms original_local_row
end
end JonesRec.Holonomic.FirstK2IncidentModel811
