import JonesRec.Holonomic.SecondSourceTwoPrimitiveChild811

/-! Canonical second-axis scalar cancellation. The interior pole is canceled
before endpoint substitution, retaining the original strict matrix identity. -/
namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
open FirstK2CoefficientRecipes811 SecondSourceTwoPrimitive811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def reducedDenominator0 (v N Y : K) : K := (1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
def weightedCoefficient0 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator0 v N Y/reducedDenominator0 v N Y,
    -numerator0 v N Y/(v^2*Y*N^2*reducedDenominator0 v N Y)] kind
theorem weighted_binding0 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient0 kind v N Y=primitive kind v N (v^2*Y)*coefficient0 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator0 v N Y ≠ 0 := by
    unfold reducedDenominator0
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator0 v N Y=(Y-N^2)*reducedDenominator0 v N Y := by
    rw [denominator_binding0]
    unfold factorDenominator0 reducedDenominator0
    ring
  fin_cases kind <;> simp [weightedCoefficient0,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient0,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator1 (v N Y : K) : K := (1 : K)*v^3*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
def weightedCoefficient1 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator1 v N Y/reducedDenominator1 v N Y,
    -numerator1 v N Y/(v^2*Y*N^2*reducedDenominator1 v N Y)] kind
theorem weighted_binding1 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient1 kind v N Y=primitive kind v N (v^2*Y)*coefficient1 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator1 v N Y ≠ 0 := by
    unfold reducedDenominator1
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator1 v N Y=(Y-N^2)*reducedDenominator1 v N Y := by
    rw [denominator_binding1]
    unfold factorDenominator1 reducedDenominator1
    ring
  fin_cases kind <;> simp [weightedCoefficient1,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient1,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator2 (v N Y : K) : K := (-1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
def weightedCoefficient2 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator2 v N Y/reducedDenominator2 v N Y,
    -numerator2 v N Y/(v^2*Y*N^2*reducedDenominator2 v N Y)] kind
theorem weighted_binding2 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient2 kind v N Y=primitive kind v N (v^2*Y)*coefficient2 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator2 v N Y ≠ 0 := by
    unfold reducedDenominator2
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator2 v N Y=(Y-N^2)*reducedDenominator2 v N Y := by
    rw [denominator_binding2]
    unfold factorDenominator2 reducedDenominator2
    ring
  fin_cases kind <;> simp [weightedCoefficient2,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient2,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator3 (v N Y : K) : K := (1 : K)*v^3*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
def weightedCoefficient3 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator3 v N Y/reducedDenominator3 v N Y,
    -numerator3 v N Y/(v^2*Y*N^2*reducedDenominator3 v N Y)] kind
theorem weighted_binding3 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient3 kind v N Y=primitive kind v N (v^2*Y)*coefficient3 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator3 v N Y ≠ 0 := by
    unfold reducedDenominator3
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator3 v N Y=(Y-N^2)*reducedDenominator3 v N Y := by
    rw [denominator_binding3]
    unfold factorDenominator3 reducedDenominator3
    ring
  fin_cases kind <;> simp [weightedCoefficient3,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient3,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator4 (v N Y : K) : K := (1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
def weightedCoefficient4 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator4 v N Y/reducedDenominator4 v N Y,
    -numerator4 v N Y/(v^2*Y*N^2*reducedDenominator4 v N Y)] kind
theorem weighted_binding4 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient4 kind v N Y=primitive kind v N (v^2*Y)*coefficient4 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator4 v N Y ≠ 0 := by
    unfold reducedDenominator4
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator4 v N Y=(Y-N^2)*reducedDenominator4 v N Y := by
    rw [denominator_binding4]
    unfold factorDenominator4 reducedDenominator4
    ring
  fin_cases kind <;> simp [weightedCoefficient4,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient4,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator5 (v N Y : K) : K := (1 : K)*v^3*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
def weightedCoefficient5 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator5 v N Y/reducedDenominator5 v N Y,
    -numerator5 v N Y/(v^2*Y*N^2*reducedDenominator5 v N Y)] kind
theorem weighted_binding5 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient5 kind v N Y=primitive kind v N (v^2*Y)*coefficient5 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator5 v N Y ≠ 0 := by
    unfold reducedDenominator5
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator5 v N Y=(Y-N^2)*reducedDenominator5 v N Y := by
    rw [denominator_binding5]
    unfold factorDenominator5 reducedDenominator5
    ring
  fin_cases kind <;> simp [weightedCoefficient5,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient5,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator6 (v N Y : K) : K := (-1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
def weightedCoefficient6 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator6 v N Y/reducedDenominator6 v N Y,
    -numerator6 v N Y/(v^2*Y*N^2*reducedDenominator6 v N Y)] kind
theorem weighted_binding6 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient6 kind v N Y=primitive kind v N (v^2*Y)*coefficient6 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator6 v N Y ≠ 0 := by
    unfold reducedDenominator6
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator6 v N Y=(Y-N^2)*reducedDenominator6 v N Y := by
    rw [denominator_binding6]
    unfold factorDenominator6 reducedDenominator6
    ring
  fin_cases kind <;> simp [weightedCoefficient6,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient6,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator7 (v N Y : K) : K := (1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^2*(v^4*N^2*Y-1)
def weightedCoefficient7 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator7 v N Y/reducedDenominator7 v N Y,
    -numerator7 v N Y/(v^2*Y*N^2*reducedDenominator7 v N Y)] kind
theorem weighted_binding7 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient7 kind v N Y=primitive kind v N (v^2*Y)*coefficient7 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator7 v N Y ≠ 0 := by
    unfold reducedDenominator7
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator7 v N Y=(Y-N^2)*reducedDenominator7 v N Y := by
    rw [denominator_binding7]
    unfold factorDenominator7 reducedDenominator7
    ring
  fin_cases kind <;> simp [weightedCoefficient7,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient7,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator8 (v N Y : K) : K := (-1 : K)*v^3*N^2*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
def weightedCoefficient8 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator8 v N Y/reducedDenominator8 v N Y,
    -numerator8 v N Y/(v^2*Y*N^2*reducedDenominator8 v N Y)] kind
theorem weighted_binding8 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient8 kind v N Y=primitive kind v N (v^2*Y)*coefficient8 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator8 v N Y ≠ 0 := by
    unfold reducedDenominator8
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator8 v N Y=(Y-N^2)*reducedDenominator8 v N Y := by
    rw [denominator_binding8]
    unfold factorDenominator8 reducedDenominator8
    ring
  fin_cases kind <;> simp [weightedCoefficient8,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient8,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator9 (v N Y : K) : K := (-1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^2*(v^4*N^2*Y-1)
def weightedCoefficient9 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator9 v N Y/reducedDenominator9 v N Y,
    -numerator9 v N Y/(v^2*Y*N^2*reducedDenominator9 v N Y)] kind
theorem weighted_binding9 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient9 kind v N Y=primitive kind v N (v^2*Y)*coefficient9 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator9 v N Y ≠ 0 := by
    unfold reducedDenominator9
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator9 v N Y=(Y-N^2)*reducedDenominator9 v N Y := by
    rw [denominator_binding9]
    unfold factorDenominator9 reducedDenominator9
    ring
  fin_cases kind <;> simp [weightedCoefficient9,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient9,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator10 (v N Y : K) : K := (1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
def weightedCoefficient10 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator10 v N Y/reducedDenominator10 v N Y,
    -numerator10 v N Y/(v^2*Y*N^2*reducedDenominator10 v N Y)] kind
theorem weighted_binding10 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient10 kind v N Y=primitive kind v N (v^2*Y)*coefficient10 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator10 v N Y ≠ 0 := by
    unfold reducedDenominator10
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator10 v N Y=(Y-N^2)*reducedDenominator10 v N Y := by
    rw [denominator_binding10]
    unfold factorDenominator10 reducedDenominator10
    ring
  fin_cases kind <;> simp [weightedCoefficient10,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient10,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator11 (v N Y : K) : K := (-1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
def weightedCoefficient11 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator11 v N Y/reducedDenominator11 v N Y,
    -numerator11 v N Y/(v^2*Y*N^2*reducedDenominator11 v N Y)] kind
theorem weighted_binding11 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient11 kind v N Y=primitive kind v N (v^2*Y)*coefficient11 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator11 v N Y ≠ 0 := by
    unfold reducedDenominator11
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator11 v N Y=(Y-N^2)*reducedDenominator11 v N Y := by
    rw [denominator_binding11]
    unfold factorDenominator11 reducedDenominator11
    ring
  fin_cases kind <;> simp [weightedCoefficient11,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient11,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator12 (v N Y : K) : K := (1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
def weightedCoefficient12 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator12 v N Y/reducedDenominator12 v N Y,
    -numerator12 v N Y/(v^2*Y*N^2*reducedDenominator12 v N Y)] kind
theorem weighted_binding12 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient12 kind v N Y=primitive kind v N (v^2*Y)*coefficient12 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator12 v N Y ≠ 0 := by
    unfold reducedDenominator12
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator12 v N Y=(Y-N^2)*reducedDenominator12 v N Y := by
    rw [denominator_binding12]
    unfold factorDenominator12 reducedDenominator12
    ring
  fin_cases kind <;> simp [weightedCoefficient12,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient12,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator13 (v N Y : K) : K := (1 : K)*v^0*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
def weightedCoefficient13 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator13 v N Y/reducedDenominator13 v N Y,
    -numerator13 v N Y/(v^2*Y*N^2*reducedDenominator13 v N Y)] kind
theorem weighted_binding13 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient13 kind v N Y=primitive kind v N (v^2*Y)*coefficient13 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator13 v N Y ≠ 0 := by
    unfold reducedDenominator13
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator13 v N Y=(Y-N^2)*reducedDenominator13 v N Y := by
    rw [denominator_binding13]
    unfold factorDenominator13 reducedDenominator13
    ring
  fin_cases kind <;> simp [weightedCoefficient13,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient13,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def reducedDenominator14 (v N Y : K) : K := (-1 : K)*v^1*N^0*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
def weightedCoefficient14 (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*numerator14 v N Y/reducedDenominator14 v N Y,
    -numerator14 v N Y/(v^2*Y*N^2*reducedDenominator14 v N Y)] kind
theorem weighted_binding14 (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedCoefficient14 kind v N Y=primitive kind v N (v^2*Y)*coefficient14 v N Y := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  have hd : reducedDenominator14 v N Y ≠ 0 := by
    unfold reducedDenominator14
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) |
      exact h.v_ne | exact h.N_ne | exact h.self | exact h.mixed | exact h.color3
  have he : denominator14 v N Y=(Y-N^2)*reducedDenominator14 v N Y := by
    rw [denominator_binding14]
    unfold factorDenominator14 reducedDenominator14
    ring
  fin_cases kind <;> simp [weightedCoefficient14,primitive,Matrix.cons_val_zero,Matrix.cons_val_succ,coefficient14,he]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,hi,hd]
  all_goals ring

def weightedIndex (kind : Fin 2) (v N Y : K) : K :=
  ![v^2*N^2*Y^2*(v^2-1)^4/((v^2*Y-1)^2*(v^4*N^2*Y-1)),
    -Y*(v^2-1)^4/(v^2*(v^2*Y-1)^2*(v^4*N^2*Y-1))] kind

theorem weighted_index_binding (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    weightedIndex kind v N Y=primitive kind v N (v^2*Y)*ThirdSourceIndex811.indexFactor v N Y := by
  fin_cases kind <;> simp [weightedIndex,primitive,ThirdSourceIndex811.indexFactor]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.interior,h.self,h.mixed]
  all_goals ring

#print axioms weighted_binding0
#print axioms weighted_binding14
#print axioms weighted_index_binding
end
end JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811
