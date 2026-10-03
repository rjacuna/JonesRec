import JonesRec.Holonomic.FirstK2FluxBinding811

/-! Exact original coefficient13 rows0/5 before actual source elimination.
Only the first-independent original numerator/denominator pairs are used;
all zero coordinates and the original incident selectors are literal. -/
namespace JonesRec.Holonomic.FirstK2CoefficientRecipes811
open FirstK2FluxBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def selectedOriginalIncident : Fin 2 → Fin 13 := ![0,5]
def selectedVolumeIncident : Fin 2 → Fin 10 := ![0,4]

def numerator0 (v N Y : K) : K :=
  ((((v*Y^3 : K)+(-1*v*N^2*Y : K))+((-2*v^3*Y^3 : K)+(2*v^3*N^2*Y : K)))+(((v^5*Y^3 : K)+(-1*v^5*N^2*Y : K))+((v^5*N^4*Y^2 : K)+((-2*v^7*N^4*Y^2 : K)+(v^9*N^4*Y^2 : K)))))
def denominator0 (v N Y : K) : K :=
  ((((-1*Y : K)+(N^2 : K))+((2*v^2*Y^2 : K)+((-2*v^2*N^2*Y : K)+(-1*v^4*Y^3 : K))))+(((2*v^4*N^2*Y^2 : K)+((-1*v^4*N^4*Y : K)+(-2*v^6*N^2*Y^3 : K)))+((2*v^6*N^4*Y^2 : K)+((v^8*N^2*Y^4 : K)+(-1*v^8*N^4*Y^3 : K)))))
def factorDenominator0 (v N Y : K) : K :=
  (1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
theorem denominator_binding0 (v N Y : K) : denominator0 v N Y=factorDenominator0 v N Y := by
  unfold denominator0 factorDenominator0
  ring
theorem denominator_ne0 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator0 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding0]
  unfold factorDenominator0
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient0 (v N Y : K) : K := numerator0 v N Y/denominator0 v N Y

def numerator1 (v N Y : K) : K :=
  (((Y^3 : K)+((-2*v^2*Y^3 : K)+(-1*v^2*N^2*Y^2 : K)))+((v^4*Y^3 : K)+((2*v^4*N^2*Y^2 : K)+(-1*v^6*N^2*Y^2 : K))))
def denominator1 (v N Y : K) : K :=
  ((((-1*v^3*N^2*Y : K)+(v^3*N^4 : K))+((2*v^5*N^2*Y^2 : K)+((-2*v^5*N^4*Y : K)+(-1*v^7*N^2*Y^3 : K))))+(((2*v^7*N^4*Y^2 : K)+((-1*v^7*N^6*Y : K)+(-2*v^9*N^4*Y^3 : K)))+((2*v^9*N^6*Y^2 : K)+((v^11*N^4*Y^4 : K)+(-1*v^11*N^6*Y^3 : K)))))
def factorDenominator1 (v N Y : K) : K :=
  (1 : K)*v^3*N^2*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
theorem denominator_binding1 (v N Y : K) : denominator1 v N Y=factorDenominator1 v N Y := by
  unfold denominator1 factorDenominator1
  ring
theorem denominator_ne1 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator1 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding1]
  unfold factorDenominator1
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient1 (v N Y : K) : K := numerator1 v N Y/denominator1 v N Y

def numerator2 (v N Y : K) : K :=
  (((v*Y^3 : K)+((-2*v^3*Y^3 : K)+(-1*v^3*N^2*Y^2 : K)))+((v^5*Y^3 : K)+((2*v^5*N^2*Y^2 : K)+(-1*v^7*N^2*Y^2 : K))))
def denominator2 (v N Y : K) : K :=
  (((((-1*Y : K)+(N^2 : K))+((2*v^2*Y^2 : K)+((-2*v^2*N^2*Y : K)+(-1*v^4*Y^3 : K))))+(((2*v^4*N^2*Y^2 : K)+((-1*v^4*N^4*Y : K)+(-2*v^6*N^2*Y^3 : K)))+((v^6*N^4*Y : K)+((2*v^6*N^4*Y^2 : K)+(-1*v^6*N^6 : K)))))+((((v^8*N^2*Y^4 : K)+(-2*v^8*N^4*Y^2 : K))+((-1*v^8*N^4*Y^3 : K)+((2*v^8*N^6*Y : K)+(v^10*N^4*Y^3 : K))))+(((-2*v^10*N^6*Y^2 : K)+((v^10*N^8*Y : K)+(2*v^12*N^6*Y^3 : K)))+((-2*v^12*N^8*Y^2 : K)+((-1*v^14*N^6*Y^4 : K)+(v^14*N^8*Y^3 : K))))))
def factorDenominator2 (v N Y : K) : K :=
  (-1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
theorem denominator_binding2 (v N Y : K) : denominator2 v N Y=factorDenominator2 v N Y := by
  unfold denominator2 factorDenominator2
  ring
theorem denominator_ne2 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator2 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding2]
  unfold factorDenominator2
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient2 (v N Y : K) : K := numerator2 v N Y/denominator2 v N Y

def numerator3 (v N Y : K) : K :=
  (((Y^3 : K)+((-2*v^2*Y^3 : K)+(-1*v^2*N^2*Y^2 : K)))+((v^4*Y^3 : K)+((2*v^4*N^2*Y^2 : K)+(-1*v^6*N^2*Y^2 : K))))
def denominator3 (v N Y : K) : K :=
  ((((-1*v^3*N^2*Y : K)+(v^3*N^4 : K))+((2*v^5*N^2*Y^2 : K)+((-2*v^5*N^4*Y : K)+(-1*v^7*N^2*Y^3 : K))))+(((2*v^7*N^4*Y^2 : K)+((-1*v^7*N^6*Y : K)+(-2*v^9*N^4*Y^3 : K)))+((2*v^9*N^6*Y^2 : K)+((v^11*N^4*Y^4 : K)+(-1*v^11*N^6*Y^3 : K)))))
def factorDenominator3 (v N Y : K) : K :=
  (1 : K)*v^3*N^2*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
theorem denominator_binding3 (v N Y : K) : denominator3 v N Y=factorDenominator3 v N Y := by
  unfold denominator3 factorDenominator3
  ring
theorem denominator_ne3 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator3 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding3]
  unfold factorDenominator3
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient3 (v N Y : K) : K := numerator3 v N Y/denominator3 v N Y

def numerator4 (v N Y : K) : K :=
  (((-1*v*Y^3 : K)+((2*v^3*Y^3 : K)+(v^3*N^2*Y^3 : K)))+((-1*v^5*Y^3 : K)+((-2*v^5*N^2*Y^3 : K)+(v^7*N^2*Y^3 : K))))
def denominator4 (v N Y : K) : K :=
  (((((Y : K)+(-1*N^2 : K))+((-2*v^2*Y^2 : K)+((2*v^2*N^2*Y : K)+(v^4*Y^3 : K))))+(((-2*v^4*N^2*Y^2 : K)+((v^4*N^4*Y : K)+(2*v^6*N^2*Y^3 : K)))+((-1*v^6*N^4*Y : K)+((-2*v^6*N^4*Y^2 : K)+(v^6*N^6 : K)))))+((((-1*v^8*N^2*Y^4 : K)+(2*v^8*N^4*Y^2 : K))+((v^8*N^4*Y^3 : K)+((-2*v^8*N^6*Y : K)+(-1*v^10*N^4*Y^3 : K))))+(((2*v^10*N^6*Y^2 : K)+((-1*v^10*N^8*Y : K)+(-2*v^12*N^6*Y^3 : K)))+((2*v^12*N^8*Y^2 : K)+((v^14*N^6*Y^4 : K)+(-1*v^14*N^8*Y^3 : K))))))
def factorDenominator4 (v N Y : K) : K :=
  (1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
theorem denominator_binding4 (v N Y : K) : denominator4 v N Y=factorDenominator4 v N Y := by
  unfold denominator4 factorDenominator4
  ring
theorem denominator_ne4 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator4 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding4]
  unfold factorDenominator4
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient4 (v N Y : K) : K := numerator4 v N Y/denominator4 v N Y

def numerator5 (v N Y : K) : K :=
  (((Y^3 : K)+((-2*v^2*Y^3 : K)+(-1*v^2*N^2*Y^2 : K)))+((v^4*Y^3 : K)+((2*v^4*N^2*Y^2 : K)+(-1*v^6*N^2*Y^2 : K))))
def denominator5 (v N Y : K) : K :=
  ((((-1*v^3*N^2*Y : K)+(v^3*N^4 : K))+((2*v^5*N^2*Y^2 : K)+((-2*v^5*N^4*Y : K)+(-1*v^7*N^2*Y^3 : K))))+(((2*v^7*N^4*Y^2 : K)+((-1*v^7*N^6*Y : K)+(-2*v^9*N^4*Y^3 : K)))+((2*v^9*N^6*Y^2 : K)+((v^11*N^4*Y^4 : K)+(-1*v^11*N^6*Y^3 : K)))))
def factorDenominator5 (v N Y : K) : K :=
  (1 : K)*v^3*N^2*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
theorem denominator_binding5 (v N Y : K) : denominator5 v N Y=factorDenominator5 v N Y := by
  unfold denominator5 factorDenominator5
  ring
theorem denominator_ne5 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator5 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding5]
  unfold factorDenominator5
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient5 (v N Y : K) : K := numerator5 v N Y/denominator5 v N Y

def numerator6 (v N Y : K) : K :=
  ((((v*N^2*Y^2 : K)+((-1*v*N^2*Y^3 : K)+(-2*v^3*N^2*Y^2 : K)))+((2*v^3*N^2*Y^3 : K)+((v^5*N^2*Y^2 : K)+(-1*v^5*N^2*Y^3 : K))))+(((-1*v^5*N^4*Y^2 : K)+((v^5*N^4*Y^3 : K)+(2*v^7*N^4*Y^2 : K)))+((-2*v^7*N^4*Y^3 : K)+((-1*v^9*N^4*Y^2 : K)+(v^9*N^4*Y^3 : K)))))
def denominator6 (v N Y : K) : K :=
  (((((-1*Y : K)+(N^2 : K))+((2*v^2*Y^2 : K)+((-2*v^2*N^2*Y : K)+(-1*v^4*Y^3 : K))))+(((2*v^4*N^2*Y^2 : K)+((-1*v^4*N^4*Y : K)+(-2*v^6*N^2*Y^3 : K)))+((v^6*N^4*Y : K)+((2*v^6*N^4*Y^2 : K)+(-1*v^6*N^6 : K)))))+((((v^8*N^2*Y^4 : K)+(-2*v^8*N^4*Y^2 : K))+((-1*v^8*N^4*Y^3 : K)+((2*v^8*N^6*Y : K)+(v^10*N^4*Y^3 : K))))+(((-2*v^10*N^6*Y^2 : K)+((v^10*N^8*Y : K)+(2*v^12*N^6*Y^3 : K)))+((-2*v^12*N^8*Y^2 : K)+((-1*v^14*N^6*Y^4 : K)+(v^14*N^8*Y^3 : K))))))
def factorDenominator6 (v N Y : K) : K :=
  (-1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
theorem denominator_binding6 (v N Y : K) : denominator6 v N Y=factorDenominator6 v N Y := by
  unfold denominator6 factorDenominator6
  ring
theorem denominator_ne6 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator6 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding6]
  unfold factorDenominator6
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient6 (v N Y : K) : K := numerator6 v N Y/denominator6 v N Y

def numerator7 (v N Y : K) : K :=
  ((((v*Y^3 : K)+((-2*v^3*Y^3 : K)+(-1*v^3*N^2*Y^2 : K)))+((-1*v^3*N^2*Y^3 : K)+((v^5*Y^3 : K)+(2*v^5*N^2*Y^2 : K))))+(((2*v^5*N^2*Y^3 : K)+((v^5*N^4*Y^2 : K)+(-1*v^7*N^2*Y^2 : K)))+((-1*v^7*N^2*Y^3 : K)+((-2*v^7*N^4*Y^2 : K)+(v^9*N^4*Y^2 : K)))))
def denominator7 (v N Y : K) : K :=
  ((((((-1*Y : K)+(N^2 : K))+((2*v^2*Y^2 : K)+(-2*v^2*N^2*Y : K)))+(((-1*v^4*Y^3 : K)+(2*v^4*N^2*Y^2 : K))+((-1*v^4*N^4*Y : K)+(-2*v^6*N^2*Y^3 : K))))+((((2*v^6*N^4*Y : K)+(2*v^6*N^4*Y^2 : K))+((-2*v^6*N^6 : K)+(v^8*N^2*Y^4 : K)))+(((-4*v^8*N^4*Y^2 : K)+(-1*v^8*N^4*Y^3 : K))+((4*v^8*N^6*Y : K)+(2*v^10*N^4*Y^3 : K)))))+(((((-4*v^10*N^6*Y^2 : K)+(2*v^10*N^8*Y : K))+((4*v^12*N^6*Y^3 : K)+(-1*v^12*N^8*Y : K)))+(((-4*v^12*N^8*Y^2 : K)+(v^12*N^10 : K))+((-2*v^14*N^6*Y^4 : K)+(2*v^14*N^8*Y^2 : K))))+((((2*v^14*N^8*Y^3 : K)+(-2*v^14*N^10*Y : K))+((-1*v^16*N^8*Y^3 : K)+(2*v^16*N^10*Y^2 : K)))+(((-1*v^16*N^12*Y : K)+(-2*v^18*N^10*Y^3 : K))+((2*v^18*N^12*Y^2 : K)+((v^20*N^10*Y^4 : K)+(-1*v^20*N^12*Y^3 : K)))))))
def factorDenominator7 (v N Y : K) : K :=
  (1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^2*(v^4*N^2*Y-1)
theorem denominator_binding7 (v N Y : K) : denominator7 v N Y=factorDenominator7 v N Y := by
  unfold denominator7 factorDenominator7
  ring
theorem denominator_ne7 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator7 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding7]
  unfold factorDenominator7
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient7 (v N Y : K) : K := numerator7 v N Y/denominator7 v N Y

def numerator8 (v N Y : K) : K :=
  (((-1*Y^3 : K)+((2*v^2*Y^3 : K)+(v^2*N^2*Y^2 : K)))+((-1*v^4*Y^3 : K)+((-2*v^4*N^2*Y^2 : K)+(v^6*N^2*Y^2 : K))))
def denominator8 (v N Y : K) : K :=
  ((((v^3*N^2*Y : K)+(-1*v^3*N^4 : K))+((-2*v^5*N^2*Y^2 : K)+((2*v^5*N^4*Y : K)+(v^7*N^2*Y^3 : K))))+(((-2*v^7*N^4*Y^2 : K)+((v^7*N^6*Y : K)+(2*v^9*N^4*Y^3 : K)))+((-2*v^9*N^6*Y^2 : K)+((-1*v^11*N^4*Y^4 : K)+(v^11*N^6*Y^3 : K)))))
def factorDenominator8 (v N Y : K) : K :=
  (-1 : K)*v^3*N^2*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
theorem denominator_binding8 (v N Y : K) : denominator8 v N Y=factorDenominator8 v N Y := by
  unfold denominator8 factorDenominator8
  ring
theorem denominator_ne8 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator8 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding8]
  unfold factorDenominator8
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient8 (v N Y : K) : K := numerator8 v N Y/denominator8 v N Y

def numerator9 (v N Y : K) : K :=
  (((((v*N^2*Y^3 : K)+(-2*v^3*N^2*Y^3 : K))+((-1*v^3*N^4*Y^2 : K)+(v^5*N^2*Y^3 : K)))+(((2*v^5*N^4*Y^2 : K)+(-2*v^5*N^4*Y^3 : K))+((-1*v^7*N^4*Y^2 : K)+((4*v^7*N^4*Y^3 : K)+(2*v^7*N^6*Y^2 : K)))))+((((-2*v^9*N^4*Y^3 : K)+(-4*v^9*N^6*Y^2 : K))+((v^9*N^6*Y^3 : K)+(2*v^11*N^6*Y^2 : K)))+(((-2*v^11*N^6*Y^3 : K)+(-1*v^11*N^8*Y^2 : K))+((v^13*N^6*Y^3 : K)+((2*v^13*N^8*Y^2 : K)+(-1*v^15*N^8*Y^2 : K))))))
def denominator9 (v N Y : K) : K :=
  ((((((Y : K)+(-1*N^2 : K))+((-2*v^2*Y^2 : K)+(2*v^2*N^2*Y : K)))+(((v^4*Y^3 : K)+(-2*v^4*N^2*Y^2 : K))+((v^4*N^4*Y : K)+(2*v^6*N^2*Y^3 : K))))+((((-2*v^6*N^4*Y : K)+(-2*v^6*N^4*Y^2 : K))+((2*v^6*N^6 : K)+(-1*v^8*N^2*Y^4 : K)))+(((4*v^8*N^4*Y^2 : K)+(v^8*N^4*Y^3 : K))+((-4*v^8*N^6*Y : K)+(-2*v^10*N^4*Y^3 : K)))))+(((((4*v^10*N^6*Y^2 : K)+(-2*v^10*N^8*Y : K))+((-4*v^12*N^6*Y^3 : K)+(v^12*N^8*Y : K)))+(((4*v^12*N^8*Y^2 : K)+(-1*v^12*N^10 : K))+((2*v^14*N^6*Y^4 : K)+(-2*v^14*N^8*Y^2 : K))))+((((-2*v^14*N^8*Y^3 : K)+(2*v^14*N^10*Y : K))+((v^16*N^8*Y^3 : K)+(-2*v^16*N^10*Y^2 : K)))+(((v^16*N^12*Y : K)+(2*v^18*N^10*Y^3 : K))+((-2*v^18*N^12*Y^2 : K)+((-1*v^20*N^10*Y^4 : K)+(v^20*N^12*Y^3 : K)))))))
def factorDenominator9 (v N Y : K) : K :=
  (-1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^2*(v^4*N^2*Y-1)
theorem denominator_binding9 (v N Y : K) : denominator9 v N Y=factorDenominator9 v N Y := by
  unfold denominator9 factorDenominator9
  ring
theorem denominator_ne9 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator9 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding9]
  unfold factorDenominator9
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient9 (v N Y : K) : K := numerator9 v N Y/denominator9 v N Y

def numerator10 (v N Y : K) : K :=
  ((((-1*v*N^2*Y : K)+((2*v^3*N^2*Y : K)+(v^3*N^2*Y^3 : K)))+((-1*v^5*N^2*Y : K)+((-2*v^5*N^2*Y^3 : K)+(v^5*N^4*Y^2 : K))))+(((v^7*N^2*Y^3 : K)+((-2*v^7*N^4*Y^2 : K)+(-1*v^7*N^4*Y^3 : K)))+((v^9*N^4*Y^2 : K)+((2*v^9*N^4*Y^3 : K)+(-1*v^11*N^4*Y^3 : K)))))
def denominator10 (v N Y : K) : K :=
  ((((-1*Y : K)+(N^2 : K))+((2*v^2*Y^2 : K)+((-2*v^2*N^2*Y : K)+(-1*v^4*Y^3 : K))))+(((2*v^4*N^2*Y^2 : K)+((-1*v^4*N^4*Y : K)+(-2*v^6*N^2*Y^3 : K)))+((2*v^6*N^4*Y^2 : K)+((v^8*N^2*Y^4 : K)+(-1*v^8*N^4*Y^3 : K)))))
def factorDenominator10 (v N Y : K) : K :=
  (1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
theorem denominator_binding10 (v N Y : K) : denominator10 v N Y=factorDenominator10 v N Y := by
  unfold denominator10 factorDenominator10
  ring
theorem denominator_ne10 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator10 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding10]
  unfold factorDenominator10
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient10 (v N Y : K) : K := numerator10 v N Y/denominator10 v N Y

def numerator11 (v N Y : K) : K :=
  ((((v*N^2*Y^2 : K)+((-1*v*N^2*Y^3 : K)+(-2*v^3*N^2*Y^2 : K)))+((2*v^3*N^2*Y^3 : K)+((v^5*N^2*Y^2 : K)+(-1*v^5*N^2*Y^3 : K))))+(((-1*v^5*N^4*Y^2 : K)+((v^5*N^4*Y^3 : K)+(2*v^7*N^4*Y^2 : K)))+((-2*v^7*N^4*Y^3 : K)+((-1*v^9*N^4*Y^2 : K)+(v^9*N^4*Y^3 : K)))))
def denominator11 (v N Y : K) : K :=
  ((((Y : K)+(-1*N^2 : K))+((-2*v^2*Y^2 : K)+((2*v^2*N^2*Y : K)+(v^4*Y^3 : K))))+(((-2*v^4*N^2*Y^2 : K)+((v^4*N^4*Y : K)+(2*v^6*N^2*Y^3 : K)))+((-2*v^6*N^4*Y^2 : K)+((-1*v^8*N^2*Y^4 : K)+(v^8*N^4*Y^3 : K)))))
def factorDenominator11 (v N Y : K) : K :=
  (-1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^0*(v^4*N^2*Y-1)
theorem denominator_binding11 (v N Y : K) : denominator11 v N Y=factorDenominator11 v N Y := by
  unfold denominator11 factorDenominator11
  ring
theorem denominator_ne11 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator11 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding11]
  unfold factorDenominator11
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient11 (v N Y : K) : K := numerator11 v N Y/denominator11 v N Y

def numerator12 (v N Y : K) : K :=
  (((((-2*v^3*N^2*Y^3 : K)+(4*v^5*N^2*Y^3 : K))+((2*v^5*N^4*Y^2 : K)+(2*v^5*N^4*Y^3 : K)))+(((-2*v^7*N^2*Y^3 : K)+(-4*v^7*N^4*Y^2 : K))+((-3*v^7*N^4*Y^3 : K)+((-2*v^7*N^6*Y^2 : K)+(2*v^9*N^4*Y^2 : K)))))+((((3*v^9*N^6*Y^2 : K)+(-1*v^9*N^6*Y^3 : K))+((v^11*N^4*Y^3 : K)+(2*v^11*N^6*Y^3 : K)))+(((v^11*N^8*Y^2 : K)+(-1*v^13*N^6*Y^2 : K))+((-1*v^13*N^6*Y^3 : K)+((-2*v^13*N^8*Y^2 : K)+(v^15*N^8*Y^2 : K))))))
def denominator12 (v N Y : K) : K :=
  (((((Y : K)+(-1*N^2 : K))+((-2*v^2*Y^2 : K)+((2*v^2*N^2*Y : K)+(v^4*Y^3 : K))))+(((-2*v^4*N^2*Y^2 : K)+((v^4*N^4*Y : K)+(2*v^6*N^2*Y^3 : K)))+((-1*v^6*N^4*Y : K)+((-2*v^6*N^4*Y^2 : K)+(v^6*N^6 : K)))))+((((-1*v^8*N^2*Y^4 : K)+(2*v^8*N^4*Y^2 : K))+((v^8*N^4*Y^3 : K)+((-2*v^8*N^6*Y : K)+(-1*v^10*N^4*Y^3 : K))))+(((2*v^10*N^6*Y^2 : K)+((-1*v^10*N^8*Y : K)+(-2*v^12*N^6*Y^3 : K)))+((2*v^12*N^8*Y^2 : K)+((v^14*N^6*Y^4 : K)+(-1*v^14*N^8*Y^3 : K))))))
def factorDenominator12 (v N Y : K) : K :=
  (1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
theorem denominator_binding12 (v N Y : K) : denominator12 v N Y=factorDenominator12 v N Y := by
  unfold denominator12 factorDenominator12
  ring
theorem denominator_ne12 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator12 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding12]
  unfold factorDenominator12
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient12 (v N Y : K) : K := numerator12 v N Y/denominator12 v N Y

def numerator13 (v N Y : K) : K :=
  (((((-3*v*N^2*Y^3 : K)+((6*v^3*N^2*Y^3 : K)+(3*v^3*N^4*Y^2 : K)))+(((3*v^3*N^4*Y^3 : K)+(-3*v^5*N^2*Y^3 : K))+((-6*v^5*N^4*Y^2 : K)+(-2*v^5*N^4*Y^3 : K))))+(((-3*v^5*N^6*Y^2 : K)+((3*v^7*N^4*Y^2 : K)+(-5*v^7*N^4*Y^3 : K)))+(((2*v^7*N^6*Y^2 : K)+(-4*v^7*N^6*Y^3 : K))+((4*v^9*N^4*Y^3 : K)+(5*v^9*N^6*Y^2 : K)))))+((((7*v^9*N^6*Y^3 : K)+((4*v^9*N^8*Y^2 : K)+(-4*v^11*N^6*Y^2 : K)))+(((-2*v^11*N^6*Y^3 : K)+(-7*v^11*N^8*Y^2 : K))+((v^11*N^8*Y^3 : K)+(-1*v^13*N^6*Y^3 : K))))+(((2*v^13*N^8*Y^2 : K)+((-2*v^13*N^8*Y^3 : K)+(-1*v^13*N^10*Y^2 : K)))+(((v^15*N^8*Y^2 : K)+(v^15*N^8*Y^3 : K))+((2*v^15*N^10*Y^2 : K)+(-1*v^17*N^10*Y^2 : K))))))
def denominator13 (v N Y : K) : K :=
  (((((Y : K)+(-1*N^2 : K))+((-2*v^2*Y^2 : K)+((2*v^2*N^2*Y : K)+(v^4*Y^3 : K))))+(((-2*v^4*N^2*Y^2 : K)+((v^4*N^4*Y : K)+(2*v^6*N^2*Y^3 : K)))+((-1*v^6*N^4*Y : K)+((-2*v^6*N^4*Y^2 : K)+(v^6*N^6 : K)))))+((((-1*v^8*N^2*Y^4 : K)+(2*v^8*N^4*Y^2 : K))+((v^8*N^4*Y^3 : K)+((-2*v^8*N^6*Y : K)+(-1*v^10*N^4*Y^3 : K))))+(((2*v^10*N^6*Y^2 : K)+((-1*v^10*N^8*Y : K)+(-2*v^12*N^6*Y^3 : K)))+((2*v^12*N^8*Y^2 : K)+((v^14*N^6*Y^4 : K)+(-1*v^14*N^8*Y^3 : K))))))
def factorDenominator13 (v N Y : K) : K :=
  (1 : K)*v^0*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
theorem denominator_binding13 (v N Y : K) : denominator13 v N Y=factorDenominator13 v N Y := by
  unfold denominator13 factorDenominator13
  ring
theorem denominator_ne13 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator13 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding13]
  unfold factorDenominator13
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient13 (v N Y : K) : K := numerator13 v N Y/denominator13 v N Y

def numerator14 (v N Y : K) : K :=
  (((((N^2*Y^3 : K)+((-2*v^2*N^2*Y^3 : K)+(-1*v^2*N^4*Y^2 : K)))+((-1*v^2*N^4*Y^3 : K)+((v^4*N^2*Y^3 : K)+(2*v^4*N^4*Y^2 : K))))+(((v^4*N^6*Y^2 : K)+((-1*v^6*N^4*Y^2 : K)+(3*v^6*N^4*Y^3 : K)))+((2*v^6*N^6*Y^3 : K)+((-2*v^8*N^4*Y^3 : K)+(-3*v^8*N^6*Y^2 : K)))))+((((-3*v^8*N^6*Y^3 : K)+((-2*v^8*N^8*Y^2 : K)+(2*v^10*N^6*Y^2 : K)))+((3*v^10*N^8*Y^2 : K)+((-1*v^10*N^8*Y^3 : K)+(v^12*N^6*Y^3 : K))))+(((2*v^12*N^8*Y^3 : K)+((v^12*N^10*Y^2 : K)+(-1*v^14*N^8*Y^2 : K)))+((-1*v^14*N^8*Y^3 : K)+((-2*v^14*N^10*Y^2 : K)+(v^16*N^10*Y^2 : K))))))
def denominator14 (v N Y : K) : K :=
  (((((-1*v*Y : K)+(v*N^2 : K))+((2*v^3*Y^2 : K)+((-2*v^3*N^2*Y : K)+(-1*v^5*Y^3 : K))))+(((2*v^5*N^2*Y^2 : K)+((-1*v^5*N^4*Y : K)+(-2*v^7*N^2*Y^3 : K)))+((v^7*N^4*Y : K)+((2*v^7*N^4*Y^2 : K)+(-1*v^7*N^6 : K)))))+((((v^9*N^2*Y^4 : K)+(-2*v^9*N^4*Y^2 : K))+((-1*v^9*N^4*Y^3 : K)+((2*v^9*N^6*Y : K)+(v^11*N^4*Y^3 : K))))+(((-2*v^11*N^6*Y^2 : K)+((v^11*N^8*Y : K)+(2*v^13*N^6*Y^3 : K)))+((-2*v^13*N^8*Y^2 : K)+((-1*v^15*N^6*Y^4 : K)+(v^15*N^8*Y^3 : K))))))
def factorDenominator14 (v N Y : K) : K :=
  (-1 : K)*v^1*N^0*(Y-N^2)*(v^2*Y-1)^2*(v^6*N^4-1)^1*(v^4*N^2*Y-1)
theorem denominator_binding14 (v N Y : K) : denominator14 v N Y=factorDenominator14 v N Y := by
  unfold denominator14 factorDenominator14
  ring
theorem denominator_ne14 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) : denominator14 v N Y ≠ 0 := by
  have hi : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  rw [denominator_binding14]
  unfold factorDenominator14
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | (norm_num; done) | exact h.v_ne | exact h.N_ne | exact hi | exact h.self | exact h.mixed | exact h.color3
def coefficient14 (v N Y : K) : K := numerator14 v N Y/denominator14 v N Y

def coefficientMatrix (v N Y : K) : Matrix (Fin 2) (Fin 13) K :=
  ![![coefficient0 v N Y,coefficient1 v N Y,coefficient2 v N Y,0,coefficient3 v N Y,coefficient4 v N Y,coefficient5 v N Y,coefficient6 v N Y,coefficient7 v N Y,0,coefficient8 v N Y,coefficient9 v N Y,0],
    ![0,0,0,0,0,coefficient10 v N Y,0,coefficient11 v N Y,coefficient12 v N Y,0,0,coefficient13 v N Y,coefficient14 v N Y]]

def shape13 (v N X : K) : Fin 13 → K :=
  ![1,v^4*N^2/(v^4*N^2*X-1),1,X,v^4*N^2/(v^4*N^2*X-1),
    1,v^4*N^2/(v^4*N^2*X-1),v^2/(v^2*X-1),1,X,
    v^4*N^2/(v^4*N^2*X-1),v^2/(v^2*X-1),v^4/(v^2*X-1)^2]
def basis13 (v N X : K) : Matrix (Fin 13) (Fin 4) K :=
  fun i c => if c=finProdFinEquiv (Boundary13State811.incident i) then shape13 v N X i else 0

theorem shape13_at (v : K) [Ore.QGeneric v] (n k : ℕ) (i : Fin 13) :
    shape13 v (v^n) ((v^k)^2) i=Boundary13State811.shape v (v^n) ((v^k)^2) i := by
  have h := RankFourPrimitive811.regular_lattice v n k
  fin_cases i <;> simp [shape13,Boundary13State811.shape] <;>
    field_simp [h.v_ne,h.N_ne,h.self,h.mixed] <;> ring

#print axioms shape13_at
#print axioms denominator_binding0
#print axioms denominator_ne0
#print axioms denominator_binding1
#print axioms denominator_ne1
#print axioms denominator_binding2
#print axioms denominator_ne2
#print axioms denominator_binding3
#print axioms denominator_ne3
#print axioms denominator_binding4
#print axioms denominator_ne4
#print axioms denominator_binding5
#print axioms denominator_ne5
#print axioms denominator_binding6
#print axioms denominator_ne6
#print axioms denominator_binding7
#print axioms denominator_ne7
#print axioms denominator_binding8
#print axioms denominator_ne8
#print axioms denominator_binding9
#print axioms denominator_ne9
#print axioms denominator_binding10
#print axioms denominator_ne10
#print axioms denominator_binding11
#print axioms denominator_ne11
#print axioms denominator_binding12
#print axioms denominator_ne12
#print axioms denominator_binding13
#print axioms denominator_ne13
#print axioms denominator_binding14
#print axioms denominator_ne14
end
end JonesRec.Holonomic.FirstK2CoefficientRecipes811
