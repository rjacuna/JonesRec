import JonesRec.Holonomic.FirstK2Flux811

/-! Literal original scalar b/bs/c pairs for the two first-K2 flux rows.
The canceled c denominator remains regular at X=N²; raw preproduct
nonvanishing is not asserted at that face. -/
namespace JonesRec.Holonomic.FirstK2FluxBinding811
open FirstK2Flux811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

structure Regular (v N X Y : K) : Prop extends second : ThirdSourceIndex811.Regular v N 1 Y where
  x_ne : X ≠ 0
  firstSelf : v^2*X-1 ≠ 0
  firstMixed : v^4*N^2*X-1 ≠ 0

theorem regular_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (hk : k2<n) :
    Regular v (v^n) ((v^k1)^2) ((v^k2)^2) := by
  have hf := RankFourPrimitive811.regular_lattice v n k1
  exact ⟨by simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 hk,
    hf.X_ne,hf.self,hf.mixed⟩

def literalNumerator0 (v N X Y : K) : K :=
  (((v^3*N^2*X*Y^2 : K)+((-2*v^5*N^2*X*Y^2 : K)+(-1*v^5*N^4*Y^2 : K)))+((v^7*N^2*X*Y^2 : K)+((2*v^7*N^4*Y^2 : K)+(-1*v^9*N^4*Y^2 : K))))
def literalDenominator0 (v N X Y : K) : K :=
  ((((Y : K)+(-1*N^2 : K))+((-2*v^2*Y^2 : K)+((2*v^2*N^2*Y : K)+(v^4*Y^3 : K))))+(((-2*v^4*N^2*Y^2 : K)+((v^4*N^4*Y : K)+(2*v^6*N^2*Y^3 : K)))+((-2*v^6*N^4*Y^2 : K)+((-1*v^8*N^2*Y^4 : K)+(v^8*N^4*Y^3 : K)))))
def factorDenominator0 (v N X Y : K) : K := (N^2-Y)*(v^2*Y-1)^2*(v^4*N^2*Y-1)
theorem denominator_binding0 (v N X Y : K) :
    literalDenominator0 v N X Y=factorDenominator0 v N X Y := by
  unfold literalDenominator0 factorDenominator0
  ring
theorem denominator_ne0 (v N X Y : K) (h : Regular v N X Y) :
    literalDenominator0 v N X Y ≠ 0 := by
  rw [denominator_binding0]
  unfold factorDenominator0
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.second.interior | exact h.second.self | exact h.second.mixed | exact h.second.color3 | exact h.firstSelf | exact h.firstMixed
theorem fraction_binding0 (v N X Y : K) (h : Regular v N X Y) :
    literalNumerator0 v N X Y/literalDenominator0 v N X Y=incidentFlux v N X Y 0 0 := by
  rw [denominator_binding0]
  simp only [incidentFlux,incidentDividedFlux,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  dsimp only [literalNumerator0,factorDenominator0,beta,nodeRatio,gamma]
  field_simp [h.second.v_ne,h.second.N_ne,h.second.x3_ne,h.second.quantum,
    h.second.color3,h.second.self,h.second.mixed,h.second.interior,h.firstSelf,h.firstMixed]
  ring

def literalNumerator1 (v N X Y : K) : K :=
  ((((-1*v^7*N^4*X*Y^3 : K)+((2*v^9*N^4*X*Y^3 : K)+(v^9*N^6*Y^3 : K)))+((v^9*N^6*X*Y^2 : K)+((-1*v^11*N^4*X*Y^3 : K)+(-2*v^11*N^6*Y^3 : K))))+(((-2*v^11*N^6*X*Y^2 : K)+((-1*v^11*N^8*Y^2 : K)+(v^13*N^6*Y^3 : K)))+((v^13*N^6*X*Y^2 : K)+((2*v^13*N^8*Y^2 : K)+(-1*v^15*N^8*Y^2 : K)))))
def literalDenominator1 (v N X Y : K) : K :=
  (((((-1*Y : K)+(N^2 : K))+((2*v^2*Y^2 : K)+((-2*v^2*N^2*Y : K)+(-1*v^4*Y^3 : K))))+(((2*v^4*N^2*Y^2 : K)+((-1*v^4*N^4*Y : K)+(-2*v^6*N^2*Y^3 : K)))+((v^6*N^4*Y : K)+((2*v^6*N^4*Y^2 : K)+(-1*v^6*N^6 : K)))))+((((v^8*N^2*Y^4 : K)+(-2*v^8*N^4*Y^2 : K))+((-1*v^8*N^4*Y^3 : K)+((2*v^8*N^6*Y : K)+(v^10*N^4*Y^3 : K))))+(((-2*v^10*N^6*Y^2 : K)+((v^10*N^8*Y : K)+(2*v^12*N^6*Y^3 : K)))+((-2*v^12*N^8*Y^2 : K)+((-1*v^14*N^6*Y^4 : K)+(v^14*N^8*Y^3 : K))))))
def factorDenominator1 (v N X Y : K) : K := (N^2-Y)*(v^2*Y-1)^2*(v^6*N^4-1)*(v^4*N^2*Y-1)
theorem denominator_binding1 (v N X Y : K) :
    literalDenominator1 v N X Y=factorDenominator1 v N X Y := by
  unfold literalDenominator1 factorDenominator1
  ring
theorem denominator_ne1 (v N X Y : K) (h : Regular v N X Y) :
    literalDenominator1 v N X Y ≠ 0 := by
  rw [denominator_binding1]
  unfold factorDenominator1
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.second.interior | exact h.second.self | exact h.second.mixed | exact h.second.color3 | exact h.firstSelf | exact h.firstMixed
theorem fraction_binding1 (v N X Y : K) (h : Regular v N X Y) :
    literalNumerator1 v N X Y/literalDenominator1 v N X Y=incidentFlux v N X Y 0 1 := by
  rw [denominator_binding1]
  simp only [incidentFlux,incidentDividedFlux,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  dsimp only [literalNumerator1,factorDenominator1,beta,nodeRatio,gamma]
  field_simp [h.second.v_ne,h.second.N_ne,h.second.x3_ne,h.second.quantum,
    h.second.color3,h.second.self,h.second.mixed,h.second.interior,h.firstSelf,h.firstMixed]
  ring

def literalNumerator2 (v N X Y : K) : K :=
  (((v^5*N^2*X*Y^2 : K)+((-1*v^5*N^4*Y^2 : K)+(-2*v^7*N^2*X*Y^2 : K)))+((2*v^7*N^4*Y^2 : K)+((v^9*N^2*X*Y^2 : K)+(-1*v^9*N^4*Y^2 : K))))
def literalDenominator2 (v N X Y : K) : K :=
  ((((Y : K)+(-1*N^2 : K))+((-2*v^2*Y^2 : K)+((2*v^2*N^2*Y : K)+(v^4*Y^3 : K))))+(((-2*v^4*N^2*Y^2 : K)+((v^4*N^4*Y : K)+(2*v^6*N^2*Y^3 : K)))+((-2*v^6*N^4*Y^2 : K)+((-1*v^8*N^2*Y^4 : K)+(v^8*N^4*Y^3 : K)))))
def factorDenominator2 (v N X Y : K) : K := (N^2-Y)*(v^2*Y-1)^2*(v^4*N^2*Y-1)
theorem denominator_binding2 (v N X Y : K) :
    literalDenominator2 v N X Y=factorDenominator2 v N X Y := by
  unfold literalDenominator2 factorDenominator2
  ring
theorem denominator_ne2 (v N X Y : K) (h : Regular v N X Y) :
    literalDenominator2 v N X Y ≠ 0 := by
  rw [denominator_binding2]
  unfold factorDenominator2
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.second.interior | exact h.second.self | exact h.second.mixed | exact h.second.color3 | exact h.firstSelf | exact h.firstMixed
theorem fraction_binding2 (v N X Y : K) (h : Regular v N X Y) :
    literalNumerator2 v N X Y/literalDenominator2 v N X Y=incidentFlux v N (v^2*X) Y 0 0 := by
  rw [denominator_binding2]
  simp only [incidentFlux,incidentDividedFlux,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  dsimp only [literalNumerator2,factorDenominator2,beta,nodeRatio,gamma]
  field_simp [h.second.v_ne,h.second.N_ne,h.second.x3_ne,h.second.quantum,
    h.second.color3,h.second.self,h.second.mixed,h.second.interior,h.firstSelf,h.firstMixed]
  ring

def literalNumerator3 (v N X Y : K) : K :=
  ((((-1*v^9*N^4*X*Y^3 : K)+((v^9*N^6*Y^3 : K)+(2*v^11*N^4*X*Y^3 : K)))+((-2*v^11*N^6*Y^3 : K)+((v^11*N^6*X*Y^2 : K)+(-1*v^11*N^8*Y^2 : K))))+(((-1*v^13*N^4*X*Y^3 : K)+((v^13*N^6*Y^3 : K)+(-2*v^13*N^6*X*Y^2 : K)))+((2*v^13*N^8*Y^2 : K)+((v^15*N^6*X*Y^2 : K)+(-1*v^15*N^8*Y^2 : K)))))
def literalDenominator3 (v N X Y : K) : K :=
  (((((-1*Y : K)+(N^2 : K))+((2*v^2*Y^2 : K)+((-2*v^2*N^2*Y : K)+(-1*v^4*Y^3 : K))))+(((2*v^4*N^2*Y^2 : K)+((-1*v^4*N^4*Y : K)+(-2*v^6*N^2*Y^3 : K)))+((v^6*N^4*Y : K)+((2*v^6*N^4*Y^2 : K)+(-1*v^6*N^6 : K)))))+((((v^8*N^2*Y^4 : K)+(-2*v^8*N^4*Y^2 : K))+((-1*v^8*N^4*Y^3 : K)+((2*v^8*N^6*Y : K)+(v^10*N^4*Y^3 : K))))+(((-2*v^10*N^6*Y^2 : K)+((v^10*N^8*Y : K)+(2*v^12*N^6*Y^3 : K)))+((-2*v^12*N^8*Y^2 : K)+((-1*v^14*N^6*Y^4 : K)+(v^14*N^8*Y^3 : K))))))
def factorDenominator3 (v N X Y : K) : K := (N^2-Y)*(v^2*Y-1)^2*(v^6*N^4-1)*(v^4*N^2*Y-1)
theorem denominator_binding3 (v N X Y : K) :
    literalDenominator3 v N X Y=factorDenominator3 v N X Y := by
  unfold literalDenominator3 factorDenominator3
  ring
theorem denominator_ne3 (v N X Y : K) (h : Regular v N X Y) :
    literalDenominator3 v N X Y ≠ 0 := by
  rw [denominator_binding3]
  unfold factorDenominator3
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.second.interior | exact h.second.self | exact h.second.mixed | exact h.second.color3 | exact h.firstSelf | exact h.firstMixed
theorem fraction_binding3 (v N X Y : K) (h : Regular v N X Y) :
    literalNumerator3 v N X Y/literalDenominator3 v N X Y=incidentFlux v N (v^2*X) Y 0 1 := by
  rw [denominator_binding3]
  simp only [incidentFlux,incidentDividedFlux,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  dsimp only [literalNumerator3,factorDenominator3,beta,nodeRatio,gamma]
  field_simp [h.second.v_ne,h.second.N_ne,h.second.x3_ne,h.second.quantum,
    h.second.color3,h.second.self,h.second.mixed,h.second.interior,h.firstSelf,h.firstMixed]
  ring

def literalNumerator4 (v N X Y : K) : K :=
  (((-1*v^5*N^4*X^2*Y^2 : K)+((6*v^7*N^4*X^2*Y^2 : K)+(-15*v^9*N^4*X^2*Y^2 : K)))+(((20*v^11*N^4*X^2*Y^2 : K)+(-15*v^13*N^4*X^2*Y^2 : K))+((6*v^15*N^4*X^2*Y^2 : K)+(-1*v^17*N^4*X^2*Y^2 : K))))
def literalDenominator4 (v N X Y : K) : K :=
  ((((((-1*Y : K)+((N^2 : K)+(2*v^2*Y^2 : K)))+((2*v^2*X*Y : K)+((-2*v^2*N^2*Y : K)+(-2*v^2*N^2*X : K))))+(((-1*v^4*Y^3 : K)+((-4*v^4*X*Y^2 : K)+(-1*v^4*X^2*Y : K)))+(((2*v^4*N^2*Y^2 : K)+(5*v^4*N^2*X*Y : K))+((v^4*N^2*X^2 : K)+(-1*v^4*N^4*Y : K)))))+((((-1*v^4*N^4*X : K)+((2*v^6*X*Y^3 : K)+(2*v^6*X^2*Y^2 : K)))+(((-2*v^6*N^2*Y^3 : K)+(-6*v^6*N^2*X*Y^2 : K))+((-4*v^6*N^2*X^2*Y : K)+(2*v^6*N^4*Y^2 : K))))+(((4*v^6*N^4*X*Y : K)+((2*v^6*N^4*X^2 : K)+(-1*v^8*X^2*Y^3 : K)))+(((v^8*N^2*Y^4 : K)+(5*v^8*N^2*X*Y^3 : K))+((6*v^8*N^2*X^2*Y^2 : K)+(v^8*N^2*X^3*Y : K))))))+(((((-1*v^8*N^4*Y^3 : K)+((-6*v^8*N^4*X*Y^2 : K)+(-5*v^8*N^4*X^2*Y : K)))+((-1*v^8*N^4*X^3 : K)+((v^8*N^6*X*Y : K)+(-2*v^10*N^2*X*Y^4 : K))))+(((-4*v^10*N^2*X^2*Y^3 : K)+((-2*v^10*N^2*X^3*Y^2 : K)+(4*v^10*N^4*X*Y^3 : K)))+(((6*v^10*N^4*X^2*Y^2 : K)+(2*v^10*N^4*X^3*Y : K))+((-2*v^10*N^6*X*Y^2 : K)+(-2*v^10*N^6*X^2*Y : K)))))+((((v^12*N^2*X^2*Y^4 : K)+((v^12*N^2*X^3*Y^3 : K)+(-1*v^12*N^4*X*Y^4 : K)))+(((-5*v^12*N^4*X^2*Y^3 : K)+(-2*v^12*N^4*X^3*Y^2 : K))+((v^12*N^6*X*Y^3 : K)+(4*v^12*N^6*X^2*Y^2 : K))))+(((v^12*N^6*X^3*Y : K)+((2*v^14*N^4*X^2*Y^4 : K)+(2*v^14*N^4*X^3*Y^3 : K)))+(((-2*v^14*N^6*X^2*Y^3 : K)+(-2*v^14*N^6*X^3*Y^2 : K))+((-1*v^16*N^4*X^3*Y^4 : K)+(v^16*N^6*X^3*Y^3 : K)))))))
def factorDenominator4 (v N X Y : K) : K := (N^2-Y)*(v^2*Y-1)^2*(v^2*X-1)^2*(v^4*N^2*Y-1)*(v^4*N^2*X-1)
theorem denominator_binding4 (v N X Y : K) :
    literalDenominator4 v N X Y=factorDenominator4 v N X Y := by
  unfold literalDenominator4 factorDenominator4
  ring
theorem denominator_ne4 (v N X Y : K) (h : Regular v N X Y) :
    literalDenominator4 v N X Y ≠ 0 := by
  rw [denominator_binding4]
  unfold factorDenominator4
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.second.interior | exact h.second.self | exact h.second.mixed | exact h.second.color3 | exact h.firstSelf | exact h.firstMixed
theorem fraction_binding4 (v N X Y : K) (h : Regular v N X Y) :
    literalNumerator4 v N X Y/literalDenominator4 v N X Y=incidentDividedFlux v N X Y 0 0 := by
  rw [denominator_binding4]
  simp only [incidentFlux,incidentDividedFlux,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  dsimp only [literalNumerator4,factorDenominator4,beta,nodeRatio,gamma]
  field_simp [h.second.v_ne,h.second.N_ne,h.second.x3_ne,h.second.quantum,
    h.second.color3,h.second.self,h.second.mixed,h.second.interior,h.firstSelf,h.firstMixed]
  ring

def literalNumerator5 (v N X Y : K) : K :=
  ((((v^9*N^6*X^2*Y^3 : K)+((-6*v^11*N^6*X^2*Y^3 : K)+(-1*v^11*N^8*X^2*Y^2 : K)))+(((15*v^13*N^6*X^2*Y^3 : K)+(6*v^13*N^8*X^2*Y^2 : K))+((-20*v^15*N^6*X^2*Y^3 : K)+(-15*v^15*N^8*X^2*Y^2 : K))))+(((15*v^17*N^6*X^2*Y^3 : K)+((20*v^17*N^8*X^2*Y^2 : K)+(-6*v^19*N^6*X^2*Y^3 : K)))+(((-15*v^19*N^8*X^2*Y^2 : K)+(v^21*N^6*X^2*Y^3 : K))+((6*v^21*N^8*X^2*Y^2 : K)+(-1*v^23*N^8*X^2*Y^2 : K)))))
def literalDenominator5 (v N X Y : K) : K :=
  (((((((Y : K)+((-1*N^2 : K)+(-2*v^2*Y^2 : K)))+((-2*v^2*X*Y : K)+((2*v^2*N^2*Y : K)+(2*v^2*N^2*X : K))))+(((v^4*Y^3 : K)+((4*v^4*X*Y^2 : K)+(v^4*X^2*Y : K)))+(((-2*v^4*N^2*Y^2 : K)+(-5*v^4*N^2*X*Y : K))+((-1*v^4*N^2*X^2 : K)+(v^4*N^4*Y : K)))))+((((v^4*N^4*X : K)+((-2*v^6*X*Y^3 : K)+(-2*v^6*X^2*Y^2 : K)))+(((2*v^6*N^2*Y^3 : K)+(6*v^6*N^2*X*Y^2 : K))+((4*v^6*N^2*X^2*Y : K)+(-1*v^6*N^4*Y : K))))+(((-2*v^6*N^4*Y^2 : K)+((-4*v^6*N^4*X*Y : K)+(-2*v^6*N^4*X^2 : K)))+(((v^6*N^6 : K)+(v^8*X^2*Y^3 : K))+((-1*v^8*N^2*Y^4 : K)+(-5*v^8*N^2*X*Y^3 : K))))))+(((((-6*v^8*N^2*X^2*Y^2 : K)+((-1*v^8*N^2*X^3*Y : K)+(2*v^8*N^4*Y^2 : K)))+((v^8*N^4*Y^3 : K)+((2*v^8*N^4*X*Y : K)+(6*v^8*N^4*X*Y^2 : K))))+(((5*v^8*N^4*X^2*Y : K)+((v^8*N^4*X^3 : K)+(-2*v^8*N^6*Y : K)))+(((-2*v^8*N^6*X : K)+(-1*v^8*N^6*X*Y : K))+((2*v^10*N^2*X*Y^4 : K)+(4*v^10*N^2*X^2*Y^3 : K)))))+((((2*v^10*N^2*X^3*Y^2 : K)+((-1*v^10*N^4*Y^3 : K)+(-4*v^10*N^4*X*Y^2 : K)))+(((-4*v^10*N^4*X*Y^3 : K)+(-1*v^10*N^4*X^2*Y : K))+((-6*v^10*N^4*X^2*Y^2 : K)+(-2*v^10*N^4*X^3*Y : K))))+(((2*v^10*N^6*Y^2 : K)+((5*v^10*N^6*X*Y : K)+(2*v^10*N^6*X*Y^2 : K)))+(((v^10*N^6*X^2 : K)+(2*v^10*N^6*X^2*Y : K))+((-1*v^10*N^8*Y : K)+(-1*v^10*N^8*X : K)))))))+((((((-1*v^12*N^2*X^2*Y^4 : K)+((-1*v^12*N^2*X^3*Y^3 : K)+(2*v^12*N^4*X*Y^3 : K)))+((v^12*N^4*X*Y^4 : K)+((2*v^12*N^4*X^2*Y^2 : K)+(5*v^12*N^4*X^2*Y^3 : K))))+(((2*v^12*N^4*X^3*Y^2 : K)+((-2*v^12*N^6*Y^3 : K)+(-6*v^12*N^6*X*Y^2 : K)))+(((-1*v^12*N^6*X*Y^3 : K)+(-4*v^12*N^6*X^2*Y : K))+((-4*v^12*N^6*X^2*Y^2 : K)+(-1*v^12*N^6*X^3*Y : K)))))+((((2*v^12*N^8*Y^2 : K)+((4*v^12*N^8*X*Y : K)+(2*v^12*N^8*X^2 : K)))+(((-1*v^14*N^4*X^2*Y^3 : K)+(-2*v^14*N^4*X^2*Y^4 : K))+((-2*v^14*N^4*X^3*Y^3 : K)+(v^14*N^6*Y^4 : K))))+(((5*v^14*N^6*X*Y^3 : K)+((6*v^14*N^6*X^2*Y^2 : K)+(2*v^14*N^6*X^2*Y^3 : K)))+(((v^14*N^6*X^3*Y : K)+(2*v^14*N^6*X^3*Y^2 : K))+((-1*v^14*N^8*Y^3 : K)+(-6*v^14*N^8*X*Y^2 : K))))))+(((((-5*v^14*N^8*X^2*Y : K)+((-1*v^14*N^8*X^3 : K)+(v^14*N^10*X*Y : K)))+((v^16*N^4*X^3*Y^4 : K)+((-2*v^16*N^6*X*Y^4 : K)+(-4*v^16*N^6*X^2*Y^3 : K))))+(((-2*v^16*N^6*X^3*Y^2 : K)+((-1*v^16*N^6*X^3*Y^3 : K)+(4*v^16*N^8*X*Y^3 : K)))+(((6*v^16*N^8*X^2*Y^2 : K)+(2*v^16*N^8*X^3*Y : K))+((-2*v^16*N^10*X*Y^2 : K)+(-2*v^16*N^10*X^2*Y : K)))))+((((v^18*N^6*X^2*Y^4 : K)+((v^18*N^6*X^3*Y^3 : K)+(-1*v^18*N^8*X*Y^4 : K)))+(((-5*v^18*N^8*X^2*Y^3 : K)+(-2*v^18*N^8*X^3*Y^2 : K))+((v^18*N^10*X*Y^3 : K)+(4*v^18*N^10*X^2*Y^2 : K))))+(((v^18*N^10*X^3*Y : K)+((2*v^20*N^8*X^2*Y^4 : K)+(2*v^20*N^8*X^3*Y^3 : K)))+(((-2*v^20*N^10*X^2*Y^3 : K)+(-2*v^20*N^10*X^3*Y^2 : K))+((-1*v^22*N^8*X^3*Y^4 : K)+(v^22*N^10*X^3*Y^3 : K))))))))
def factorDenominator5 (v N X Y : K) : K := (N^2-Y)*(v^2*Y-1)^2*(v^2*X-1)^2*(v^6*N^4-1)*(v^4*N^2*Y-1)*(v^4*N^2*X-1)
theorem denominator_binding5 (v N X Y : K) :
    literalDenominator5 v N X Y=factorDenominator5 v N X Y := by
  unfold literalDenominator5 factorDenominator5
  ring
theorem denominator_ne5 (v N X Y : K) (h : Regular v N X Y) :
    literalDenominator5 v N X Y ≠ 0 := by
  rw [denominator_binding5]
  unfold factorDenominator5
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.second.interior | exact h.second.self | exact h.second.mixed | exact h.second.color3 | exact h.firstSelf | exact h.firstMixed
theorem fraction_binding5 (v N X Y : K) (h : Regular v N X Y) :
    literalNumerator5 v N X Y/literalDenominator5 v N X Y=incidentDividedFlux v N X Y 0 1 := by
  rw [denominator_binding5]
  simp only [incidentFlux,incidentDividedFlux,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  dsimp only [literalNumerator5,factorDenominator5,beta,nodeRatio,gamma]
  field_simp [h.second.v_ne,h.second.N_ne,h.second.x3_ne,h.second.quantum,
    h.second.color3,h.second.self,h.second.mixed,h.second.interior,h.firstSelf,h.firstMixed]
  ring

def originalFlux (v N X Y : K) : Matrix (Fin 2) (Fin 4) K :=
  ![![literalNumerator0 v N X Y/literalDenominator0 v N X Y,
      literalNumerator1 v N X Y/literalDenominator1 v N X Y,0,0],
    ![0,0,literalNumerator0 v N X Y/literalDenominator0 v N X Y,0]]
def originalShiftedFlux (v N X Y : K) : Matrix (Fin 2) (Fin 4) K :=
  ![![literalNumerator2 v N X Y/literalDenominator2 v N X Y,
      literalNumerator3 v N X Y/literalDenominator3 v N X Y,0,0],
    ![0,0,literalNumerator2 v N X Y/literalDenominator2 v N X Y,0]]
def originalDividedFlux (v N X Y : K) : Matrix (Fin 2) (Fin 4) K :=
  ![![literalNumerator4 v N X Y/literalDenominator4 v N X Y,
      literalNumerator5 v N X Y/literalDenominator5 v N X Y,0,0],
    ![0,0,literalNumerator4 v N X Y/literalDenominator4 v N X Y,0]]

theorem original_flux_binding (v N X Y : K) (h : Regular v N X Y) :
    originalFlux v N X Y=incidentFlux v N X Y := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [originalFlux,incidentFlux,fraction_binding0 v N X Y h,fraction_binding1 v N X Y h]
theorem original_shifted_binding (v N X Y : K) (h : Regular v N X Y) :
    originalShiftedFlux v N X Y=incidentFlux v N (v^2*X) Y := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [originalShiftedFlux,incidentFlux,fraction_binding2 v N X Y h,fraction_binding3 v N X Y h]
theorem original_divided_binding (v N X Y : K) (h : Regular v N X Y) :
    originalDividedFlux v N X Y=incidentDividedFlux v N X Y := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [originalDividedFlux,incidentDividedFlux,fraction_binding4 v N X Y h,fraction_binding5 v N X Y h]

#print axioms regular_at
#print axioms denominator_binding0
#print axioms denominator_ne0
#print axioms fraction_binding0
#print axioms denominator_binding1
#print axioms denominator_ne1
#print axioms fraction_binding1
#print axioms denominator_binding2
#print axioms denominator_ne2
#print axioms fraction_binding2
#print axioms denominator_binding3
#print axioms denominator_ne3
#print axioms fraction_binding3
#print axioms denominator_binding4
#print axioms denominator_ne4
#print axioms fraction_binding4
#print axioms denominator_binding5
#print axioms denominator_ne5
#print axioms fraction_binding5
#print axioms original_flux_binding
#print axioms original_shifted_binding
#print axioms original_divided_binding
end
end JonesRec.Holonomic.FirstK2FluxBinding811
