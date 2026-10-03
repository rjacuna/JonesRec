import JonesRec.Holonomic.ThirdSourceGuard811
namespace JonesRec.Holonomic.PhysicalReductionOffset1BornOriginalGuards811
noncomputable section
variable {K : Type*} [Field K]
def interiorDenominator3 (v N Y : K) : K := (v^19*N^12 + (-1)*v^15*N^10 + (-1)*v^13*N^8 + v^9*N^6)
theorem interiorDenominator3_factor (v N Y : K) : interiorDenominator3 v N Y = (1)*(N)^6*(v)^9*(v^2*N + (-1))^1*(v^2*N + 1)^1*(v^3*N^2 + (-1))^1*(v^3*N^2 + 1)^1 := by
  unfold interiorDenominator3
  ring
theorem interiorDenominator3_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    interiorDenominator3 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have hf0 : ((v^n)) ≠ 0 := by
    exact hp.N_ne
  have hf1 : (v) ≠ 0 := by
    exact hp.v_ne
  have hf2 : (v^2*(v^n) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (-1) n k
  have hf3 : (v^2*(v^n) + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (1) n k
  have hf4 : (v^3*(v^n)^2 + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (-1) n k
  have hf5 : (v^3*(v^n)^2 + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (1) n k
  rw [interiorDenominator3_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hf0 | exact hf1 | exact hf2 | exact hf3 | exact hf4 | exact hf5 | norm_num
#print axioms interiorDenominator3_ne_at
def interiorDenominator4 (v N Y : K) : K := (1)
theorem interiorDenominator4_factor (v N Y : K) : interiorDenominator4 v N Y = (1) := by
  unfold interiorDenominator4
  ring
theorem interiorDenominator4_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    interiorDenominator4 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  rw [interiorDenominator4_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | norm_num
#print axioms interiorDenominator4_ne_at
def interiorDenominator7 (v N Y : K) : K := (v^17*N^10 + (-1)*v^13*N^8)
theorem interiorDenominator7_factor (v N Y : K) : interiorDenominator7 v N Y = (1)*(N)^8*(v)^13*(v^2*N + (-1))^1*(v^2*N + 1)^1 := by
  unfold interiorDenominator7
  ring
theorem interiorDenominator7_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    interiorDenominator7 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have hf0 : ((v^n)) ≠ 0 := by
    exact hp.N_ne
  have hf1 : (v) ≠ 0 := by
    exact hp.v_ne
  have hf2 : (v^2*(v^n) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (-1) n k
  have hf3 : (v^2*(v^n) + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (1) n k
  rw [interiorDenominator7_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hf0 | exact hf1 | exact hf2 | exact hf3 | norm_num
#print axioms interiorDenominator7_ne_at
def interiorDenominator8 (v N Y : K) : K := (v^4*N^2*Y + (-1))
theorem interiorDenominator8_factor (v N Y : K) : interiorDenominator8 v N Y = (1)*(v^4*N^2*Y + (-1))^1 := by
  unfold interiorDenominator8
  ring
theorem interiorDenominator8_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    interiorDenominator8 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have hf0 : (v^4*(v^n)^2*(v^(2*k)) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  rw [interiorDenominator8_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hf0 | norm_num
#print axioms interiorDenominator8_ne_at
def interiorDenominator13 (v N Y : K) : K := (v^19*N^12*Y + (-1)*v^15*N^10*Y + (-1)*v^15*N^10 + (-1)*v^13*N^8*Y + v^11*N^8 + v^9*N^6*Y + v^9*N^6 + (-1)*v^5*N^4)
theorem interiorDenominator13_factor (v N Y : K) : interiorDenominator13 v N Y = (1)*(N)^4*(v)^5*(v^2*N + (-1))^1*(v^2*N + 1)^1*(v^3*N^2 + (-1))^1*(v^3*N^2 + 1)^1*(v^4*N^2*Y + (-1))^1 := by
  unfold interiorDenominator13
  ring
theorem interiorDenominator13_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    interiorDenominator13 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have hf0 : ((v^n)) ≠ 0 := by
    exact hp.N_ne
  have hf1 : (v) ≠ 0 := by
    exact hp.v_ne
  have hf2 : (v^2*(v^n) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (-1) n k
  have hf3 : (v^2*(v^n) + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (1) n k
  have hf4 : (v^3*(v^n)^2 + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (-1) n k
  have hf5 : (v^3*(v^n)^2 + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (1) n k
  have hf6 : (v^4*(v^n)^2*(v^(2*k)) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  rw [interiorDenominator13_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hf0 | exact hf1 | exact hf2 | exact hf3 | exact hf4 | exact hf5 | exact hf6 | norm_num
#print axioms interiorDenominator13_ne_at
def interiorDenominator14 (v N Y : K) : K := (1)
theorem interiorDenominator14_factor (v N Y : K) : interiorDenominator14 v N Y = (1) := by
  unfold interiorDenominator14
  ring
theorem interiorDenominator14_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    interiorDenominator14 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  rw [interiorDenominator14_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | norm_num
#print axioms interiorDenominator14_ne_at
def lowerDenominator0 (v N Y : K) : K := (1)
theorem lowerDenominator0_factor (v N Y : K) : lowerDenominator0 v N Y = (1) := by
  unfold lowerDenominator0
  ring
theorem lowerDenominator0_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    lowerDenominator0 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  rw [lowerDenominator0_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | norm_num
#print axioms lowerDenominator0_ne_at
def upperDenominator1 (v N Y : K) : K := (v^30*N^14 + v^26*N^12 + (-1)*v^24*N^10 + (-2)*v^20*N^10 + (-1)*v^20*N^8 + (-2)*v^16*N^8 + (2)*v^14*N^6 + v^10*N^6 + (2)*v^10*N^4 + v^6*N^4 + (-1)*v^4*N^2 + (-1))
theorem upperDenominator1_factor (v N Y : K) : upperDenominator1 v N Y = (1)*(v^3*N^2 + (-1))^1*(v^3*N^2 + 1)^1*(v^4*N^2 + 1)^1*(v^5*N^2 + (-1))^2*(v^5*N^2 + 1)^2 := by
  unfold upperDenominator1
  ring
theorem upperDenominator1_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    upperDenominator1 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have hf0 : (v^3*(v^n)^2 + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (-1) n k
  have hf1 : (v^3*(v^n)^2 + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (1) n k
  have hf2 : (v^4*(v^n)^2 + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) (1) n k
  have hf3 : (v^5*(v^n)^2 + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 5 2 0 (by decide) (-1) n k
  have hf4 : (v^5*(v^n)^2 + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 5 2 0 (by decide) (1) n k
  rw [upperDenominator1_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hf0 | exact hf1 | exact hf2 | exact hf3 | exact hf4 | norm_num
#print axioms upperDenominator1_ne_at
def upperDenominator2 (v N Y : K) : K := (v^36*N^20 + (-1)*v^34*N^18 + (-2)*v^32*N^18 + v^30*N^16 + v^28*N^16 + v^28*N^14 + v^26*N^14 + (-2)*v^24*N^12 + (-1)*v^22*N^12 + v^20*N^10)
theorem upperDenominator2_factor (v N Y : K) : upperDenominator2 v N Y = (1)*(N)^10*(v)^20*(v*N + (-1))^1*(v*N + 1)^1*(v^2*N + (-1))^2*(v^2*N + 1)^2*(v^3*N^2 + (-1))^1*(v^3*N^2 + 1)^1 := by
  unfold upperDenominator2
  ring
theorem upperDenominator2_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    upperDenominator2 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have hf0 : ((v^n)) ≠ 0 := by
    exact hp.N_ne
  have hf1 : (v) ≠ 0 := by
    exact hp.v_ne
  have hf2 : (v*(v^n) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 1 1 0 (by decide) (-1) n k
  have hf3 : (v*(v^n) + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 1 1 0 (by decide) (1) n k
  have hf4 : (v^2*(v^n) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (-1) n k
  have hf5 : (v^2*(v^n) + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (1) n k
  have hf6 : (v^3*(v^n)^2 + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (-1) n k
  have hf7 : (v^3*(v^n)^2 + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (1) n k
  rw [upperDenominator2_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hf0 | exact hf1 | exact hf2 | exact hf3 | exact hf4 | exact hf5 | exact hf6 | exact hf7 | norm_num
#print axioms upperDenominator2_ne_at
def upperDenominator5 (v N Y : K) : K := (v^23*N^14 + (-1)*v^21*N^12 + (-1)*v^19*N^12 + (-1)*v^17*N^10 + (2)*v^15*N^8 + (2)*v^13*N^8 + (-1)*v^11*N^6 + (-1)*v^9*N^4 + (-1)*v^7*N^4 + v^5*N^2)
theorem upperDenominator5_factor (v N Y : K) : upperDenominator5 v N Y = (1)*(N)^2*(v)^5*(v*N + (-1))^1*(v*N + 1)^1*(v^2*N + (-1))^1*(v^2*N + 1)^1*(v^3*N^2 + (-1))^2*(v^3*N^2 + 1)^2 := by
  unfold upperDenominator5
  ring
theorem upperDenominator5_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    upperDenominator5 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have hf0 : ((v^n)) ≠ 0 := by
    exact hp.N_ne
  have hf1 : (v) ≠ 0 := by
    exact hp.v_ne
  have hf2 : (v*(v^n) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 1 1 0 (by decide) (-1) n k
  have hf3 : (v*(v^n) + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 1 1 0 (by decide) (1) n k
  have hf4 : (v^2*(v^n) + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (-1) n k
  have hf5 : (v^2*(v^n) + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 2 1 0 (by decide) (1) n k
  have hf6 : (v^3*(v^n)^2 + (-1)) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (-1) n k
  have hf7 : (v^3*(v^n)^2 + 1) ≠ 0 := by
    simpa [pow_mul,Nat.mul_comm,sub_eq_add_neg,add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 3 2 0 (by decide) (1) n k
  rw [upperDenominator5_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hf0 | exact hf1 | exact hf2 | exact hf3 | exact hf4 | exact hf5 | exact hf6 | exact hf7 | norm_num
#print axioms upperDenominator5_ne_at
def upperDenominator6 (v N Y : K) : K := (1)
theorem upperDenominator6_factor (v N Y : K) : upperDenominator6 v N Y = (1) := by
  unfold upperDenominator6
  ring
theorem upperDenominator6_ne_at [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    upperDenominator6 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  rw [upperDenominator6_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | norm_num
#print axioms upperDenominator6_ne_at
end
end JonesRec.Holonomic.PhysicalReductionOffset1BornOriginalGuards811
