import JonesRec.Holonomic.ThirdSourceTensorOddRowBank811
namespace JonesRec.Holonomic.ThirdSourceTensorSavedOdd174811
open ThirdSourceTensorOddTransport811 ThirdSourceTensorOddRowBank811
open ThirdSourceTensorOriginalBinding811 ThirdSourceIndex811
open ThirdSourceTensorMomentRows174811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
def numerator0 (v N Z : K) : K := ((1 : K)*v^2*N^2)+((-1 : K)*Z^1)
def denominator0 (v N Z : K) : K := ((1 : K)*v^4*N^2*Z^2)+((-1 : K)*v^4*Z^3)+((-2 : K)*v^2*N^2*Z^1)+((2 : K)*v^2*Z^2)+((1 : K)*N^2)+((-1 : K)*Z^1)
def coefficient0 (v N Z : K) : K := numerator0 v N Z/denominator0 v N Z
def numerator1 (v N Z : K) : K := ((1 : K)*v^12*N^8*Z^1)+((-2 : K)*v^10*N^6*Z^2)+((1 : K)*v^8*N^4*Z^3)
def denominator1 (v N Z : K) : K := ((1 : K)*v^10*N^6*Z^2)+((-1 : K)*v^10*N^4*Z^3)+((-2 : K)*v^8*N^6*Z^1)+((2 : K)*v^8*N^4*Z^2)+((1 : K)*v^6*N^6)+((-1 : K)*v^6*N^4*Z^1)+((-1 : K)*v^4*N^2*Z^2)+((1 : K)*v^4*Z^3)+((2 : K)*v^2*N^2*Z^1)+((-2 : K)*v^2*Z^2)+((-1 : K)*N^2)+((1 : K)*Z^1)
def coefficient1 (v N Z : K) : K := numerator1 v N Z/denominator1 v N Z
def numerator2 (v N Z : K) : K := ((-1 : K)*v^8*N^6*Z^1)+((2 : K)*v^6*N^4*Z^2)+((-1 : K)*v^4*N^2*Z^3)+((1 : K)*v^4*N^4)+((-2 : K)*v^2*N^2*Z^1)+((1 : K)*Z^2)
def denominator2 (v N Z : K) : K := ((1 : K)*v^6*N^4*Z^2)+((-1 : K)*v^6*N^2*Z^3)+((-2 : K)*v^4*N^4*Z^1)+((2 : K)*v^4*N^2*Z^2)+((1 : K)*v^2*N^4)+((-1 : K)*v^2*N^2*Z^1)
def coefficient2 (v N Z : K) : K := numerator2 v N Z/denominator2 v N Z
theorem denominator0_factor (v N Z : K) : denominator0 v N Z=(N^2-Z)*(v^2*Z-1)^2 := by
  unfold denominator0
  ring
theorem denominator1_factor (v N Z : K) : denominator1 v N Z=(v^6*N^4-1)*((N^2-Z)*(v^2*Z-1)^2) := by
  unfold denominator1
  ring
theorem denominator2_factor (v N Z : K) : denominator2 v N Z=N^2*v^2*((N^2-Z)*(v^2*Z-1)^2) := by
  unfold denominator2
  ring
theorem coefficient0_binding (v N Z : K) (h : Regular v N 1 Z)
    :
    coefficient0 v N Z = normalizedLeaf v N Z 0 0*oddFactor v N Z := by
  unfold coefficient0
  rw [denominator0_factor]
  dsimp [numerator0,normalizedLeaf,oddFactor,nodeFlat,leafFlat,ChannelState811.upper,indexFactor]
  field_simp [h.N_ne,h.v_ne,h.x3_ne,h.quantum,h.self,h.interior,h.mixed,h.color3] <;> ring
theorem coefficient1_binding (v N Z : K) (h : Regular v N 1 Z)
    :
    coefficient1 v N Z = normalizedLeaf v N Z 0 1*oddFactor v N Z := by
  unfold coefficient1
  rw [denominator1_factor]
  dsimp [numerator1,normalizedLeaf,oddFactor,nodeFlat,leafFlat,ChannelState811.upper,indexFactor]
  field_simp [h.N_ne,h.v_ne,h.x3_ne,h.quantum,h.self,h.interior,h.mixed,h.color3] <;> ring
theorem coefficient2_binding (v N Z : K) (h : Regular v N 1 Z)
    :
    coefficient2 v N Z = oddFactor v N Z := by
  unfold coefficient2
  rw [denominator2_factor]
  dsimp [numerator2,normalizedLeaf,oddFactor,nodeFlat,leafFlat,ChannelState811.upper,indexFactor]
  field_simp [h.N_ne,h.v_ne,h.x3_ne,h.quantum,h.self,h.interior,h.mixed,h.color3] <;> ring
def savedRow (j : Fin 27) (v N Z : K) (e : Fin 2) : Fin 174 → K :=
  if e=0 then coefficient0 v N Z • selectedBasis (selectedOdd j) 0+
    coefficient1 v N Z • selectedBasis (selectedOdd j) 1
  else coefficient2 v N Z • selectedBasis (selectedOdd j) 1
theorem saved_row_binding (j : Fin 27) (v N Z : K) (e : Fin 2)
    (h : Regular v N 1 Z) (hstep : v^2*N^2-Z ≠ 0) :
    savedRow j v N Z e =
      (normalizedLeaf v N Z e 0*oddFactor v N Z) • selectedBasis (selectedOdd j) 0+
      (normalizedLeaf v N Z e 1*oddFactor v N Z) • selectedBasis (selectedOdd j) 1 := by
  fin_cases e
  · simp [savedRow,coefficient0_binding v N Z h,coefficient1_binding v N Z h]
  · have hl : leafFlat v N Z 1 1 ≠ 0 := by
      change (v^2*N^2-Z)*(v^4*N^2*Z-1)/(N^2*Z*v*(v^2-1)^2) ≠ 0
      exact div_ne_zero (mul_ne_zero hstep h.mixed)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.x3_ne) h.v_ne) (pow_ne_zero _ h.quantum))
    have hz : normalizedLeaf v N Z 1 0 = 0 := by simp [normalizedLeaf,leafFlat,ChannelState811.upper]
    have ho : normalizedLeaf v N Z 1 1 = 1 := by simp [normalizedLeaf,hl]
    simp [savedRow,coefficient2_binding v N Z h,hz,ho]
theorem actual_saved_row (j : Fin 27) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) ((finProdFinEquiv (selectedOdd j,e)).castAdd 44) =
      dotProduct (savedRow j v (v^n) ((v^k3)^2) e) (actualCoupled174 v n k3) := by
  have h : Regular v (v^n) 1 ((v^k3)^2) := by simpa using regular_at v n 0 k3 hk
  have hs : v^2*(v^n)^2-(v^k3)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  rw [saved_row_binding j v (v^n) ((v^k3)^2) e h hs]
  exact actual_future_bank j v n k3 hk e
#print axioms coefficient0_binding
#print axioms coefficient1_binding
#print axioms coefficient2_binding
#print axioms saved_row_binding
#print axioms actual_saved_row
end
end JonesRec.Holonomic.ThirdSourceTensorSavedOdd174811
