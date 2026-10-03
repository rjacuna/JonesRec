import JonesRec.Holonomic.LowerSymmetryFourPoint811

/-! Original negative lower-face coefficients for symmetry rows 8,9,20,21.
The source is the genuine lower32 family, including its finite child. -/
namespace JonesRec.Holonomic.LowerSymmetryFourLower811
open LowerSymmetryFourCoefficients811 LowerSymmetryFourPoint811
open LowerSymmetryFutureSource811 ThirdCoupledSource811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem lower_closed_row (v N : K) (r : Fin 4) (c : Fin 32) :
    SecondSourceLowerBinding811.originalLowerMatrix v N (closedColumn r) c=
      (if c=lowerClosed r then -1 else 0)+
      (if c=lowerOtherClosed r then SecondSourceLower811.mixedFactor v N else 0) := by
  fin_cases r <;> fin_cases c <;>
    simp [SecondSourceLowerBinding811.originalLowerMatrix,
      SecondSourceLowerBinding811.originalLowerIncidentMatrix,
      SecondSourceLowerBinding811.literal_fraction_binding,
      closedColumn,lowerClosed,lowerOtherClosed,finProdFinEquiv,Fin.divNat,Fin.modNat]

theorem lower_top_row (v N : K) (r : Fin 4) (c : Fin 32) :
    SecondSourceLowerBinding811.originalLowerMatrix v N (topColumn r) c=
      (if c=lowerTop r then -1 else 0)+
      (if c=lowerOtherTop r then SecondSourceLower811.mixedFactor v N else 0) := by
  fin_cases r <;> fin_cases c <;>
    simp [SecondSourceLowerBinding811.originalLowerMatrix,
      SecondSourceLowerBinding811.originalLowerIncidentMatrix,
      SecondSourceLowerBinding811.literal_fraction_binding,
      topColumn,lowerTop,lowerOtherTop,finProdFinEquiv,Fin.divNat,Fin.modNat]

theorem actual_lower_closed (v : K) [Ore.QGeneric v] (n k3 : ℕ) (r : Fin 4) :
    closedVolume v n 0 k3 r= -actualLowerFamily32 v n k3 (lowerClosed r)+
      SecondSourceLower811.mixedFactor v (v^n)*actualLowerFamily32 v n k3 (lowerOtherClosed r) := by
  rw [← serialized_closed,SecondSourceLowerBinding811.actual_original_lower]
  simp_rw [Matrix.mulVec,dotProduct,lower_closed_row]
  simp [add_mul,Finset.sum_add_distrib,ite_mul]

theorem actual_lower_top (v : K) [Ore.QGeneric v] (n k3 : ℕ) (r : Fin 4) :
    topVolume v n 0 k3 r= -actualLowerFamily32 v n k3 (lowerTop r)+
      SecondSourceLower811.mixedFactor v (v^n)*actualLowerFamily32 v n k3 (lowerOtherTop r) := by
  rw [← serialized_top,SecondSourceLowerBinding811.actual_original_lower]
  simp_rw [Matrix.mulVec,dotProduct,lower_top_row]
  simp [add_mul,Finset.sum_add_distrib,ite_mul]

theorem initial_scalar_zero (v N : K) : phi v N 1*q0 v=literalValue v N 1 := by
  rw [original_lower_coefficients v N |>.1]
  unfold phi q0 A
  ring

theorem initial_scalar_one (v N : K) (h : LowerSymmetryFourCoefficients811.Regular v N 1) :
    phi v N 1*q1 v N 1=literalValue v N 2 := by
  rw [original_lower_coefficients v N |>.2.1]
  have hp : phi v N 1 = -A v N := by unfold phi A; ring
  rw [hp]
  unfold q1
  rw [hp]
  field_simp [h.color1,h.color3]

theorem actual_initial_primitive (v : K) [Ore.QGeneric v] (n k3 : ℕ) (r : Fin 4) :
    primitive v n 0 k3 r=literalValue v (v^n) 1*closedVolume v n 0 k3 r+
      literalValue v (v^n) 2*topVolume v n 0 k3 r := by
  rw [primitive_formula]
  have ht : regTop v n 0 k3 r=phi v (v^n) 1*topVolume v n 0 k3 r := by
    rw [← regularized_top,← actual_regularized_source v n 0 k3 (by omega),serialized_top]
    simp [phi]
  rw [actual_reg_closed v n 0 k3 (by omega) r,ht]
  simp only [pow_zero,one_pow]
  rw [show q0 v*(phi v (v^n) 1*closedVolume v n 0 k3 r)=
    (phi v (v^n) 1*q0 v)*closedVolume v n 0 k3 r by ring,
    show q1 v (v^n) 1*(phi v (v^n) 1*topVolume v n 0 k3 r)=
    (phi v (v^n) 1*q1 v (v^n) 1)*topVolume v n 0 k3 r by ring]
  rw [initial_scalar_zero,initial_scalar_one v (v^n)
    (by simpa using LowerSymmetryFourCoefficients811.regular_at v n 0 (by omega))]

def originalLowerRow (v N : K) (r : Fin 4) (c : Fin 32) : K :=
  (if c=lowerClosed r then literalValue v N 1 else 0)+
  (if c=lowerTop r then literalValue v N 2 else 0)+
  (if c=lowerOtherClosed r then literalValue v N 4 else 0)+
  (if c=lowerOtherTop r then literalValue v N 5 else 0)

theorem actual_original_lower_contraction (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (r : Fin 4) :
    dotProduct (originalLowerRow v (v^n) r) (actualLowerFamily32 v n k3)=
      -primitive v n 0 k3 r := by
  unfold originalLowerRow dotProduct
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [actual_initial_primitive,actual_lower_closed,actual_lower_top]
  rcases original_lower_coefficients v (v^n) with ⟨h1,h2,h4,h5⟩
  rw [h1,h2,h4,h5]
  have hc := (LowerSymmetryFourCoefficients811.regular_at v n 0 (by omega)).color3
  unfold SecondSourceLower811.mixedFactor
  change _ = _
  rw [show v^6*(v^n)^4-1=C v (v^n) by rfl]
  field_simp [hc]
  ring

#print axioms lower_closed_row
#print axioms lower_top_row
#print axioms actual_lower_closed
#print axioms actual_lower_top
#print axioms initial_scalar_zero
#print axioms initial_scalar_one
#print axioms actual_initial_primitive
#print axioms actual_original_lower_contraction
end
end JonesRec.Holonomic.LowerSymmetryFourLower811
