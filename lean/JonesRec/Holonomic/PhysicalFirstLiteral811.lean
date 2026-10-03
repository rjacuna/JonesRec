import JonesRec.Holonomic.PhysicalColorCompact811

/-! Literal nested firstC44 physical fractions. The three distinct original
expressions and their36-coordinate pattern are retained; all coefficient
cancellations are proved in the kernel before applying actual source laws. -/
namespace JonesRec.Holonomic.PhysicalFirstLiteral811
open QSeries QSeries.RacahNewton FirstAxisColorOne811 PhysicalColorCompact811 ChannelState811Rational
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def numerator0_0 (v N Z : K) : K :=
  (-1 : K)*Z^1 + (1 : K)*v^2*N^2 + (1 : K)*v^2*N^2*Z^1 + (-1 : K)*v^4*N^4

def denominator0_0 (v N Z : K) : K :=
  (1 : K)*v^8*N^6 + (-1 : K)*v^12*N^8 + (-1 : K)*v^12*N^8*Z^1 + (1 : K)*v^16*N^10*Z^1

def numerator0_1 (v N Z : K) : K :=
  (1 : K)*Z^1 + (-1 : K)*v^2*N^2 + (-1 : K)*v^2*N^2*Z^1 + (1 : K)*v^4*N^4

def denominator0_1 (v N Z : K) : K :=
  (1 : K)*v^10*N^8 + (-1 : K)*v^14*N^10 + (-1 : K)*v^14*N^10*Z^1 + (1 : K)*v^18*N^12*Z^1

theorem denominator0_0_factor (v N Z : K) :
  denominator0_0 v N Z = v^8*N^6*(v^4*N^2-1)*(v^4*N^2*Z-1) := by
  unfold denominator0_0
  ring

theorem denominator0_1_factor (v N Z : K) :
  denominator0_1 v N Z = v^10*N^8*(v^4*N^2-1)*(v^4*N^2*Z-1) := by
  unfold denominator0_1
  ring

def original0 (v N Y Z : K) : K :=
  (numerator0_0 v N Z / denominator0_0 v N Z +
    (numerator0_1 v N Z / denominator0_1 v N Z)*Y)/(-1/(v^4*N^2)+Y)

theorem original0_eq (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hT : v^4*N^2-1 ≠ 0) (hC : v^6*N^4-1 ≠ 0)
    (hY : v^4*N^2*Y-1 ≠ 0) (hZ : v^4*N^2*Z-1 ≠ 0) :
    original0 v N Y Z = remainingColor v N Y Z * c0 v N := by
  have ha : v^4*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  have hd : Y-(v^4*N^2)⁻¹ ≠ 0 := by
    intro h
    apply hY
    rw [sub_eq_zero.mp h,mul_inv_cancel₀ ha,sub_self]
  have hd' : -(v^4*N^2)⁻¹+Y ≠ 0 := by convert hd using 1 <;> ring
  have hYZ : 1-v^4*N^2*Z-v^4*N^2*Y+v^8*N^4*Z*Y ≠ 0 := by
    convert mul_ne_zero hZ hY using 1 <;> ring
  unfold original0
  rw [denominator0_0_factor,denominator0_1_factor]
  unfold numerator0_0 numerator0_1 remainingColor colorEdge c0
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hT,hC,hY,hZ,ha,hd,hd',hYZ]
  all_goals ring_nf at hYZ hY hZ hT hC ⊢
  all_goals field_simp [hYZ,hY,hZ,hT,hC]
  all_goals ring

def numerator1_0 (v N Z : K) : K :=
  (-1 : K)*Z^1 + (1 : K)*v^2*N^2 + (1 : K)*v^2*N^2*Z^1 + (-1 : K)*v^4*N^4 + (1 : K)*v^6*N^4*Z^1 + (-1 : K)*v^8*N^6 + (-1 : K)*v^8*N^6*Z^1 + (1 : K)*v^10*N^8

def denominator1_0 (v N Z : K) : K :=
  (1 : K)*v^12*N^8 + (-1 : K)*v^16*N^10 + (-1 : K)*v^16*N^10*Z^1 + (1 : K)*v^20*N^12*Z^1

def numerator1_1 (v N Z : K) : K :=
  (1 : K)*Z^1 + (-1 : K)*v^2*N^2 + (-1 : K)*v^2*N^2*Z^1 + (1 : K)*v^4*N^4 + (-1 : K)*v^6*N^4*Z^1 + (1 : K)*v^8*N^6 + (1 : K)*v^8*N^6*Z^1 + (-1 : K)*v^10*N^8

def denominator1_1 (v N Z : K) : K :=
  (1 : K)*v^14*N^10 + (-1 : K)*v^18*N^12 + (-1 : K)*v^18*N^12*Z^1 + (1 : K)*v^22*N^14*Z^1

theorem denominator1_0_factor (v N Z : K) :
  denominator1_0 v N Z = v^12*N^8*(v^4*N^2-1)*(v^4*N^2*Z-1) := by
  unfold denominator1_0
  ring

theorem denominator1_1_factor (v N Z : K) :
  denominator1_1 v N Z = v^14*N^10*(v^4*N^2-1)*(v^4*N^2*Z-1) := by
  unfold denominator1_1
  ring

def original1 (v N Y Z : K) : K :=
  (numerator1_0 v N Z / denominator1_0 v N Z +
    (numerator1_1 v N Z / denominator1_1 v N Z)*Y)/(-1/(v^4*N^2)+Y)

theorem original1_eq (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hT : v^4*N^2-1 ≠ 0) (hC : v^6*N^4-1 ≠ 0)
    (hY : v^4*N^2*Y-1 ≠ 0) (hZ : v^4*N^2*Z-1 ≠ 0) :
    original1 v N Y Z = remainingColor v N Y Z * c1 v N := by
  have ha : v^4*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  have hd : Y-(v^4*N^2)⁻¹ ≠ 0 := by
    intro h
    apply hY
    rw [sub_eq_zero.mp h,mul_inv_cancel₀ ha,sub_self]
  have hd' : -(v^4*N^2)⁻¹+Y ≠ 0 := by convert hd using 1 <;> ring
  have hYZ : 1-v^4*N^2*Z-v^4*N^2*Y+v^8*N^4*Z*Y ≠ 0 := by
    convert mul_ne_zero hZ hY using 1 <;> ring
  unfold original1
  rw [denominator1_0_factor,denominator1_1_factor]
  rw [residue_exported v N hv hN]
  unfold numerator1_0 numerator1_1 remainingColor colorEdge
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hT,hC,hY,hZ,ha,hd,hd',hYZ]
  all_goals ring_nf at hYZ hY hZ hT hC ⊢
  all_goals field_simp [hYZ,hY,hZ,hT,hC]
  all_goals ring

def numerator2_0 (v N Z : K) : K :=
  (-1 : K)*Z^1 + (1 : K)*v^2*Z^1 + (1 : K)*v^2*N^2 + (1 : K)*v^2*N^2*Z^1 + (-1 : K)*v^4*N^2 + (-1 : K)*v^4*N^2*Z^1 + (-1 : K)*v^4*N^4 + (1 : K)*v^6*N^4

def denominator2_0 (v N Z : K) : K :=
  (-1 : K)*v^3*N^2 + (1 : K)*v^7*N^4 + (1 : K)*v^7*N^4*Z^1 + (1 : K)*v^9*N^6 + (-1 : K)*v^11*N^6*Z^1 + (-1 : K)*v^13*N^8 + (-1 : K)*v^13*N^8*Z^1 + (1 : K)*v^17*N^10*Z^1

def numerator2_1 (v N Z : K) : K :=
  (1 : K)*Z^1 + (-1 : K)*v^2*Z^1 + (-1 : K)*v^2*N^2 + (-1 : K)*v^2*N^2*Z^1 + (1 : K)*v^4*N^2 + (1 : K)*v^4*N^2*Z^1 + (1 : K)*v^4*N^4 + (-1 : K)*v^6*N^4

def denominator2_1 (v N Z : K) : K :=
  (-1 : K)*v^5*N^4 + (1 : K)*v^9*N^6 + (1 : K)*v^9*N^6*Z^1 + (1 : K)*v^11*N^8 + (-1 : K)*v^13*N^8*Z^1 + (-1 : K)*v^15*N^10 + (-1 : K)*v^15*N^10*Z^1 + (1 : K)*v^19*N^12*Z^1

theorem denominator2_0_factor (v N Z : K) :
  denominator2_0 v N Z = v^3*N^2*(v^4*N^2-1)*(v^6*N^4-1)*(v^4*N^2*Z-1) := by
  unfold denominator2_0
  ring

theorem denominator2_1_factor (v N Z : K) :
  denominator2_1 v N Z = v^5*N^4*(v^4*N^2-1)*(v^6*N^4-1)*(v^4*N^2*Z-1) := by
  unfold denominator2_1
  ring

def original2 (v N Y Z : K) : K :=
  (numerator2_0 v N Z / denominator2_0 v N Z +
    (numerator2_1 v N Z / denominator2_1 v N Z)*Y)/(-1/(v^4*N^2)+Y)

theorem original2_eq (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hT : v^4*N^2-1 ≠ 0) (hC : v^6*N^4-1 ≠ 0)
    (hY : v^4*N^2*Y-1 ≠ 0) (hZ : v^4*N^2*Z-1 ≠ 0) :
    original2 v N Y Z = commonChild v N Y Z := by
  have ha : v^4*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  have hd : Y-(v^4*N^2)⁻¹ ≠ 0 := by
    intro h
    apply hY
    rw [sub_eq_zero.mp h,mul_inv_cancel₀ ha,sub_self]
  have hd' : -(v^4*N^2)⁻¹+Y ≠ 0 := by convert hd using 1 <;> ring
  have hYZ : 1-v^4*N^2*Z-v^4*N^2*Y+v^8*N^4*Z*Y ≠ 0 := by
    convert mul_ne_zero hZ hY using 1 <;> ring
  unfold original2
  rw [denominator2_0_factor,denominator2_1_factor]
  unfold numerator2_0 numerator2_1 commonChild colorEdge
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hT,hC,hY,hZ,ha,hd,hd',hYZ]
  all_goals ring_nf at hYZ hY hZ hT hC ⊢
  all_goals field_simp [hYZ,hY,hZ,hT,hC]
  all_goals ring

def originalRow (v N Y Z : K) (it : Fin 11 × Fin 4) : K :=
  match it.1.val with
  | 0 | 2 | 4 | 7 => original0 v N Y Z
  | 1 | 3 | 5 | 8 => original1 v N Y Z
  | 10 => original2 v N Y Z
  | _ => 0

theorem actual_row_coefficients (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    originalRow v (v^n) ((v^k2)^2) ((v^k3)^2) =
      firstRow v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hY := (ThirdEndpointSource811.original_shape_denominators v n k2).1
  have hZ := (ThirdEndpointSource811.original_shape_denominators v n k3).1
  have h0 := original0_eq v (v^n) ((v^k2)^2) ((v^k3)^2) hv hN hT hC hY hZ
  have h1 := original1_eq v (v^n) ((v^k2)^2) ((v^k3)^2) hv hN hT hC hY hZ
  have h2 := original2_eq v (v^n) ((v^k2)^2) ((v^k3)^2) hv hN hT hC hY hZ
  funext it
  rcases it with ⟨i,t⟩
  fin_cases i <;> simp [originalRow,firstRow,PhysicalFirstColor811.firstCoefficients,h0,h1,h2]

theorem actual_source_row (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2≤n) (h3 : k3≤n) :
    (∑ k1 ∈ Finset.range (n+2), TwistedSource811.scale v (n+1)*
      ChannelNetwork811.term v (n+1) k1 k2 k3) =
      dotProduct (originalRow v (v^n) ((v^k2)^2) ((v^k3)^2))
        (ThirdEndpointSource811.source44 v n k2 k3) := by
  rw [actual_row_coefficients]
  exact PhysicalColorCompact811.actual_first_source_row v n k2 k3 h2 h3

#print axioms denominator0_0_factor
#print axioms denominator0_1_factor
#print axioms original0_eq
#print axioms denominator1_0_factor
#print axioms denominator1_1_factor
#print axioms original1_eq
#print axioms denominator2_0_factor
#print axioms denominator2_1_factor
#print axioms original2_eq
#print axioms actual_row_coefficients
#print axioms actual_source_row
end
end JonesRec.Holonomic.PhysicalFirstLiteral811
