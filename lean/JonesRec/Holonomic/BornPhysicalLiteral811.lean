import JonesRec.Holonomic.BornColorCompact811

/-! The original literal bornC11 physical row, including all signed raw
polynomial pairs. Exact products and rational cancellation are kernel proved
before binding the row to the actual defining finite born source. -/
namespace JonesRec.Holonomic.BornPhysicalLiteral811
open QSeries QSeries.RacahNewton BornColorCompact811 FirstAxisColorOne811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def numerator0 (v N Y : K) : K :=
  (1 : K)*Y^1 + (-1 : K)*v^2*N^2 + (-1 : K)*v^2*N^2*Y^1 + (1 : K)*v^4*N^2*Y^1 + (1 : K)*v^4*N^4 + (-1 : K)*v^6*N^4 + (-1 : K)*v^6*N^4*Y^1 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4*Y^1 + (2 : K)*v^12*N^6 + (2 : K)*v^12*N^6*Y^1 + (-2 : K)*v^14*N^6*Y^1 + (-2 : K)*v^14*N^8 + (2 : K)*v^16*N^8 + (2 : K)*v^16*N^8*Y^1 + (-2 : K)*v^18*N^10 + (1 : K)*v^20*N^8*Y^1 + (-1 : K)*v^22*N^10 + (-1 : K)*v^22*N^10*Y^1 + (1 : K)*v^24*N^10*Y^1 + (1 : K)*v^24*N^12 + (-1 : K)*v^26*N^12 + (-1 : K)*v^26*N^12*Y^1 + (1 : K)*v^28*N^14

theorem numerator0_factor (v N Y : K) :
  numerator0 v N Y = (1 : K)*(v^2*N^2-1)^1*(v^4*N^2+1)^1*(v^10*N^4-1)^2*(v^2*N^2-Y)^1 := by
  unfold numerator0
  ring

def denominator0 (v N Y : K) : K :=
  (-1 : K)*v^18*N^10*Y^1 + (1 : K)*v^22*N^12 + (2 : K)*v^22*N^12*Y^1 + (1 : K)*v^24*N^14*Y^1 + (-2 : K)*v^26*N^14 + (-1 : K)*v^26*N^14*Y^1 + (-1 : K)*v^28*N^16 + (-2 : K)*v^28*N^16*Y^1 + (1 : K)*v^30*N^16 + (2 : K)*v^32*N^18 + (1 : K)*v^32*N^18*Y^1 + (-1 : K)*v^36*N^20

theorem denominator0_factor (v N Y : K) :
  denominator0 v N Y = (-1 : K)*v^18*N^10*(v^4*N^2-1)^2*(v^6*N^4-1)^1*(v^4*N^2-Y)^1 := by
  unfold denominator0
  ring

def original0 (v N Y : K) : K := numerator0 v N Y / denominator0 v N Y

theorem original0_eq (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hT : v^4*N^2-1 ≠ 0) (hC : v^6*N^4-1 ≠ 0)
    (hP : v^4*N^2-Y ≠ 0) : original0 v N Y = outside v N Y * v * c0 v N := by
  unfold original0
  rw [numerator0_factor,denominator0_factor]
  unfold outside c0
  simp only [pow_one,zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hT,hC,hP] <;> ring

def numerator1 (v N Y : K) : K :=
  (-1 : K)*Y^1 + (1 : K)*v^2*N^2 + (1 : K)*v^2*N^2*Y^1 + (-1 : K)*v^4*N^2*Y^1 + (-1 : K)*v^4*N^4 + (1 : K)*v^6*N^4 + (1 : K)*v^6*N^4*Y^1 + (-1 : K)*v^8*N^6 + (2 : K)*v^10*N^4*Y^1 + (-2 : K)*v^12*N^6 + (-2 : K)*v^12*N^6*Y^1 + (2 : K)*v^14*N^6*Y^1 + (2 : K)*v^14*N^8 + (-2 : K)*v^16*N^8 + (-2 : K)*v^16*N^8*Y^1 + (2 : K)*v^18*N^10 + (-1 : K)*v^20*N^8*Y^1 + (1 : K)*v^22*N^10 + (1 : K)*v^22*N^10*Y^1 + (-1 : K)*v^24*N^10*Y^1 + (-1 : K)*v^24*N^12 + (1 : K)*v^26*N^12 + (1 : K)*v^26*N^12*Y^1 + (-1 : K)*v^28*N^14

theorem numerator1_factor (v N Y : K) :
  numerator1 v N Y = (-1 : K)*(v^2*N^2-1)^1*(v^4*N^2+1)^1*(v^10*N^4-1)^2*(v^2*N^2-Y)^1 := by
  unfold numerator1
  ring

def denominator1 (v N Y : K) : K :=
  (1 : K)*v^22*N^12*Y^1 + (-1 : K)*v^26*N^14 + (-2 : K)*v^26*N^14*Y^1 + (2 : K)*v^30*N^16 + (1 : K)*v^30*N^16*Y^1 + (-1 : K)*v^34*N^18

theorem denominator1_factor (v N Y : K) :
  denominator1 v N Y = (-1 : K)*v^22*N^12*(v^4*N^2-1)^2*(v^4*N^2-Y)^1 := by
  unfold denominator1
  ring

def original1 (v N Y : K) : K := numerator1 v N Y / denominator1 v N Y

theorem original1_eq (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hT : v^4*N^2-1 ≠ 0) (hC : v^6*N^4-1 ≠ 0)
    (hP : v^4*N^2-Y ≠ 0) : original1 v N Y = outside v N Y * v * c1 v N := by
  unfold original1
  rw [numerator1_factor,denominator1_factor]
  rw [residue_exported v N hv hN]
  unfold outside
  simp only [pow_one,zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hT,hC,hP] <;> ring

def numerator2 (v N Y : K) : K :=
  (1 : K)*Y^1 + (-1 : K)*v^2*Y^1 + (-1 : K)*v^2*N^2 + (-1 : K)*v^2*N^2*Y^1 + (1 : K)*v^4*N^2 + (2 : K)*v^4*N^2*Y^1 + (1 : K)*v^4*N^4 + (-1 : K)*v^6*N^2*Y^1 + (-2 : K)*v^6*N^4 + (-1 : K)*v^6*N^4*Y^1 + (1 : K)*v^8*N^4 + (1 : K)*v^8*N^4*Y^1 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4*Y^1 + (-1 : K)*v^10*N^6 + (2 : K)*v^12*N^4*Y^1 + (2 : K)*v^12*N^6 + (2 : K)*v^12*N^6*Y^1 + (-2 : K)*v^14*N^6 + (-4 : K)*v^14*N^6*Y^1 + (-2 : K)*v^14*N^8 + (2 : K)*v^16*N^6*Y^1 + (4 : K)*v^16*N^8 + (2 : K)*v^16*N^8*Y^1 + (-2 : K)*v^18*N^8 + (-2 : K)*v^18*N^8*Y^1 + (-2 : K)*v^18*N^10 + (1 : K)*v^20*N^8*Y^1 + (2 : K)*v^20*N^10 + (-1 : K)*v^22*N^8*Y^1 + (-1 : K)*v^22*N^10 + (-1 : K)*v^22*N^10*Y^1 + (1 : K)*v^24*N^10 + (2 : K)*v^24*N^10*Y^1 + (1 : K)*v^24*N^12 + (-1 : K)*v^26*N^10*Y^1 + (-2 : K)*v^26*N^12 + (-1 : K)*v^26*N^12*Y^1 + (1 : K)*v^28*N^12 + (1 : K)*v^28*N^12*Y^1 + (1 : K)*v^28*N^14 + (-1 : K)*v^30*N^14

theorem numerator2_factor (v N Y : K) :
  numerator2 v N Y = (-1 : K)*(v^2-1)^1*(v^2*N^2-1)^1*(v^4*N^2+1)^1*(v^10*N^4-1)^2*(v^2*N^2-Y)^1 := by
  unfold numerator2
  ring

def denominator2 (v N Y : K) : K :=
  (1 : K)*v^13*N^6*Y^1 + (-1 : K)*v^17*N^8 + (-2 : K)*v^17*N^8*Y^1 + (-2 : K)*v^19*N^10*Y^1 + (2 : K)*v^21*N^10 + (1 : K)*v^21*N^10*Y^1 + (2 : K)*v^23*N^12 + (4 : K)*v^23*N^12*Y^1 + (-1 : K)*v^25*N^12 + (1 : K)*v^25*N^14*Y^1 + (-4 : K)*v^27*N^14 + (-2 : K)*v^27*N^14*Y^1 + (-1 : K)*v^29*N^16 + (-2 : K)*v^29*N^16*Y^1 + (2 : K)*v^31*N^16 + (2 : K)*v^33*N^18 + (1 : K)*v^33*N^18*Y^1 + (-1 : K)*v^37*N^20

theorem denominator2_factor (v N Y : K) :
  denominator2 v N Y = (-1 : K)*v^13*N^6*(v^4*N^2-1)^2*(v^6*N^4-1)^2*(v^4*N^2-Y)^1 := by
  unfold denominator2
  ring

def original2 (v N Y : K) : K := numerator2 v N Y / denominator2 v N Y

theorem original2_eq (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hT : v^4*N^2-1 ≠ 0) (hC : v^6*N^4-1 ≠ 0)
    (hP : v^4*N^2-Y ≠ 0) : original2 v N Y = outside v N Y * (v^2*N^2*(v^2-1)/(v^6*N^4-1)) := by
  unfold original2
  rw [numerator2_factor,denominator2_factor]
  unfold outside
  simp only [pow_one,zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hT,hC,hP] <;> ring

def originalRow (v N Y : K) (i : Fin 11) : K :=
  match i.val with
  | 0 | 2 | 4 | 7 => original0 v N Y
  | 1 | 3 | 5 | 8 => original1 v N Y
  | 10 => original2 v N Y
  | _ => 0

theorem actual_row_coefficients (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    originalRow v (v^n) ((v^k)^2) = row v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hP : v^4*(v^n)^2-(v^k)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  have h0 := original0_eq v (v^n) ((v^k)^2) hv hN hT hC hP
  have h1 := original1_eq v (v^n) ((v^k)^2) hv hN hT hC hP
  have h2 := original2_eq v (v^n) ((v^k)^2) hv hN hT hC hP
  funext i
  fin_cases i <;> simp [originalRow,row,PhysicalFirstColor811.firstCoefficients,h0,h1,h2]

theorem actual_source_row (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    ThirdEndpointSource811.born3Source v (n+1) k 0 =
      dotProduct (originalRow v (v^n) ((v^k)^2)) (ThirdEndpointSource811.born3Source v n k) := by
  rw [actual_row_coefficients v n k hk]
  exact BornColorCompact811.actual_source_row v n k hk

#print axioms numerator0_factor
#print axioms denominator0_factor
#print axioms original0_eq
#print axioms numerator1_factor
#print axioms denominator1_factor
#print axioms original1_eq
#print axioms numerator2_factor
#print axioms denominator2_factor
#print axioms original2_eq
#print axioms actual_row_coefficients
#print axioms actual_source_row
end
end JonesRec.Holonomic.BornPhysicalLiteral811
