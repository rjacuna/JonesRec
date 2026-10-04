import JonesRec.Skein.K811Color2FirstAxisIncidentFlat811
import JonesRec.Skein.K811Color2FirstAxisFactorDomain811
/-! Literal M1 from bundle SHA256 90f758921a08bd2895ad7765eaab4dcd63d9f759f05f9482563bbc867523a5b4.
No new physical readout is computed. All first-pair coordinates are retained. -/
namespace JonesRec.Skein.K811Color2FirstAxisSavedIncident811
open K811Color2FirstAxisIncidentFlat811 K811Color2FirstAxisFactorDomain811
open Holonomic.Boundary13State811 (tailBits)
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def numerator00 (v N X Y : K) : K := (-1 : K) * v^2 * N^2 * X^1 + (1 : K) * v^4 * N^2 * X^2 * Y^1
def denominator00 (v N X Y : K) : K := (-1 : K) * X^1 + (1 : K) * N^2 + (1 : K) * v^4 * N^2 * X^2 + (-1 : K) * v^4 * N^4 * X^1
def numerator01 (v N X Y : K) : K := (1 : K) * v^6 * N^2 * X^3 * Y^1 + (-1 : K) * v^8 * N^4 * X^2 * Y^1 + (-1 : K) * v^8 * N^4 * X^3 + (-1 : K) * v^8 * N^4 * X^3 * Y^1 + (1 : K) * v^10 * N^6 * X^2 + (1 : K) * v^10 * N^6 * X^2 * Y^1 + (1 : K) * v^10 * N^6 * X^3 + (-1 : K) * v^12 * N^8 * X^2
def denominator01 (v N X Y : K) : K := (1 : K) * X^1 + (-1 : K) * N^2 + (-1 : K) * v^2 * X^2 + (1 : K) * v^2 * N^2 * X^1 + (-1 : K) * v^4 * N^2 * X^2 + (1 : K) * v^4 * N^4 * X^1 + (1 : K) * v^6 * N^2 * X^3 + (-1 : K) * v^6 * N^4 * X^1 + (-1 : K) * v^6 * N^4 * X^2 + (1 : K) * v^6 * N^6 + (1 : K) * v^8 * N^4 * X^2 + (-1 : K) * v^8 * N^6 * X^1 + (1 : K) * v^10 * N^6 * X^2 + (-1 : K) * v^10 * N^8 * X^1 + (-1 : K) * v^12 * N^6 * X^3 + (1 : K) * v^12 * N^8 * X^2
def numerator02 (v N X Y : K) : K := (1 : K) * X^1 + (-1 : K) * v^2 * X^2 * Y^1 + (-1 : K) * v^2 * N^2 + (-1 : K) * v^2 * N^2 * X^1 + (1 : K) * v^4 * N^2 * X^1 * Y^1 + (1 : K) * v^4 * N^2 * X^2 * Y^1 + (1 : K) * v^4 * N^4 + (-1 : K) * v^6 * N^4 * X^1 * Y^1
def denominator02 (v N X Y : K) : K := (-1 : K) * X^1 + (1 : K) * N^2 + (1 : K) * v^2 * X^2 + (-1 : K) * v^2 * N^2 * X^1 + (1 : K) * v^4 * N^2 * X^2 + (-1 : K) * v^4 * N^4 * X^1 + (-1 : K) * v^6 * N^2 * X^3 + (1 : K) * v^6 * N^4 * X^1 + (1 : K) * v^6 * N^4 * X^2 + (-1 : K) * v^6 * N^6 + (-1 : K) * v^8 * N^4 * X^2 + (1 : K) * v^8 * N^6 * X^1 + (-1 : K) * v^10 * N^6 * X^2 + (1 : K) * v^10 * N^8 * X^1 + (1 : K) * v^12 * N^6 * X^3 + (-1 : K) * v^12 * N^8 * X^2
def numerator03 (v N X Y : K) : K := (-1 : K) * v^4 * X^3 * Y^1 + (2 : K) * v^6 * N^2 * X^2 * Y^1 + (1 : K) * v^6 * N^2 * X^3 + (2 : K) * v^6 * N^2 * X^3 * Y^1 + (-1 : K) * v^8 * N^4 * X^1 * Y^1 + (-2 : K) * v^8 * N^4 * X^2 + (-4 : K) * v^8 * N^4 * X^2 * Y^1 + (-2 : K) * v^8 * N^4 * X^3 + (-1 : K) * v^8 * N^4 * X^3 * Y^1 + (1 : K) * v^10 * N^6 * X^1 + (2 : K) * v^10 * N^6 * X^1 * Y^1 + (4 : K) * v^10 * N^6 * X^2 + (2 : K) * v^10 * N^6 * X^2 * Y^1 + (1 : K) * v^10 * N^6 * X^3 + (-2 : K) * v^12 * N^8 * X^1 + (-1 : K) * v^12 * N^8 * X^1 * Y^1 + (-2 : K) * v^12 * N^8 * X^2 + (1 : K) * v^14 * N^10 * X^1
def denominator03 (v N X Y : K) : K := (1 : K) * X^1 + (-1 : K) * N^2 + (-2 : K) * v^2 * X^2 + (2 : K) * v^2 * N^2 * X^1 + (1 : K) * v^4 * X^3 + (-2 : K) * v^4 * N^2 * X^2 + (1 : K) * v^4 * N^4 * X^1 + (2 : K) * v^6 * N^2 * X^3 + (-2 : K) * v^6 * N^4 * X^1 + (-2 : K) * v^6 * N^4 * X^2 + (2 : K) * v^6 * N^6 + (-1 : K) * v^8 * N^2 * X^4 + (4 : K) * v^8 * N^4 * X^2 + (1 : K) * v^8 * N^4 * X^3 + (-4 : K) * v^8 * N^6 * X^1 + (-2 : K) * v^10 * N^4 * X^3 + (4 : K) * v^10 * N^6 * X^2 + (-2 : K) * v^10 * N^8 * X^1 + (-4 : K) * v^12 * N^6 * X^3 + (1 : K) * v^12 * N^8 * X^1 + (4 : K) * v^12 * N^8 * X^2 + (-1 : K) * v^12 * N^10 + (2 : K) * v^14 * N^6 * X^4 + (-2 : K) * v^14 * N^8 * X^2 + (-2 : K) * v^14 * N^8 * X^3 + (2 : K) * v^14 * N^10 * X^1 + (1 : K) * v^16 * N^8 * X^3 + (-2 : K) * v^16 * N^10 * X^2 + (1 : K) * v^16 * N^12 * X^1 + (2 : K) * v^18 * N^10 * X^3 + (-2 : K) * v^18 * N^12 * X^2 + (-1 : K) * v^20 * N^10 * X^4 + (1 : K) * v^20 * N^12 * X^3
def numerator10 (v N X Y : K) : K := (0 : K)
def denominator10 (v N X Y : K) : K := (1 : K)
def numerator11 (v N X Y : K) : K := (-1 : K) * X^2 + (1 : K) * v^2 * N^2 * X^1
def denominator11 (v N X Y : K) : K := (1 : K) * X^1 + (-1 : K) * N^2 + (-1 : K) * v^2 * X^2 + (1 : K) * v^2 * N^2 * X^1
def numerator12 (v N X Y : K) : K := (0 : K)
def denominator12 (v N X Y : K) : K := (1 : K)
def numerator13 (v N X Y : K) : K := (-1 : K) * X^2 + (2 : K) * v^2 * N^2 * X^1 + (1 : K) * v^2 * N^2 * X^2 + (-1 : K) * v^4 * N^4 + (-2 : K) * v^4 * N^4 * X^1 + (1 : K) * v^6 * N^6
def denominator13 (v N X Y : K) : K := (-1 : K) * v^2 * N^2 * X^1 + (1 : K) * v^2 * N^4 + (2 : K) * v^4 * N^2 * X^2 + (-2 : K) * v^4 * N^4 * X^1 + (-1 : K) * v^6 * N^2 * X^3 + (1 : K) * v^6 * N^4 * X^2 + (1 : K) * v^8 * N^6 * X^1 + (-1 : K) * v^8 * N^8 + (-2 : K) * v^10 * N^6 * X^2 + (2 : K) * v^10 * N^8 * X^1 + (1 : K) * v^12 * N^6 * X^3 + (-1 : K) * v^12 * N^8 * X^2
def numerator20 (v N X Y : K) : K := (0 : K)
def denominator20 (v N X Y : K) : K := (1 : K)
def numerator21 (v N X Y : K) : K := (0 : K)
def denominator21 (v N X Y : K) : K := (1 : K)
def numerator22 (v N X Y : K) : K := (-1 : K) * X^1 + (1 : K) * v^2 * X^2 * Y^1 + (1 : K) * v^2 * N^2 + (-1 : K) * v^4 * N^2 * X^1 * Y^1
def denominator22 (v N X Y : K) : K := (-1 : K) * X^1 + (1 : K) * N^2 + (1 : K) * v^2 * X^2 + (-1 : K) * v^2 * N^2 * X^1
def numerator23 (v N X Y : K) : K := (-1 : K) * v^4 * X^3 * Y^1 + (2 : K) * v^6 * N^2 * X^2 * Y^1 + (1 : K) * v^6 * N^2 * X^3 + (1 : K) * v^6 * N^2 * X^3 * Y^1 + (-1 : K) * v^8 * N^4 * X^1 * Y^1 + (-2 : K) * v^8 * N^4 * X^2 + (-2 : K) * v^8 * N^4 * X^2 * Y^1 + (-1 : K) * v^8 * N^4 * X^3 + (1 : K) * v^10 * N^6 * X^1 + (1 : K) * v^10 * N^6 * X^1 * Y^1 + (2 : K) * v^10 * N^6 * X^2 + (-1 : K) * v^12 * N^8 * X^1
def denominator23 (v N X Y : K) : K := (-1 : K) * X^1 + (1 : K) * N^2 + (2 : K) * v^2 * X^2 + (-2 : K) * v^2 * N^2 * X^1 + (-1 : K) * v^4 * X^3 + (1 : K) * v^4 * N^2 * X^2 + (1 : K) * v^6 * N^4 * X^1 + (-1 : K) * v^6 * N^6 + (-2 : K) * v^8 * N^4 * X^2 + (2 : K) * v^8 * N^6 * X^1 + (1 : K) * v^10 * N^4 * X^3 + (-1 : K) * v^10 * N^6 * X^2
def numerator30 (v N X Y : K) : K := (0 : K)
def denominator30 (v N X Y : K) : K := (1 : K)
def numerator31 (v N X Y : K) : K := (0 : K)
def denominator31 (v N X Y : K) : K := (1 : K)
def numerator32 (v N X Y : K) : K := (0 : K)
def denominator32 (v N X Y : K) : K := (1 : K)
def numerator33 (v N X Y : K) : K := (1 : K) * X^2 + (-2 : K) * v^2 * N^2 * X^1 + (-1 : K) * v^4 * N^2 * X^3 + (1 : K) * v^4 * N^4 + (2 : K) * v^6 * N^4 * X^2 + (-1 : K) * v^8 * N^6 * X^1
def denominator33 (v N X Y : K) : K := (-1 : K) * v^2 * N^2 * X^1 + (1 : K) * v^2 * N^4 + (2 : K) * v^4 * N^2 * X^2 + (-2 : K) * v^4 * N^4 * X^1 + (-1 : K) * v^6 * N^2 * X^3 + (1 : K) * v^6 * N^4 * X^2
def numerator (v N X Y : K) : Matrix (Fin 4) (Fin 4) K := ![![numerator00 v N X Y, numerator01 v N X Y, numerator02 v N X Y, numerator03 v N X Y], ![numerator10 v N X Y, numerator11 v N X Y, numerator12 v N X Y, numerator13 v N X Y], ![numerator20 v N X Y, numerator21 v N X Y, numerator22 v N X Y, numerator23 v N X Y], ![numerator30 v N X Y, numerator31 v N X Y, numerator32 v N X Y, numerator33 v N X Y]]
def denominator (v N X Y : K) : Matrix (Fin 4) (Fin 4) K := ![![denominator00 v N X Y, denominator01 v N X Y, denominator02 v N X Y, denominator03 v N X Y], ![denominator10 v N X Y, denominator11 v N X Y, denominator12 v N X Y, denominator13 v N X Y], ![denominator20 v N X Y, denominator21 v N X Y, denominator22 v N X Y, denominator23 v N X Y], ![denominator30 v N X Y, denominator31 v N X Y, denominator32 v N X Y, denominator33 v N X Y]]
def savedIncident (v N X Y : K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => numerator v N X Y i j / denominator v N X Y i j
theorem denominator_nonzero (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) (i j : Fin 4) :
    denominator v N X Y i j ≠ 0 := by
  fin_cases i <;> fin_cases j
  · change denominator00 v N X Y ≠ 0
    have he : denominator00 v N X Y = (1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 0)^1 := by
      simp [denominator00,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 1 (hF 0)))
  · change denominator01 v N X Y ≠ 0
    have he : denominator01 v N X Y = (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 0)^1 := by
      simp [denominator01,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 1 (hF 4))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 0)))
  · change denominator02 v N X Y ≠ 0
    have he : denominator02 v N X Y = (1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 * (factorValue v N X Y 0)^1 := by
      simp [denominator02,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 1 (hF 4))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6))) (pow_ne_zero 1 (hF 0)))
  · change denominator03 v N X Y ≠ 0
    have he : denominator03 v N X Y = (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^2 * (factorValue v N X Y 6)^2 * (factorValue v N X Y 0)^1 := by
      simp [denominator03,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 2 (hF 5))) (pow_ne_zero 2 (hF 6))) (pow_ne_zero 1 (hF 0)))
  · change denominator10 v N X Y ≠ 0
    have he : denominator10 v N X Y = (1 : K) := by
      simp [denominator10] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change denominator11 v N X Y ≠ 0
    have he : denominator11 v N X Y = (-1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1 := by
      simp [denominator11,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 1 (hF 4)))
  · change denominator12 v N X Y ≠ 0
    have he : denominator12 v N X Y = (1 : K) := by
      simp [denominator12] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change denominator13 v N X Y ≠ 0
    have he : denominator13 v N X Y = (1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 := by
      simp [denominator13,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6)))
  · change denominator20 v N X Y ≠ 0
    have he : denominator20 v N X Y = (1 : K) := by
      simp [denominator20] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change denominator21 v N X Y ≠ 0
    have he : denominator21 v N X Y = (1 : K) := by
      simp [denominator21] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change denominator22 v N X Y ≠ 0
    have he : denominator22 v N X Y = (1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^1 := by
      simp [denominator22,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 1 (hF 4)))
  · change denominator23 v N X Y ≠ 0
    have he : denominator23 v N X Y = (1 : K) * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 * (factorValue v N X Y 5)^1 * (factorValue v N X Y 6)^1 := by
      simp [denominator23,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 2 (hF 4))) (pow_ne_zero 1 (hF 5))) (pow_ne_zero 1 (hF 6)))
  · change denominator30 v N X Y ≠ 0
    have he : denominator30 v N X Y = (1 : K) := by
      simp [denominator30] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change denominator31 v N X Y ≠ 0
    have he : denominator31 v N X Y = (1 : K) := by
      simp [denominator31] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change denominator32 v N X Y ≠ 0
    have he : denominator32 v N X Y = (1 : K) := by
      simp [denominator32] <;> ring
    rw [he]
    exact (by norm_num : (1 : K) ≠ 0)
  · change denominator33 v N X Y ≠ 0
    have he : denominator33 v N X Y = (-1 : K) * (factorValue v N X Y 8)^2 * (factorValue v N X Y 9)^2 * (factorValue v N X Y 3)^1 * (factorValue v N X Y 4)^2 := by
      simp [denominator33,factorValue] <;> ring
    rw [he]
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 (hF 8))) (pow_ne_zero 2 (hF 9))) (pow_ne_zero 1 (hF 3))) (pow_ne_zero 2 (hF 4)))
private theorem triple_fraction (a b c d e f x y : K)
    (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hy : y ≠ 0)
    (hcross : x*(b*d*f) = (a*c*e)*y) :
    x/y = a/b * (c/d) * (e/f) := by
  rw [div_mul_div_comm,div_mul_div_comm]
  exact (div_eq_div_iff hy (mul_ne_zero (mul_ne_zero hb hd) hf)).2 hcross
theorem saved_incident_alias (v N X Y : K)
    (hF : ∀ r, factorValue v N X Y r ≠ 0) (hX : X ≠ 0)
    (hS : v^2-1 ≠ 0) (i j : Fin 4) :
    savedIncident v N X Y i j =
      firstMatrix v N X Y (tailBits i).1 (tailBits i).2 (tailBits j).1 (tailBits j).2 := by
  have hv : v ≠ 0 := hF 9
  have hN : N ≠ 0 := hF 8
  have hmixed : v^4*N^2*X-1 ≠ 0 := hF 0
  have hself : v^2*X-1 ≠ 0 := hF 4
  have hinterior : N^2-X ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hF 3)).symm
  have hcolor : v^6*N^4-1 ≠ 0 := by
    have he : v^6*N^4-1 = (v^3*N^2-1)*(v^3*N^2+1) := by ring
    rw [he]
    exact mul_ne_zero (hF 5) (hF 6)
  fin_cases i <;> fin_cases j
  · have hd := denominator_nonzero v N X Y hF (0 : Fin 4) (0 : Fin 4)
    change denominator00 v N X Y ≠ 0 at hd
    change numerator00 v N X Y / denominator00 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * ((-v*(v^2*X-1)) / ((v^2-1)^2)) * ((-v*(v^2*X-1)*(v^2*X*Y-1)) / (X*(v^2-1)^2))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (pow_ne_zero 2 hS) (mul_ne_zero hX (pow_ne_zero 2 hS)) hd
    unfold numerator00 denominator00
    ring
  · have hd := denominator_nonzero v N X Y hF (0 : Fin 4) (1 : Fin 4)
    change denominator01 v N X Y ≠ 0 at hd
    change numerator01 v N X Y / denominator01 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * ((-v*(v^2*X-1)) / ((v^2-1)^2)) * ((-v^5*(v^2*N^2-1)*(v^2*N^2-X)*(v^2*N^2-Y)) / ((v^2-1)^2*(v^6*N^4-1)))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (pow_ne_zero 2 hS) (mul_ne_zero (pow_ne_zero 2 hS) hcolor) hd
    unfold numerator01 denominator01
    ring
  · have hd := denominator_nonzero v N X Y hF (0 : Fin 4) (2 : Fin 4)
    change denominator02 v N X Y ≠ 0 at hd
    change numerator02 v N X Y / denominator02 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * (((v^2*N^2-1)*(v^2*N^2-X)) / (N^2*X*v*(v^2-1)^2*(v^6*N^4-1))) * ((-v*(v^2*X-1)*(v^2*X*Y-1)) / (X*(v^2-1)^2))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) hcolor) (mul_ne_zero hX (pow_ne_zero 2 hS)) hd
    unfold numerator02 denominator02
    ring
  · have hd := denominator_nonzero v N X Y hF (0 : Fin 4) (3 : Fin 4)
    change denominator03 v N X Y ≠ 0 at hd
    change numerator03 v N X Y / denominator03 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * (((v^2*N^2-1)*(v^2*N^2-X)) / (N^2*X*v*(v^2-1)^2*(v^6*N^4-1))) * ((-v^5*(v^2*N^2-1)*(v^2*N^2-X)*(v^2*N^2-Y)) / ((v^2-1)^2*(v^6*N^4-1)))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) hcolor) (mul_ne_zero (pow_ne_zero 2 hS) hcolor) hd
    unfold numerator03 denominator03
    ring
  · simp [savedIncident,numerator,denominator,numerator10,denominator10,
      firstMatrix,leaf,node,Holonomic.ChannelState811.upper,tailBits]
  · have hd := denominator_nonzero v N X Y hF (1 : Fin 4) (1 : Fin 4)
    change denominator11 v N X Y ≠ 0 at hd
    change numerator11 v N X Y / denominator11 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * ((-v*(v^2*X-1)) / ((v^2-1)^2)) * (((v^2*N^2-X)*(v^4*N^2*X-1)) / (N^2*X*v*(v^2-1)^2))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (pow_ne_zero 2 hS) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) hd
    unfold numerator11 denominator11
    ring
  · simp [savedIncident,numerator,denominator,numerator12,denominator12,
      firstMatrix,leaf,node,Holonomic.ChannelState811.upper,tailBits]
  · have hd := denominator_nonzero v N X Y hF (1 : Fin 4) (3 : Fin 4)
    change denominator13 v N X Y ≠ 0 at hd
    change numerator13 v N X Y / denominator13 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * (((v^2*N^2-1)*(v^2*N^2-X)) / (N^2*X*v*(v^2-1)^2*(v^6*N^4-1))) * (((v^2*N^2-X)*(v^4*N^2*X-1)) / (N^2*X*v*(v^2-1)^2))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) hcolor) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) hd
    unfold numerator13 denominator13
    ring
  · simp [savedIncident,numerator,denominator,numerator20,denominator20,
      firstMatrix,leaf,node,Holonomic.ChannelState811.upper,tailBits]
  · simp [savedIncident,numerator,denominator,numerator21,denominator21,
      firstMatrix,leaf,node,Holonomic.ChannelState811.upper,tailBits]
  · have hd := denominator_nonzero v N X Y hF (2 : Fin 4) (2 : Fin 4)
    change denominator22 v N X Y ≠ 0 at hd
    change numerator22 v N X Y / denominator22 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * (((v^2*N^2-X)*(v^4*N^2*X-1)) / (N^2*X*v*(v^2-1)^2)) * ((-v*(v^2*X-1)*(v^2*X*Y-1)) / (X*(v^2-1)^2))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) (mul_ne_zero hX (pow_ne_zero 2 hS)) hd
    unfold numerator22 denominator22
    ring
  · have hd := denominator_nonzero v N X Y hF (2 : Fin 4) (3 : Fin 4)
    change denominator23 v N X Y ≠ 0 at hd
    change numerator23 v N X Y / denominator23 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * (((v^2*N^2-X)*(v^4*N^2*X-1)) / (N^2*X*v*(v^2-1)^2)) * ((-v^5*(v^2*N^2-1)*(v^2*N^2-X)*(v^2*N^2-Y)) / ((v^2-1)^2*(v^6*N^4-1)))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) (mul_ne_zero (pow_ne_zero 2 hS) hcolor) hd
    unfold numerator23 denominator23
    ring
  · simp [savedIncident,numerator,denominator,numerator30,denominator30,
      firstMatrix,leaf,node,Holonomic.ChannelState811.upper,tailBits]
  · simp [savedIncident,numerator,denominator,numerator31,denominator31,
      firstMatrix,leaf,node,Holonomic.ChannelState811.upper,tailBits]
  · simp [savedIncident,numerator,denominator,numerator32,denominator32,
      firstMatrix,leaf,node,Holonomic.ChannelState811.upper,tailBits]
  · have hd := denominator_nonzero v N X Y hF (3 : Fin 4) (3 : Fin 4)
    change denominator33 v N X Y ≠ 0 at hd
    change numerator33 v N X Y / denominator33 v N X Y =
      ((-N^2*X^2*(v^2-1)^4) / ((v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1))) * (((v^2*N^2-X)*(v^4*N^2*X-1)) / (N^2*X*v*(v^2-1)^2)) * (((v^2*N^2-X)*(v^4*N^2*X-1)) / (N^2*X*v*(v^2-1)^2))
    apply triple_fraction _ _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)) hd
    unfold numerator33 denominator33
    ring
theorem actual_saved_incident (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1 < n) (h2 : k2 ≤ n) (i j : Fin 4) :
    savedIncident v (v^n) ((v^k1)^2) ((v^k2)^2) i j =
      K811Color2FirstAxisVectorTransport811.incident v (v^n) (v^k1) (v^k2)
        (tailBits i).1 (tailBits i).2 (tailBits j).1 (tailBits j).2 := by
  rw [saved_incident_alias v (v^n) ((v^k1)^2) ((v^k2)^2)
    (actual_factor_nonzero v n k1 k2 h1 h2)
    (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero))
    (QSeries.RacahNewton.power_minus_ne v 2 (by omega))]
  rw [actual_first_matrix v n k1 k2 h1]
#print axioms denominator_nonzero
#print axioms saved_incident_alias
#print axioms actual_saved_incident
end
end JonesRec.Skein.K811Color2FirstAxisSavedIncident811
