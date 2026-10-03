import JonesRec.Holonomic.BornDiagonalLiteral811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.BornDiagonalLiteral811.C3
open JonesRec.Holonomic.BornDiagonalLiteral811 TerminalFirstRecipes811 TerminalFirstGuards811 SecondSourceTerminalSource811 BornDiagonalCompact811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
def common (v N : K) : K := (v - 1) * (v + 1) * N^12 * v^24 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^3 * (v^3*N^2 + 1)^3
def cleared0 (v N : K) : K := (-1 : K)*v^4*N^2 + (2 : K)*v^6*N^2 + (-1 : K)*v^8*N^2 + (-1 : K)*v^8*N^4 + (2 : K)*v^10*N^4 + (2 : K)*v^10*N^6 + (-1 : K)*v^12*N^4 + (-4 : K)*v^12*N^6 + (-1 : K)*v^12*N^8 + (4 : K)*v^14*N^6 + (3 : K)*v^14*N^8 + (1 : K)*v^14*N^10 + (-4 : K)*v^16*N^6 + (-4 : K)*v^16*N^8 + (-3 : K)*v^16*N^10 + (2 : K)*v^18*N^6 + (4 : K)*v^18*N^8 + (3 : K)*v^18*N^10 + (2 : K)*v^18*N^12 + (-4 : K)*v^20*N^8 + (-5 : K)*v^20*N^10 + (-3 : K)*v^20*N^12 + (-1 : K)*v^20*N^14 + (2 : K)*v^22*N^8 + (8 : K)*v^22*N^10 + (4 : K)*v^22*N^12 + (2 : K)*v^22*N^14 + (-5 : K)*v^24*N^10 + (-7 : K)*v^24*N^12 + (-3 : K)*v^24*N^14 + (-1 : K)*v^24*N^16 + (2 : K)*v^26*N^10 + (8 : K)*v^26*N^12 + (6 : K)*v^26*N^14 + (1 : K)*v^26*N^16 + (-1 : K)*v^28*N^10 + (-5 : K)*v^28*N^12 + (-6 : K)*v^28*N^14 + (-4 : K)*v^28*N^16 + (2 : K)*v^30*N^12 + (4 : K)*v^30*N^14 + (6 : K)*v^30*N^16 + (2 : K)*v^30*N^18 + (-1 : K)*v^32*N^12 + (-4 : K)*v^32*N^14 + (-5 : K)*v^32*N^16 + (-4 : K)*v^32*N^18 + (2 : K)*v^34*N^14 + (5 : K)*v^34*N^16 + (3 : K)*v^34*N^18 + (2 : K)*v^34*N^20 + (-4 : K)*v^36*N^16 + (-3 : K)*v^36*N^18 + (-2 : K)*v^36*N^20 + (2 : K)*v^38*N^16 + (3 : K)*v^38*N^18 + (2 : K)*v^38*N^20 + (-1 : K)*v^40*N^18 + (-3 : K)*v^40*N^20 + (-1 : K)*v^40*N^22 + (2 : K)*v^42*N^20 + (2 : K)*v^42*N^22 + (-1 : K)*v^44*N^20 + (-1 : K)*v^44*N^22 + (-1 : K)*v^44*N^24 + (1 : K)*v^46*N^24
def cleared1 (v N : K) : K := (-1 : K)*v^2 + (1 : K)*v^4 + (-1 : K)*v^6*N^2 + (1 : K)*v^8*N^2 + (3 : K)*v^8*N^4 + (-3 : K)*v^10*N^4 + (-1 : K)*v^10*N^6 + (2 : K)*v^12*N^4 + (4 : K)*v^12*N^6 + (-2 : K)*v^14*N^4 + (-3 : K)*v^14*N^6 + (-4 : K)*v^14*N^8 + (2 : K)*v^16*N^6 + (4 : K)*v^16*N^8 + (2 : K)*v^16*N^10 + (-2 : K)*v^18*N^6 + (-6 : K)*v^18*N^8 + (-5 : K)*v^18*N^10 + (6 : K)*v^20*N^8 + (5 : K)*v^20*N^10 + (3 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-8 : K)*v^22*N^10 + (-3 : K)*v^22*N^12 + (-1 : K)*v^22*N^14 + (1 : K)*v^24*N^8 + (6 : K)*v^24*N^10 + (8 : K)*v^24*N^12 + (2 : K)*v^24*N^14 + (-1 : K)*v^26*N^10 + (-8 : K)*v^26*N^12 + (-5 : K)*v^26*N^14 + (-1 : K)*v^26*N^16 + (1 : K)*v^28*N^10 + (3 : K)*v^28*N^12 + (10 : K)*v^28*N^14 + (1 : K)*v^28*N^16 + (-3 : K)*v^30*N^12 + (-7 : K)*v^30*N^14 + (-6 : K)*v^30*N^16 + (4 : K)*v^32*N^14 + (6 : K)*v^32*N^16 + (2 : K)*v^32*N^18 + (-3 : K)*v^34*N^14 + (-4 : K)*v^34*N^16 + (-4 : K)*v^34*N^18 + (4 : K)*v^36*N^16 + (4 : K)*v^36*N^18 + (2 : K)*v^36*N^20 + (-5 : K)*v^38*N^18 + (-2 : K)*v^38*N^20 + (3 : K)*v^40*N^18 + (3 : K)*v^40*N^20 + (-3 : K)*v^42*N^20 + (-1 : K)*v^42*N^22 + (2 : K)*v^44*N^22 + (-1 : K)*v^46*N^22 + (-1 : K)*v^46*N^24 + (1 : K)*v^48*N^24
def cleared2 (v N : K) : K := (1 : K)*v^12*N^8 + (-1 : K)*v^14*N^8 + (-1 : K)*v^18*N^12 + (-1 : K)*v^22*N^12 + (2 : K)*v^24*N^12 + (1 : K)*v^26*N^16 + (1 : K)*v^28*N^16 + (-1 : K)*v^32*N^16 + (-1 : K)*v^34*N^16 + (-2 : K)*v^36*N^20 + (1 : K)*v^38*N^20 + (1 : K)*v^42*N^20 + (1 : K)*v^46*N^24 + (-1 : K)*v^48*N^24
def cleared3 (v N : K) : K := (-1 : K)*v^2 + (1 : K)*v^4 + (-1 : K)*v^6*N^2 + (1 : K)*v^6*N^4 + (1 : K)*v^8*N^2 + (2 : K)*v^8*N^4 + (-3 : K)*v^10*N^4 + (1 : K)*v^10*N^6 + (2 : K)*v^12*N^4 + (2 : K)*v^12*N^6 + (-3 : K)*v^12*N^8 + (-2 : K)*v^14*N^4 + (-3 : K)*v^14*N^6 + (2 : K)*v^16*N^6 + (1 : K)*v^16*N^8 + (-3 : K)*v^16*N^10 + (-2 : K)*v^18*N^6 + (-4 : K)*v^18*N^8 + (3 : K)*v^18*N^12 + (6 : K)*v^20*N^8 + (1 : K)*v^20*N^10 + (-2 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-4 : K)*v^22*N^10 + (5 : K)*v^22*N^12 + (3 : K)*v^22*N^14 + (1 : K)*v^24*N^8 + (6 : K)*v^24*N^10 + (-2 : K)*v^24*N^14 + (-1 : K)*v^24*N^16 + (-1 : K)*v^26*N^10 + (-5 : K)*v^26*N^12 + (5 : K)*v^26*N^14 + (1 : K)*v^26*N^16 + (1 : K)*v^28*N^10 + (2 : K)*v^28*N^12 + (-6 : K)*v^28*N^16 + (-1 : K)*v^28*N^18 + (-3 : K)*v^30*N^12 + (-5 : K)*v^30*N^14 + (4 : K)*v^30*N^16 + (1 : K)*v^30*N^18 + (2 : K)*v^32*N^14 + (-1 : K)*v^32*N^16 + (-6 : K)*v^32*N^18 + (-3 : K)*v^34*N^14 + (4 : K)*v^34*N^18 + (2 : K)*v^34*N^20 + (3 : K)*v^36*N^16 + (-1 : K)*v^36*N^18 + (-2 : K)*v^36*N^20 + (3 : K)*v^38*N^20 + (2 : K)*v^38*N^22 + (3 : K)*v^40*N^18 + (-2 : K)*v^40*N^20 + (-2 : K)*v^40*N^22 + (-1 : K)*v^42*N^20 + (3 : K)*v^42*N^22 + (-2 : K)*v^44*N^22 + (-1 : K)*v^44*N^24 + (-1 : K)*v^46*N^22 + (1 : K)*v^46*N^24 + (-1 : K)*v^48*N^26 + (1 : K)*v^50*N^26
def cleared4 (v N : K) : K := (-1 : K)*v^4*N^2 + (2 : K)*v^6*N^2 + (-1 : K)*v^6*N^4 + (-1 : K)*v^8*N^2 + (2 : K)*v^10*N^4 + (-1 : K)*v^12*N^4 + (-2 : K)*v^12*N^6 + (3 : K)*v^12*N^8 + (4 : K)*v^14*N^6 + (-2 : K)*v^14*N^8 + (1 : K)*v^14*N^10 + (-4 : K)*v^16*N^6 + (-1 : K)*v^16*N^8 + (2 : K)*v^16*N^10 + (2 : K)*v^18*N^6 + (2 : K)*v^18*N^8 + (-2 : K)*v^18*N^10 + (-2 : K)*v^18*N^12 + (-4 : K)*v^20*N^8 + (-1 : K)*v^20*N^10 + (2 : K)*v^20*N^12 + (-1 : K)*v^20*N^14 + (2 : K)*v^22*N^8 + (4 : K)*v^22*N^10 + (-5 : K)*v^22*N^12 + (-2 : K)*v^22*N^14 + (-5 : K)*v^24*N^10 + (3 : K)*v^24*N^12 + (1 : K)*v^24*N^14 + (2 : K)*v^26*N^10 + (5 : K)*v^26*N^12 + (-4 : K)*v^26*N^14 + (-1 : K)*v^28*N^10 + (-4 : K)*v^28*N^12 + (4 : K)*v^28*N^14 + (4 : K)*v^28*N^16 + (1 : K)*v^28*N^18 + (2 : K)*v^30*N^12 + (2 : K)*v^30*N^14 + (-4 : K)*v^30*N^16 + (1 : K)*v^30*N^18 + (-1 : K)*v^32*N^12 + (-2 : K)*v^32*N^14 + (1 : K)*v^32*N^16 + (4 : K)*v^32*N^18 + (2 : K)*v^34*N^14 + (-5 : K)*v^34*N^18 + (-3 : K)*v^36*N^16 + (2 : K)*v^36*N^18 + (2 : K)*v^38*N^16 + (-2 : K)*v^38*N^18 + (-2 : K)*v^38*N^20 + (-2 : K)*v^38*N^22 + (-1 : K)*v^40*N^18 + (2 : K)*v^40*N^20 + (1 : K)*v^40*N^22 + (1 : K)*v^42*N^20 + (-2 : K)*v^42*N^22 + (-1 : K)*v^44*N^20 + (3 : K)*v^44*N^22 + (1 : K)*v^48*N^26 + (-1 : K)*v^50*N^26
theorem cleared_identity (v N : K) : cleared0 v N + cleared1 v N + cleared2 v N = cleared3 v N + cleared4 v N := by
  unfold cleared0 cleared1 cleared2 cleared3 cleared4
  ring
theorem coefficient (v N : K) (h : Regular v N 1) :
    (∑ i : Fin 11, originalRow v N i * terminalIncidentMatrix v N i 3) =
      gamma v N * prefixRational v N 3 + multiplier0 v N * compactG v N 0 3 +
        multiplier1 v N * compactG v N 1 3 := by
  have hf3 := h.nonzero 3 (by decide)
  rw [factor_binding] at hf3
  change 1-v^2+v^4*N^2 ≠ 0 at hf3
  have hf5 := h.nonzero 5 (by decide)
  rw [factor_binding] at hf5
  change v^3*N^2-1 ≠ 0 at hf5
  have hf6 := h.nonzero 6 (by decide)
  rw [factor_binding] at hf6
  change v^3*N^2+1 ≠ 0 at hf6
  have hf7 := h.nonzero 7 (by decide)
  rw [factor_binding] at hf7
  change 1-N^2-v^2*N^2+v^4*N^4 ≠ 0 at hf7
  have hf10 := h.nonzero 10 (by decide)
  rw [factor_binding] at hf10
  change v*N-1 ≠ 0 at hf10
  have hf11 := h.nonzero 11 (by decide)
  rw [factor_binding] at hf11
  change v*N+1 ≠ 0 at hf11
  have hf12 := h.nonzero 12 (by decide)
  rw [factor_binding] at hf12
  change v^2*N-1 ≠ 0 at hf12
  have hf13 := h.nonzero 13 (by decide)
  rw [factor_binding] at hf13
  change v^2*N+1 ≠ 0 at hf13
  have hf15 := h.nonzero 15 (by decide)
  rw [factor_binding] at hf15
  change N ≠ 0 at hf15
  have hf16 := h.nonzero 16 (by decide)
  rw [factor_binding] at hf16
  change v ≠ 0 at hf16
  have hf17 := h.nonzero 17 (by decide)
  rw [factor_binding] at hf17
  change v-1 ≠ 0 at hf17
  have hf18 := h.nonzero 18 (by decide)
  rw [factor_binding] at hf18
  change v+1 ≠ 0 at hf18
  have hB := TerminalOriginalScalar811.Point.S_ne v N h
  have hT := TerminalOriginalScalar811.Point.T_ne v N h
  have hC := TerminalOriginalScalar811.Point.C_ne v N h
  have hc3 : v^4*N^2-v^2+1 ≠ 0 := by
    have he : v^4*N^2-v^2+1 = 1-v^2+v^4*N^2 := by ring
    rw [he]; exact hf3
  have hc7 : v^4*N^4-v^2*N^2-N^2+1 ≠ 0 := by
    have he : v^4*N^4-v^2*N^2-N^2+1 = 1-N^2-v^2*N^2+v^4*N^4 := by ring
    rw [he]; exact hf7
  have hD : common v N ≠ 0 := by
    unfold common
    exact by simpa only [mul_ne_zero_iff,pow_ne_zero_iff] using (by simp only [mul_ne_zero_iff]; repeat' constructor <;> first | assumption | exact pow_ne_zero _ hB | exact pow_ne_zero _ hT | exact pow_ne_zero _ hC | exact pow_ne_zero _ hf3 | exact pow_ne_zero _ hf5 | exact pow_ne_zero _ hf6 | exact pow_ne_zero _ hf7 | exact pow_ne_zero _ hf10 | exact pow_ne_zero _ hf11 | exact pow_ne_zero _ hf12 | exact pow_ne_zero _ hf13 | exact pow_ne_zero _ hf15 | exact pow_ne_zero _ hf16 | exact pow_ne_zero _ hf17 | exact pow_ne_zero _ hf18 | norm_num : (v - 1) * (v + 1) * N^12 * v^24 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^3 * (v^3*N^2 + 1)^3 ≠ 0)
  have hb0 : ((1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^28*N^14 + (2 : K)*v^28*N^16 + (3 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^34*N^20 + (2 : K)*v^38*N^22 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^24) ≠ (0 : K) := by
    have hd : ((1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^28*N^14 + (2 : K)*v^28*N^16 + (3 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^34*N^20 + (2 : K)*v^38*N^22 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^24 : K) = (-1) * N^10 * v^20 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^2 * (v^3*N^2 + 1)^2 := by ring
    rw [hd]
    exact by simp only [mul_ne_zero_iff]; repeat' constructor <;> first | assumption | exact pow_ne_zero _ hB | exact pow_ne_zero _ hT | exact pow_ne_zero _ hC | exact pow_ne_zero _ hf3 | exact pow_ne_zero _ hf5 | exact pow_ne_zero _ hf6 | exact pow_ne_zero _ hf7 | exact pow_ne_zero _ hf10 | exact pow_ne_zero _ hf11 | exact pow_ne_zero _ hf12 | exact pow_ne_zero _ hf13 | exact pow_ne_zero _ hf15 | exact pow_ne_zero _ hf16 | exact pow_ne_zero _ hf17 | exact pow_ne_zero _ hf18 | norm_num
  have ht0 : value4 v N = cleared0 v N / common v N := by
    calc
      value4 v N = ((1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-1 : K)*v^10*N^6 + (-1 : K)*v^10*N^8 + (2 : K)*v^12*N^4 + (1 : K)*v^12*N^6 + (1 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (-1 : K)*v^14*N^10 + (2 : K)*v^16*N^6 + (2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (-2 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (2 : K)*v^20*N^10 + (2 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-2 : K)*v^22*N^10 + (-2 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (2 : K)*v^24*N^14 + (-1 : K)*v^26*N^10 + (-1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (1 : K)*v^28*N^14 + (-1 : K)*v^30*N^14 + (-1 : K)*v^30*N^16 + (1 : K)*v^32*N^14 + (1 : K)*v^32*N^16 + (-1 : K)*v^34*N^18) / ((1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^28*N^14 + (2 : K)*v^28*N^16 + (3 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^34*N^20 + (2 : K)*v^38*N^22 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^24) := by
        simp only [value4,numerator4,rawnumerator4,denominator4,rawdenominator4,div_mul_div_comm] <;> (congr 1 <;> ring)
      _ = (((1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-1 : K)*v^10*N^6 + (-1 : K)*v^10*N^8 + (2 : K)*v^12*N^4 + (1 : K)*v^12*N^6 + (1 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (-1 : K)*v^14*N^10 + (2 : K)*v^16*N^6 + (2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (-2 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (2 : K)*v^20*N^10 + (2 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-2 : K)*v^22*N^10 + (-2 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (2 : K)*v^24*N^14 + (-1 : K)*v^26*N^10 + (-1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (1 : K)*v^28*N^14 + (-1 : K)*v^30*N^14 + (-1 : K)*v^30*N^16 + (1 : K)*v^32*N^14 + (1 : K)*v^32*N^16 + (-1 : K)*v^34*N^18) * ((-1 : K)*v^4*N^2 + (1 : K)*v^6*N^2 + (1 : K)*v^10*N^6 + (-1 : K)*v^12*N^6)) / common v N :=
        FirstFluxCommonDenominator.fraction _ _ _ _ hb0 hD (by unfold common; ring)
      _ = cleared0 v N / common v N := by congr 1; unfold cleared0; ring
  have hb1 : ((1 : K)*v^24*N^12 + (-1 : K)*v^26*N^12 + (-1 : K)*v^26*N^14 + (-1 : K)*v^28*N^14 + (2 : K)*v^30*N^14 + (1 : K)*v^30*N^16 + (1 : K)*v^32*N^18 + (-1 : K)*v^34*N^16 + (-1 : K)*v^36*N^18 + (-2 : K)*v^36*N^20 + (1 : K)*v^38*N^20 + (1 : K)*v^40*N^20 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^22) ≠ (0 : K) := by
    have hd : ((1 : K)*v^24*N^12 + (-1 : K)*v^26*N^12 + (-1 : K)*v^26*N^14 + (-1 : K)*v^28*N^14 + (2 : K)*v^30*N^14 + (1 : K)*v^30*N^16 + (1 : K)*v^32*N^18 + (-1 : K)*v^34*N^16 + (-1 : K)*v^36*N^18 + (-2 : K)*v^36*N^20 + (1 : K)*v^38*N^20 + (1 : K)*v^40*N^20 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^22 : K) = (-1) * (v - 1) * (v + 1) * N^12 * v^24 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) := by ring
    rw [hd]
    exact by simp only [mul_ne_zero_iff]; repeat' constructor <;> first | assumption | exact pow_ne_zero _ hB | exact pow_ne_zero _ hT | exact pow_ne_zero _ hC | exact pow_ne_zero _ hf3 | exact pow_ne_zero _ hf5 | exact pow_ne_zero _ hf6 | exact pow_ne_zero _ hf7 | exact pow_ne_zero _ hf10 | exact pow_ne_zero _ hf11 | exact pow_ne_zero _ hf12 | exact pow_ne_zero _ hf13 | exact pow_ne_zero _ hf15 | exact pow_ne_zero _ hf16 | exact pow_ne_zero _ hf17 | exact pow_ne_zero _ hf18 | norm_num
  have ht1 : (value8 v N) * (mixedClosedFactor v) = cleared1 v N / common v N := by
    calc
      (value8 v N) * (mixedClosedFactor v) = ((1 : K)*v^2 + (-1 : K)*v^4 + (1 : K)*v^6*N^2 + (-1 : K)*v^8*N^2 + (-1 : K)*v^8*N^4 + (1 : K)*v^10*N^4 + (1 : K)*v^10*N^6 + (-2 : K)*v^12*N^4 + (-2 : K)*v^12*N^6 + (2 : K)*v^14*N^4 + (1 : K)*v^14*N^6 + (1 : K)*v^14*N^8 + (-2 : K)*v^16*N^6 + (-1 : K)*v^16*N^8 + (2 : K)*v^18*N^6 + (2 : K)*v^18*N^8 + (-2 : K)*v^20*N^8 + (-2 : K)*v^20*N^10 + (1 : K)*v^22*N^8 + (4 : K)*v^22*N^10 + (-1 : K)*v^24*N^8 + (-2 : K)*v^24*N^10 + (-2 : K)*v^24*N^12 + (1 : K)*v^26*N^10 + (2 : K)*v^26*N^12 + (-1 : K)*v^28*N^10 + (-1 : K)*v^28*N^12 + (1 : K)*v^30*N^12 + (1 : K)*v^30*N^14 + (-2 : K)*v^32*N^14 + (1 : K)*v^34*N^14 + (1 : K)*v^34*N^16 + (-1 : K)*v^36*N^16) / ((1 : K)*v^24*N^12 + (-1 : K)*v^26*N^12 + (-1 : K)*v^26*N^14 + (-1 : K)*v^28*N^14 + (2 : K)*v^30*N^14 + (1 : K)*v^30*N^16 + (1 : K)*v^32*N^18 + (-1 : K)*v^34*N^16 + (-1 : K)*v^36*N^18 + (-2 : K)*v^36*N^20 + (1 : K)*v^38*N^20 + (1 : K)*v^40*N^20 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^22) := by
        simp only [value8,numerator8,rawnumerator8,denominator8,rawdenominator8,mixedClosedFactor,div_mul_div_comm] <;> (congr 1 <;> ring)
      _ = (((1 : K)*v^2 + (-1 : K)*v^4 + (1 : K)*v^6*N^2 + (-1 : K)*v^8*N^2 + (-1 : K)*v^8*N^4 + (1 : K)*v^10*N^4 + (1 : K)*v^10*N^6 + (-2 : K)*v^12*N^4 + (-2 : K)*v^12*N^6 + (2 : K)*v^14*N^4 + (1 : K)*v^14*N^6 + (1 : K)*v^14*N^8 + (-2 : K)*v^16*N^6 + (-1 : K)*v^16*N^8 + (2 : K)*v^18*N^6 + (2 : K)*v^18*N^8 + (-2 : K)*v^20*N^8 + (-2 : K)*v^20*N^10 + (1 : K)*v^22*N^8 + (4 : K)*v^22*N^10 + (-1 : K)*v^24*N^8 + (-2 : K)*v^24*N^10 + (-2 : K)*v^24*N^12 + (1 : K)*v^26*N^10 + (2 : K)*v^26*N^12 + (-1 : K)*v^28*N^10 + (-1 : K)*v^28*N^12 + (1 : K)*v^30*N^12 + (1 : K)*v^30*N^14 + (-2 : K)*v^32*N^14 + (1 : K)*v^34*N^14 + (1 : K)*v^34*N^16 + (-1 : K)*v^36*N^16) * ((-1 : K) + (2 : K)*v^6*N^4 + (-1 : K)*v^12*N^8)) / common v N :=
        FirstFluxCommonDenominator.fraction _ _ _ _ hb1 hD (by unfold common; ring)
      _ = cleared1 v N / common v N := by congr 1; unfold cleared1; ring
  have hb2 : ((-1 : K)*v^12*N^4 + (1 : K)*v^14*N^4 + (1 : K)*v^14*N^6 + (-1 : K)*v^18*N^6 + (2 : K)*v^18*N^8 + (-2 : K)*v^20*N^8 + (-3 : K)*v^20*N^10 + (3 : K)*v^24*N^10 + (3 : K)*v^26*N^14 + (-3 : K)*v^30*N^14 + (-2 : K)*v^30*N^16 + (2 : K)*v^32*N^16 + (-1 : K)*v^32*N^18 + (1 : K)*v^36*N^18 + (1 : K)*v^36*N^20 + (-1 : K)*v^38*N^20) ≠ (0 : K) := by
    have hd : ((-1 : K)*v^12*N^4 + (1 : K)*v^14*N^4 + (1 : K)*v^14*N^6 + (-1 : K)*v^18*N^6 + (2 : K)*v^18*N^8 + (-2 : K)*v^20*N^8 + (-3 : K)*v^20*N^10 + (3 : K)*v^24*N^10 + (3 : K)*v^26*N^14 + (-3 : K)*v^30*N^14 + (-2 : K)*v^30*N^16 + (2 : K)*v^32*N^16 + (-1 : K)*v^32*N^18 + (1 : K)*v^36*N^18 + (1 : K)*v^36*N^20 + (-1 : K)*v^38*N^20 : K) = (-1) * (v - 1) * (v + 1) * N^4 * v^12 * (v*N - 1) * (v*N + 1) * (v^2*N - 1) * (v^2*N + 1) * (v^3*N^2 - 1)^3 * (v^3*N^2 + 1)^3 := by ring
    rw [hd]
    exact by simp only [mul_ne_zero_iff]; repeat' constructor <;> first | assumption | exact pow_ne_zero _ hB | exact pow_ne_zero _ hT | exact pow_ne_zero _ hC | exact pow_ne_zero _ hf3 | exact pow_ne_zero _ hf5 | exact pow_ne_zero _ hf6 | exact pow_ne_zero _ hf7 | exact pow_ne_zero _ hf10 | exact pow_ne_zero _ hf11 | exact pow_ne_zero _ hf12 | exact pow_ne_zero _ hf13 | exact pow_ne_zero _ hf15 | exact pow_ne_zero _ hf16 | exact pow_ne_zero _ hf17 | exact pow_ne_zero _ hf18 | norm_num
  have ht2 : (value9 v N) * (selfClosedFactor v N) = cleared2 v N / common v N := by
    calc
      (value9 v N) * (selfClosedFactor v N) = ((1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (-2 : K)*v^10*N^4 + (-1 : K)*v^10*N^6 + (2 : K)*v^12*N^4 + (1 : K)*v^12*N^6 + (-2 : K)*v^14*N^6 + (2 : K)*v^16*N^6 + (2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (1 : K)*v^20*N^8 + (2 : K)*v^20*N^10 + (-1 : K)*v^22*N^8 + (-2 : K)*v^22*N^10 + (1 : K)*v^24*N^10 + (-1 : K)*v^26*N^10 + (-1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (-1 : K)*v^30*N^14 + (1 : K)*v^32*N^14) / ((-1 : K)*v^12*N^4 + (1 : K)*v^14*N^4 + (1 : K)*v^14*N^6 + (-1 : K)*v^18*N^6 + (2 : K)*v^18*N^8 + (-2 : K)*v^20*N^8 + (-3 : K)*v^20*N^10 + (3 : K)*v^24*N^10 + (3 : K)*v^26*N^14 + (-3 : K)*v^30*N^14 + (-2 : K)*v^30*N^16 + (2 : K)*v^32*N^16 + (-1 : K)*v^32*N^18 + (1 : K)*v^36*N^18 + (1 : K)*v^36*N^20 + (-1 : K)*v^38*N^20) := by
        simp only [value9,numerator9,rawnumerator9,denominator9,rawdenominator9,selfClosedFactor,div_mul_div_comm] <;> (congr 1 <;> ring)
      _ = (((1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (-2 : K)*v^10*N^4 + (-1 : K)*v^10*N^6 + (2 : K)*v^12*N^4 + (1 : K)*v^12*N^6 + (-2 : K)*v^14*N^6 + (2 : K)*v^16*N^6 + (2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (1 : K)*v^20*N^8 + (2 : K)*v^20*N^10 + (-1 : K)*v^22*N^8 + (-2 : K)*v^22*N^10 + (1 : K)*v^24*N^10 + (-1 : K)*v^26*N^10 + (-1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (-1 : K)*v^30*N^14 + (1 : K)*v^32*N^14) * ((1 : K)*v^12*N^8 + (-1 : K)*v^16*N^10)) / common v N :=
        FirstFluxCommonDenominator.fraction _ _ _ _ hb2 hD (by unfold common; ring)
      _ = cleared2 v N / common v N := by congr 1; unfold cleared2; ring
  have hb3 : ((1 : K)*v^22*N^12 + (-1 : K)*v^24*N^12 + (-2 : K)*v^26*N^14 + (2 : K)*v^28*N^14 + (-1 : K)*v^28*N^16 + (2 : K)*v^30*N^16 + (-1 : K)*v^32*N^16 + (2 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^36*N^20 + (1 : K)*v^38*N^20) ≠ (0 : K) := by
    have hd : ((1 : K)*v^22*N^12 + (-1 : K)*v^24*N^12 + (-2 : K)*v^26*N^14 + (2 : K)*v^28*N^14 + (-1 : K)*v^28*N^16 + (2 : K)*v^30*N^16 + (-1 : K)*v^32*N^16 + (2 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^36*N^20 + (1 : K)*v^38*N^20 : K) = (v - 1) * (v + 1) * N^12 * v^22 * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) := by ring
    rw [hd]
    exact by simp only [mul_ne_zero_iff]; repeat' constructor <;> first | assumption | exact pow_ne_zero _ hB | exact pow_ne_zero _ hT | exact pow_ne_zero _ hC | exact pow_ne_zero _ hf3 | exact pow_ne_zero _ hf5 | exact pow_ne_zero _ hf6 | exact pow_ne_zero _ hf7 | exact pow_ne_zero _ hf10 | exact pow_ne_zero _ hf11 | exact pow_ne_zero _ hf12 | exact pow_ne_zero _ hf13 | exact pow_ne_zero _ hf15 | exact pow_ne_zero _ hf16 | exact pow_ne_zero _ hf17 | exact pow_ne_zero _ hf18 | norm_num
  have ht3 : gamma v N * (-(v^6*N^4-1)/(v^5*N^4*(v^2-1))) = cleared3 v N / common v N := by
    calc
      gamma v N * (-(v^6*N^4-1)/(v^5*N^4*(v^2-1))) = ((1 : K) + (-1 : K)*v^2 + (1 : K)*v^2*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (2 : K)*v^12*N^4 + (-1 : K)*v^12*N^6 + (-1 : K)*v^12*N^8 + (1 : K)*v^14*N^8 + (2 : K)*v^16*N^6 + (2 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (-1 : K)*v^22*N^8 + (-1 : K)*v^22*N^10 + (2 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (-1 : K)*v^26*N^10 + (-1 : K)*v^28*N^14 + (1 : K)*v^32*N^14 + (-1 : K)*v^32*N^16 + (1 : K)*v^34*N^16) / ((1 : K)*v^22*N^12 + (-1 : K)*v^24*N^12 + (-2 : K)*v^26*N^14 + (2 : K)*v^28*N^14 + (-1 : K)*v^28*N^16 + (2 : K)*v^30*N^16 + (-1 : K)*v^32*N^16 + (2 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^36*N^20 + (1 : K)*v^38*N^20) := by
        simp only [gamma,div_mul_div_comm] <;> (congr 1 <;> ring)
      _ = (((1 : K) + (-1 : K)*v^2 + (1 : K)*v^2*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (2 : K)*v^12*N^4 + (-1 : K)*v^12*N^6 + (-1 : K)*v^12*N^8 + (1 : K)*v^14*N^8 + (2 : K)*v^16*N^6 + (2 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (-1 : K)*v^22*N^8 + (-1 : K)*v^22*N^10 + (2 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (-1 : K)*v^26*N^10 + (-1 : K)*v^28*N^14 + (1 : K)*v^32*N^14 + (-1 : K)*v^32*N^16 + (1 : K)*v^34*N^16) * ((-1 : K)*v^2 + (1 : K)*v^4*N^2 + (2 : K)*v^8*N^4 + (-2 : K)*v^10*N^6 + (-1 : K)*v^14*N^8 + (1 : K)*v^16*N^10)) / common v N :=
        FirstFluxCommonDenominator.fraction _ _ _ _ hb3 hD (by unfold common; ring)
      _ = cleared3 v N / common v N := by congr 1; unfold cleared3; ring
  have hb4 : ((1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^28*N^14 + (2 : K)*v^28*N^16 + (3 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^34*N^20 + (2 : K)*v^38*N^22 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^24) ≠ (0 : K) := by
    have hd : ((1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^28*N^14 + (2 : K)*v^28*N^16 + (3 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^34*N^20 + (2 : K)*v^38*N^22 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^24 : K) = (-1) * N^10 * v^20 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^2 * (v^3*N^2 + 1)^2 := by ring
    rw [hd]
    exact by simp only [mul_ne_zero_iff]; repeat' constructor <;> first | assumption | exact pow_ne_zero _ hB | exact pow_ne_zero _ hT | exact pow_ne_zero _ hC | exact pow_ne_zero _ hf3 | exact pow_ne_zero _ hf5 | exact pow_ne_zero _ hf6 | exact pow_ne_zero _ hf7 | exact pow_ne_zero _ hf10 | exact pow_ne_zero _ hf11 | exact pow_ne_zero _ hf12 | exact pow_ne_zero _ hf13 | exact pow_ne_zero _ hf15 | exact pow_ne_zero _ hf16 | exact pow_ne_zero _ hf17 | exact pow_ne_zero _ hf18 | norm_num
  have ht4 : multiplier1 v N = cleared4 v N / common v N := by
    calc
      multiplier1 v N = ((1 : K) + (-1 : K)*v^2 + (1 : K)*v^2*N^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (-2 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-1 : K)*v^10*N^8 + (2 : K)*v^12*N^4 + (-1 : K)*v^12*N^6 + (-2 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (2 : K)*v^16*N^6 + (-2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (4 : K)*v^18*N^10 + (1 : K)*v^18*N^12 + (1 : K)*v^20*N^8 + (2 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-1 : K)*v^22*N^10 + (4 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (-1 : K)*v^26*N^10 + (1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (-2 : K)*v^28*N^14 + (-2 : K)*v^28*N^16 + (-1 : K)*v^30*N^16 + (1 : K)*v^32*N^14 + (-2 : K)*v^32*N^16 + (1 : K)*v^38*N^20) / ((1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^28*N^14 + (2 : K)*v^28*N^16 + (3 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^34*N^20 + (2 : K)*v^38*N^22 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^24) := by
        simp only [multiplier1,mnumerator1,mdenominator1,div_mul_div_comm] <;> (congr 1 <;> ring)
      _ = (((1 : K) + (-1 : K)*v^2 + (1 : K)*v^2*N^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (-2 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-1 : K)*v^10*N^8 + (2 : K)*v^12*N^4 + (-1 : K)*v^12*N^6 + (-2 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (2 : K)*v^16*N^6 + (-2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (4 : K)*v^18*N^10 + (1 : K)*v^18*N^12 + (1 : K)*v^20*N^8 + (2 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-1 : K)*v^22*N^10 + (4 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (-1 : K)*v^26*N^10 + (1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (-2 : K)*v^28*N^14 + (-2 : K)*v^28*N^16 + (-1 : K)*v^30*N^16 + (1 : K)*v^32*N^14 + (-2 : K)*v^32*N^16 + (1 : K)*v^38*N^20) * ((-1 : K)*v^4*N^2 + (1 : K)*v^6*N^2 + (1 : K)*v^10*N^6 + (-1 : K)*v^12*N^6)) / common v N :=
        FirstFluxCommonDenominator.fraction _ _ _ _ hb4 hD (by unfold common; ring)
      _ = cleared4 v N / common v N := by congr 1; unfold cleared4; ring
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change value0 v N * 0 + (value1 v N * 0 + (value2 v N * 0 + (value3 v N * 0 + (value4 v N * 1 + (value5 v N * 0 + (value6 v N * 0 + (value7 v N * 0 + (value8 v N * (mixedClosedFactor v) + (value9 v N * (selfClosedFactor v N) + (value10 v N * 0 + 0)))))))))) = gamma v N * (-(v^6*N^4-1)/(v^5*N^4*(v^2-1))) + multiplier0 v N * (0) + multiplier1 v N * (1)
  simp only [mul_zero,zero_mul,add_zero,zero_add,mul_one,one_mul]
  rw [ht0, ht1, ht2, ht3, ht4]
  simp only [← add_div]
  convert congrArg (fun x : K => x / common v N) (cleared_identity v N) using 1 <;> ring
#print axioms coefficient
end
end JonesRec.Holonomic.BornDiagonalLiteral811.C3
