import JonesRec.Skein.K811PhysicalJonesColorActual811
namespace JonesRec.Skein.K811WeightedBornMoment811
open Holonomic.ThirdEndpointRational811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- The constant factor after the original endpoint and born ratios multiply. -/
def amplitude (v N : K) : K :=
  (v^2-1)*(v^2*N^2-1)/(v^6*N^4*(v^4*N^2-1)*(v^6*N^4-1))
def pole (v N : K) : K := 1/(v^4*N^2)
theorem weighted_outside (v N Y : K)
    (h0 : Regular v N Y) (h1 : Regular v (v*N) Y)
    (hP : v^4*N^2-Y ≠ 0) :
    tailFraction v (v*N) Y 0 * Holonomic.BornColorCompact811.outside v N Y =
      amplitude v N * ((v^2*N^2-Y)/(Y-pole v N)) := by
  have hn := congrArg (fun f : Fin 4 → K => f 0) (tail_factors v (v*N) Y).1
  have hd := congrArg (fun f : Fin 4 → K => f 0) (tail_factors v (v*N) Y).2
  simp only [Matrix.cons_val_zero] at hn hd
  have hT : v^4*N^2-1 ≠ 0 := by
    convert h1.color using 1 <;> ring
  have hM : v^4*N^2*Y-1 ≠ 0 := by
    convert h1.mixed using 1 <;> ring
  have hC : v^10*N^4-1 ≠ 0 := by
    convert h1.color3 using 1 <;> ring
  have hA : v^4*N^2+1 ≠ 0 := by
    convert h1.color_plus using 1 <;> ring
  unfold tailFraction
  rw [hn,hd]
  unfold Holonomic.BornColorCompact811.outside amplitude pole
  field_simp [h0.v_ne,h0.N_ne,h0.color3,hT,hM,hC,hA,hP] <;> ring
theorem split_pole (v N Y : K) (hY : Y-pole v N ≠ 0) :
    amplitude v N * ((v^2*N^2-Y)/(Y-pole v N)) =
      -amplitude v N + amplitude v N*(v^2*N^2-pole v N)/(Y-pole v N) := by
  field_simp [hY] <;> ring
theorem weighted_outside_moments (v N Y : K)
    (h0 : Regular v N Y) (h1 : Regular v (v*N) Y)
    (hP : v^4*N^2-Y ≠ 0) (hY : Y-pole v N ≠ 0) :
    tailFraction v (v*N) Y 0 * Holonomic.BornColorCompact811.outside v N Y =
      -amplitude v N + amplitude v N*(v^2*N^2-pole v N)/(Y-pole v N) :=
  (weighted_outside v N Y h0 h1 hP).trans (split_pole v N Y hY)
#print axioms weighted_outside
#print axioms split_pole
#print axioms weighted_outside_moments
end
end JonesRec.Skein.K811WeightedBornMoment811
