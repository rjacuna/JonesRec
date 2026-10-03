import JonesRec.Holonomic.LowerSymmetryFutureTransport811
import JonesRec.Holonomic.ThirdSourceIndex811

/-! Small rational coefficients for the regularized actual second source.
The future pole lies outside k≤n. The old pole N²-Y is absent. -/
namespace JonesRec.Holonomic.LowerSymmetryFutureRational811
open QSeries QSeries.RacahNewton LowerSymmetryFutureTransport811
open SecondSourceDirectVolume811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

structure Regular (v N Y : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  Y_ne : Y ≠ 0
  quantum : v^2-1 ≠ 0
  self : v^2*Y-1 ≠ 0
  mixed : v^4*N^2*Y-1 ≠ 0
  future : v^2*N^2-Y ≠ 0

theorem regular_at (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    Regular v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  refine ⟨hv,pow_ne_zero _ hv,pow_ne_zero _ (pow_ne_zero _ hv),
    power_minus_ne v 2 (by omega),?_,?_,?_⟩
  · simp only [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  · simp only [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  · simp only [← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)

def safeFactor (v N Y : K) : K :=
  -v^2*N^2*Y^2*(v^2-1)^4/
    ((v^2*Y-1)^2*(v^2*N^2-Y)*(v^4*N^2*Y-1))

private theorem quantum_den_ne (v : K) (hv : v ≠ 0) (hS : v^2-1 ≠ 0) :
    v-v⁻¹ ≠ 0 := by
  have he : v*(v-v⁻¹)=v^2-1 := by field_simp [hv]
  intro hz
  apply hS
  rw [← he,hz,mul_zero]

private theorem quantum_single (v V : K) (hv : v ≠ 0) (hV : V ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v*V)=(v^2*V^2-1)/(V*(v^2-1)) := by
  unfold Q
  field_simp [hv,hV,hS,quantum_den_ne v hv hS]

private theorem quantum_future (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v*N/V)=(v^2*N^2-V^2)/(N*V*(v^2-1)) := by
  unfold Q
  field_simp [hv,hN,hV,hS,quantum_den_ne v hv hS]

private theorem quantum_upper (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v^2*N*V)=(v^4*N^2*V^2-1)/(v*N*V*(v^2-1)) := by
  unfold Q
  field_simp [hv,hN,hV,hS,quantum_den_ne v hv hS]

theorem quantum_ratio_binding (v N V : K) (h : Regular v N (V^2)) :
    -v/(Q v (v*V)^2*Q v (v*N/V)*Q v (v^2*N*V))=safeFactor v N (V^2) := by
  have hV : V ≠ 0 := by intro hz; apply h.Y_ne; simp [hz]
  rw [quantum_single v V h.v_ne hV h.quantum,
    quantum_future v N V h.v_ne h.N_ne hV h.quantum,
    quantum_upper v N V h.v_ne h.N_ne hV h.quantum]
  unfold safeFactor
  field_simp [h.v_ne,h.N_ne,hV,h.quantum,h.self,h.future,h.mixed]

theorem actual_safe_factor (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    regularizedIndexRatio v n k=safeFactor v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have h1 : qn v ((k : ℤ)+1)=Q v (v*v^k) := by
    simpa using TwistedChannel.qn_sum_nat v hv k 0 1
  have hf : qn v ((n : ℤ)+1-k)=Q v (v*v^n/v^k) := by
    rw [show (n : ℤ)+1-k=(n : ℤ)-k+1 by ring]
    simpa only [zpow_one,mul_div_assoc] using TwistedChannel.qn_difference_nat v hv n k 1
  have hp : qn v ((n : ℤ)+k+2)=Q v (v^2*v^n*v^k) := by
    simpa only [zpow_ofNat] using TwistedChannel.qn_sum_nat v hv n k 2
  unfold regularizedIndexRatio
  rw [h1,hf,hp]
  exact quantum_ratio_binding v (v^n) (v^k) (regular_at v n k hk)

def flatSafeMatrix (v N Y Z : K) : Matrix (Fin 8 × Fin 4) (Fin 10 × Fin 4) K :=
  fun r c => safeFactor v N Y*incidentMatrix v N Y r.1 c.1*
    tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) r.2 c.2

theorem actual_safe_matrix (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2 ≤ n) :
    safeDirectMatrix v n k2 k3=flatSafeMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  ext r c
  unfold safeDirectMatrix unweightedDirectMatrix flatSafeMatrix
  rw [actual_safe_factor v n k2 hk]
  rw [show ChannelLocalRational811.nodeKExpanded true v (v^n) (v^k2) (v^k3)=
    ThirdSourceIndex811.nodeFlat v (v^n) ((v^k3)^2) ((v^k2)^2) by rfl]
  ring

theorem actual_flat_volume_shift (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (hk : k2 ≤ n) (i : Fin 8) (t : Fin 4) :
    regularizedVolume v n (k2+1) k3 (directIncident i) t=
      ∑ c : Fin 10 × Fin 4, flatSafeMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) (i,t) c*
        regularizedVolume v n k2 k3 c.1 c.2 := by
  rw [← actual_safe_matrix v n k2 k3 hk]
  exact actual_regularized_volume_shift v n k2 k3 hk i t

#print axioms regular_at
#print axioms quantum_ratio_binding
#print axioms actual_safe_factor
#print axioms actual_safe_matrix
#print axioms actual_flat_volume_shift
end
end JonesRec.Holonomic.LowerSymmetryFutureRational811
