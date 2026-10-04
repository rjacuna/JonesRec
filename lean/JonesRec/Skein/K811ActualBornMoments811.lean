import JonesRec.Skein.K811WeightedBornMoment811
import JonesRec.Holonomic.ActualMomentSource811
namespace JonesRec.Skein.K811ActualBornMoments811
open K811WeightedBornMoment811 Holonomic.ThirdEndpointRational811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def coreCoefficient (v N : K) (i : Fin 11) : K :=
  if h : i.val < 10 then
    v * Holonomic.PhysicalFirstColor811.firstCoefficients v N ⟨i.val,h⟩
  else v^2*N^2*(v^2-1)/(v^6*N^4-1)
theorem compact_row_factor (v N Y : K) (i : Fin 11) :
    Holonomic.BornColorCompact811.row v N Y i =
      Holonomic.BornColorCompact811.outside v N Y * coreCoefficient v N i := by
  unfold Holonomic.BornColorCompact811.row coreCoefficient
  split
  · exact mul_assoc _ _ _
  · rfl
def constantCoefficient (v N : K) (i : Fin 11) : K :=
  -amplitude v N * coreCoefficient v N i
def poleCoefficient (v N : K) (i : Fin 11) : K :=
  amplitude v N * (v^2*N^2-pole v N) * coreCoefficient v N i
/-- The original weighted born row has only a constant and the supported
simple pole. Original tail/outside guards hold on the complete finite range. -/
theorem actual_old_born_coefficient (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k≤n) (i : Fin 11) :
    Holonomic.PhysicalBornColorDecomposition811.oldBornRow v n k i =
      constantCoefficient v (v^n) i +
        poleCoefficient v (v^n) i / ((v^k)^2-pole v (v^n)) := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hN : v^n≠0 := pow_ne_zero _ hv
  have h0 := regular_at v n k
  have h1 : Regular v (v*(v^n)) ((v^k)^2) := by
    simpa only [pow_succ'] using regular_at v (n+1) k
  have hP : v^4*(v^n)^2-(v^k)^2≠0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  have hY : (v^k)^2-pole v (v^n)≠0 := by
    intro hz
    have he := sub_eq_zero.mp hz
    apply h1.mixed
    rw [he]
    unfold pole
    field_simp [hv,hN] <;> ring
  unfold Holonomic.PhysicalBornColorDecomposition811.oldBornRow
  change tailFraction v (v^(n+1)) ((v^k)^2) 0 *
    Holonomic.BornPhysicalLiteral811.originalRow v (v^n) ((v^k)^2) i = _
  rw [Holonomic.BornPhysicalLiteral811.actual_row_coefficients v n k hk,
    compact_row_factor,pow_succ',← mul_assoc,
    weighted_outside_moments v (v^n) ((v^k)^2) h0 h1 hP hY]
  unfold constantCoefficient poleCoefficient
  rw [add_mul]
  congr 1
  exact div_mul_eq_mul_div _ _ _
/-- The original five-bank ordering is0,1,2,3,4; only0/2 are active here. -/
def row55 (v N : K) (r : Fin 55) : K :=
  let ij : Fin 5 × Fin 11 := finProdFinEquiv.symm r
  if ij.1=0 then constantCoefficient v N ij.2
  else if ij.1=2 then poleCoefficient v N ij.2 else 0
#print axioms compact_row_factor
#print axioms actual_old_born_coefficient
end
end JonesRec.Skein.K811ActualBornMoments811
