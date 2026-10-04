import JonesRec.Skein.K811Color2MovingPoleLowerCancellation811
import JonesRec.Holonomic.PhysicalColorCompact811

/-! The old-box second-axis row reuses the complete born coefficient row.
Only a scalar depending on the third index is added. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondRow811
open Holonomic K811Color2MovingPoleBornCommon811 K811Color2MovingPoleBornRows811
open ChannelState811Rational
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000

def thirdScale (v N Z : K) : K :=
  (v^6*N^4-1)/(v*N^2*(v^2-1))*colorEdge v N Z

private theorem scalar_bindings (v N V Z : K)
    (hv : v≠0) (hN : N≠0) (hq : v^2-1≠0)
    (hu : v^4*N^2-1≠0) (hc : v^6*N^4-1≠0)
    (hy : v^4*N^2*V^2-1≠0) (hz : v^4*N^2*Z-1≠0) :
    thirdScale v N Z*compact v N V*v=FirstAxisColorOne811.remainingColor v N (V^2) Z ∧
    thirdScale v N Z*compact v N V*(v^2*N^2*(v^2-1)/(v^6*N^4-1)) =
      PhysicalColorCompact811.commonChild v N (V^2) Z := by
  constructor <;>
    simp only [thirdScale,compact,FirstAxisColorOne811.remainingColor,PhysicalColorCompact811.commonChild,colorEdge] <;>
    simp only [zpow_neg,zpow_ofNat] <;>
    field_simp [hv,hN,hq,hu,hc,hy,hz] <;> ring

/-- Every retained coordinate and all four tails share the same born row. -/
theorem actual_source_row (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2≤n)
    (it : Fin 11 × Fin 4) :
    K811Color2MovingPoleSourceRow811.sourceRow44 v n k2 k3 it =
      thirdScale v (v^n) ((v^k3)^2)*retainedRow v (v^n) (v^k2) it.1 := by
  classical
  have h := RankFourPrimitive811.regular_lattice v n k2
  have hz := RankFourPrimitive811.regular_lattice v n k3
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hs := scalar_bindings v (v^n) (v^k2) ((v^k3)^2)
    h.v_ne h.N_ne h.quantum h.color2 hc h.mixed hz.mixed
  rw [← actual_common v n k2 h2] at hs
  have hb : K811Color2MovingPoleSourceRow811.bornCoefficient v n k2 k3 =
      thirdScale v (v^n) ((v^k3)^2)*common v (v^n) (v^k2)*childCoefficient v (v^n) := by
    unfold K811Color2MovingPoleSourceRow811.bornCoefficient childCoefficient
    rw [PhysicalColorCompact811.actual_face_coefficient,← hs.2,pow_succ']
    ring
  unfold K811Color2MovingPoleSourceRow811.sourceRow44 retainedRow
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [← hs.1,hb]
  split_ifs <;> ring

/-- The full second-axis finite row, without any lower correction. -/
theorem actual_old_readout (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2≤n) :
    K811Color2MovingPoleBox811.oldReadout v n k2 k3 =
      thirdScale v (v^n) ((v^k3)^2)*
        ∑ j : Fin 11, retainedRow v (v^n) (v^k2) j *
          ∑ t : Fin 4, ThirdEndpointSource811.source44 v n k2 k3 (j,t) := by
  unfold K811Color2MovingPoleBox811.oldReadout
  rw [K811Color2MovingPoleLowerCancellation811.actual_lower_row8_zero v n k2 k3 h2,
    zero_dotProduct,add_zero]
  simp only [dotProduct,Fintype.sum_prod_type,actual_source_row v n k2 k3 h2,
    Finset.mul_sum,mul_assoc]

#print axioms actual_source_row
#print axioms actual_old_readout
end
end JonesRec.Skein.K811Color2MovingPoleSecondRow811
