import JonesRec.Holonomic.Component2SourceRow811
import JonesRec.Holonomic.ChannelFlux811

/-! Literal coefficient payload of positive_middle/k3/basis_index=0 from
source_quotient_full16_lifts.json. Polynomial expressions preserve every
serialized monomial; ring proofs below bind them to the actual source. -/
namespace JonesRec.Holonomic.PositiveMiddleLiftPilot811
noncomputable section
variable {K : Type*} [Field K]
open Component2SourceRow811
def numerator0 (v N Y Z : K) : K :=
  ((-1 : K)*v^4*N^2*Y^1*Z^2) + ((1 : K)*v^2*N^2*Z^1)
def denominator0 (v N Y Z : K) : K :=
  ((1 : K)*v^8*N^4*Y^1*Z^3) + ((-1 : K)*v^8*N^2*Y^1*Z^4) + ((-2 : K)*v^6*N^4*Y^1*Z^2) + ((2 : K)*v^6*N^2*Y^1*Z^3) + ((1 : K)*v^4*N^4*Y^1*Z^1) + ((-2 : K)*v^4*N^2*Y^1*Z^2) + ((1 : K)*v^4*Y^1*Z^3) + ((2 : K)*v^2*N^2*Y^1*Z^1) + ((-2 : K)*v^2*Y^1*Z^2) + ((-1 : K)*N^2*Y^1) + ((1 : K)*Y^1*Z^1)
def value0 (v N Y Z : K) := numerator0 v N Y Z / denominator0 v N Y Z
def numerator2 (v N Y Z : K) : K :=
  ((-1 : K)*v^4*N^4) + ((1 : K)*v^2*N^2*Y^1) + ((1 : K)*v^2*N^2*Z^1) + ((-1 : K)*Y^1*Z^1)
def denominator2 (v N Y Z : K) : K :=
  ((-1 : K)*v^14*N^8*Y^1*Z^3) + ((1 : K)*v^14*N^6*Y^1*Z^4) + ((2 : K)*v^12*N^8*Y^1*Z^2) + ((-2 : K)*v^12*N^6*Y^1*Z^3) + ((-1 : K)*v^10*N^8*Y^1*Z^1) + ((2 : K)*v^10*N^6*Y^1*Z^2) + ((-1 : K)*v^10*N^4*Y^1*Z^3) + ((-2 : K)*v^8*N^6*Y^1*Z^1) + ((1 : K)*v^8*N^4*Y^1*Z^3) + ((2 : K)*v^8*N^4*Y^1*Z^2) + ((-1 : K)*v^8*N^2*Y^1*Z^4) + ((1 : K)*v^6*N^6*Y^1) + ((-2 : K)*v^6*N^4*Y^1*Z^2) + ((-1 : K)*v^6*N^4*Y^1*Z^1) + ((2 : K)*v^6*N^2*Y^1*Z^3) + ((1 : K)*v^4*N^4*Y^1*Z^1) + ((-2 : K)*v^4*N^2*Y^1*Z^2) + ((1 : K)*v^4*Y^1*Z^3) + ((2 : K)*v^2*N^2*Y^1*Z^1) + ((-2 : K)*v^2*Y^1*Z^2) + ((-1 : K)*N^2*Y^1) + ((1 : K)*Y^1*Z^1)
def value2 (v N Y Z : K) := numerator2 v N Y Z / denominator2 v N Y Z
def numerator1 (v N Y Z : K) : K :=
  ((1 : K)*v^14*N^8*Y^1*Z^3) + ((-1 : K)*v^12*N^6*Y^1*Z^4) + ((-1 : K)*v^12*N^8*Z^2) + ((1 : K)*v^10*N^6*Z^3)
def denominator1 (v N Y Z : K) : K :=
  ((-1 : K)*v^14*N^8*Y^1*Z^3) + ((1 : K)*v^14*N^6*Y^1*Z^4) + ((2 : K)*v^12*N^8*Y^1*Z^2) + ((-2 : K)*v^12*N^6*Y^1*Z^3) + ((-1 : K)*v^10*N^8*Y^1*Z^1) + ((2 : K)*v^10*N^6*Y^1*Z^2) + ((-1 : K)*v^10*N^4*Y^1*Z^3) + ((-2 : K)*v^8*N^6*Y^1*Z^1) + ((1 : K)*v^8*N^4*Y^1*Z^3) + ((2 : K)*v^8*N^4*Y^1*Z^2) + ((-1 : K)*v^8*N^2*Y^1*Z^4) + ((1 : K)*v^6*N^6*Y^1) + ((-2 : K)*v^6*N^4*Y^1*Z^2) + ((-1 : K)*v^6*N^4*Y^1*Z^1) + ((2 : K)*v^6*N^2*Y^1*Z^3) + ((1 : K)*v^4*N^4*Y^1*Z^1) + ((-2 : K)*v^4*N^2*Y^1*Z^2) + ((1 : K)*v^4*Y^1*Z^3) + ((2 : K)*v^2*N^2*Y^1*Z^1) + ((-2 : K)*v^2*Y^1*Z^2) + ((-1 : K)*N^2*Y^1) + ((1 : K)*Y^1*Z^1)
def value1 (v N Y Z : K) := numerator1 v N Y Z / denominator1 v N Y Z
def numerator3 (v N Y Z : K) : K :=
  ((1 : K)*v^14*N^10*Z^1) + ((-1 : K)*v^12*N^8*Y^1*Z^1) + ((-2 : K)*v^12*N^8*Z^2) + ((2 : K)*v^10*N^6*Y^1*Z^2) + ((1 : K)*v^10*N^6*Z^3) + ((-1 : K)*v^8*N^4*Y^1*Z^3)
def denominator3 (v N Y Z : K) : K :=
  ((1 : K)*v^20*N^12*Y^1*Z^3) + ((-1 : K)*v^20*N^10*Y^1*Z^4) + ((-2 : K)*v^18*N^12*Y^1*Z^2) + ((2 : K)*v^18*N^10*Y^1*Z^3) + ((1 : K)*v^16*N^12*Y^1*Z^1) + ((-2 : K)*v^16*N^10*Y^1*Z^2) + ((1 : K)*v^16*N^8*Y^1*Z^3) + ((2 : K)*v^14*N^10*Y^1*Z^1) + ((-2 : K)*v^14*N^8*Y^1*Z^3) + ((-2 : K)*v^14*N^8*Y^1*Z^2) + ((2 : K)*v^14*N^6*Y^1*Z^4) + ((-1 : K)*v^12*N^10*Y^1) + ((4 : K)*v^12*N^8*Y^1*Z^2) + ((1 : K)*v^12*N^8*Y^1*Z^1) + ((-4 : K)*v^12*N^6*Y^1*Z^3) + ((-2 : K)*v^10*N^8*Y^1*Z^1) + ((4 : K)*v^10*N^6*Y^1*Z^2) + ((-2 : K)*v^10*N^4*Y^1*Z^3) + ((-4 : K)*v^8*N^6*Y^1*Z^1) + ((1 : K)*v^8*N^4*Y^1*Z^3) + ((4 : K)*v^8*N^4*Y^1*Z^2) + ((-1 : K)*v^8*N^2*Y^1*Z^4) + ((2 : K)*v^6*N^6*Y^1) + ((-2 : K)*v^6*N^4*Y^1*Z^2) + ((-2 : K)*v^6*N^4*Y^1*Z^1) + ((2 : K)*v^6*N^2*Y^1*Z^3) + ((1 : K)*v^4*N^4*Y^1*Z^1) + ((-2 : K)*v^4*N^2*Y^1*Z^2) + ((1 : K)*v^4*Y^1*Z^3) + ((2 : K)*v^2*N^2*Y^1*Z^1) + ((-2 : K)*v^2*Y^1*Z^2) + ((-1 : K)*N^2*Y^1) + ((1 : K)*Y^1*Z^1)
def value3 (v N Y Z : K) := numerator3 v N Y Z / denominator3 v N Y Z

def base (v N Y Z : K) := Y*(Z-N^2)*(v^2*Z-1)^2*(v^4*N^2*Z-1)
def H (v N : K) := v^6*N^4-1

theorem denominator_factors (v N Y Z : K) :
    denominator0 v N Y Z = -base v N Y Z ∧
    denominator2 v N Y Z = base v N Y Z * H v N ∧
    denominator1 v N Y Z = base v N Y Z * H v N ∧
    denominator3 v N Y Z = -base v N Y Z * (H v N)^2 := by
  dsimp [denominator0,denominator2,denominator1,denominator3,base,H]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem higher_coefficients (v N Y Z : K) (hb : base v N Y Z ≠ 0)
    (hh : H v N ≠ 0) :
    value1 v N Y Z = value0 v N Y Z * Component3LeafIndex811.cross v N Z ∧
    value3 v N Y Z = value2 v N Y Z * Component3LeafIndex811.cross v N Z := by
  have hd := denominator_factors v N Y Z
  simp only [value0,value1,value2,value3,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2]
  constructor <;> unfold Component3LeafIndex811.cross
  all_goals change _ = _ / _ * (_ / H v N)
  all_goals field_simp
  all_goals simp only [numerator0,numerator1,numerator2,numerator3]
  all_goals ring

theorem retained_coefficients (v N V W : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0)
    (hd : v^2-1 ≠ 0) (hm : V^2-N^2 ≠ 0)
    (hp : v^4*N^2*V^2-1 ≠ 0) (hs : v^2*V^2-1 ≠ 0)
    (hh : H v N ≠ 0) :
    coefficient v N (W) (V) 0 = value0 v N (W^2) (V^2) ∧
    coefficient v N (W) (V) 1 = value2 v N (W^2) (V^2) := by
  have hb : -(v^4*N^2*V^4)+v^4*N^4*V^2-N^2+V^2 ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero hm hp) using 1 <;> ring
  have hp' : -1+v^4*N^2*V^2 ≠ 0 := by convert hp using 1 <;> ring
  have hd' := denominator_factors v N (W^2) (V^2)
  simp only [value0,value2,hd'.1,hd'.2.1]
  simp only [coefficient,WeightedChannelRational811.indexRatio,
    ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
    Component3LeafIndex811.scalar,QSeries.Q]
  dsimp
  unfold base H at *
  constructor <;> field_simp [hv,hN,hV,hW,hd,hm,hp,hs,hh]
  all_goals simp only [numerator0,numerator2]
  all_goals ring_nf at hb hp' ⊢
  all_goals field_simp (disch := first | assumption | (convert hb using 1 <;> ring) | (convert hp' using 1 <;> ring)) [hb,hp']
  all_goals ring

/-- All denominator factors of this particular record are regular strictly
inside the third index domain. No guard at its singular upper face is claimed. -/
theorem lattice_guards (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n) :
    base v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 ∧ H v (v^n) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hm : (v^k3)^2-(v^n)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  have hs : v^2*(v^k3)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hp : v^4*(v^n)^2*(v^k3)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  constructor
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hv)) hm)
      (pow_ne_zero _ hs)) hp
  · unfold H
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)

theorem serialized_denominators_regular (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (hk : k3 < n) :
    denominator0 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 ∧
    denominator2 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 ∧
    denominator1 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 ∧
    denominator3 v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
  have hg := lattice_guards v n k2 k3 hk
  have hd := denominator_factors v (v^n) ((v^k2)^2) ((v^k3)^2)
  rw [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2]
  exact ⟨neg_ne_zero.mpr hg.1,mul_ne_zero hg.1 hg.2,mul_ne_zero hg.1 hg.2,
    mul_ne_zero (neg_ne_zero.mpr hg.1) (pow_ne_zero _ hg.2)⟩

theorem actual_retained (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n) :
    coefficient v (v^n) (v^k2) (v^k3) 0 = value0 v (v^n) ((v^k2)^2) ((v^k3)^2) ∧
    coefficient v (v^n) (v^k2) (v^k3) 1 = value2 v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  apply retained_coefficients _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (QSeries.RacahNewton.power_minus_ne v 2 (by omega))
  · rw [← pow_mul,← pow_mul]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  · rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  · rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  · exact (lattice_guards v n k2 k3 hk).2

/-- Empty serialized first-axis flux row, not an inferred cancellation. -/
def firstFlux : ChannelFlux811.RowFamily K := fun _ _ _ _ _ => 0

theorem firstFlux_zero (v : K) (n k1 k2 k3 : ℕ) :
    ChannelFlux811.flux v firstFlux n (k1+1) k2 k3 -
      ChannelFlux811.flux v firstFlux n k1 k2 k3 = 0 := by
  simp [ChannelFlux811.flux,firstFlux,dotProduct]

/-- Actual source lift of the literal positive-middle, k3, basis-zero record.
Its two serialized higher coefficients remain on the right. -/
theorem actual_lift (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k3 < n) :
    WeightedChannelState811.state v n k1 k2 (k3+1) (coord 0 0) -
      (ChannelFlux811.flux v firstFlux n (k1+1) k2 k3 -
        ChannelFlux811.flux v firstFlux n k1 k2 k3) =
      (value0 v (v^n) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 0) +
       value2 v (v^n) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 0)) +
      (value1 v (v^n) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 1) +
       value3 v (v^n) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 1)) := by
  have hc := actual_retained v n k2 k3 hk
  have hg := lattice_guards v n k2 k3 hk
  have hh := higher_coefficients v (v^n) ((v^k2)^2) ((v^k3)^2) hg.1 hg.2
  rw [firstFlux_zero,sub_zero,Component2SourceRow811.actual_source_row v n k1 k2 k3 hk,
    hc.1,hc.2,hh.1,hh.2]
  ring

#print axioms retained_coefficients
#print axioms higher_coefficients
#print axioms lattice_guards
#print axioms serialized_denominators_regular
#print axioms actual_lift
end
end JonesRec.Holonomic.PositiveMiddleLiftPilot811
