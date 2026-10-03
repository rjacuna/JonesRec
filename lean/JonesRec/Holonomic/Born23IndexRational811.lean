import JonesRec.Holonomic.Born23IncidentIndex811

/-! Literal first-incident unweighted matrix in the original rational chart.
The chart is derived from the actual top/source transport at every index. -/
namespace JonesRec.Holonomic.Born23IndexRational811
open QSeries QSeries.RacahNewton
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def chart (v N X : K) : K :=
  (v^2*N^2-X)*(v^2*N^2-1)/(v*N^2*X*(v^6*N^4-1))

private theorem chart_fraction (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (hC : v^6*N^4-1 ≠ 0) :
    Q v (v*N/V)*((v*N)^(-3:ℤ)/V*((v*N)^2-1))/Q v (v^3*N^2)=chart v N (V^2) := by
  have hS : v^2-1 ≠ 0 := by
    rw [show v^2-1=v*(v-v⁻¹) by field_simp [hv]]
    exact mul_ne_zero hv hd
  unfold Q chart
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hV,hd,hC,hS]

private theorem qn_color (v : K) (hv : v ≠ 0) (n : ℕ) (r : ℤ) :
    qn v (2*(n:ℤ)+r)=Q v (v^r*(v^n)^2) := by
  rw [show 2*(n:ℤ)+r=(n:ℤ)+n+r by ring,TwistedChannel.qn_sum_nat v hv]
  congr 1
  ring

theorem chart_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwistedChannel.chartTop true v k (n+1)=chart v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  letI : Ore.QGeneric (v^2) := generic_power v 2 (by omega)
  have hd : v-v⁻¹ ≠ 0 := HabiroKernel.quantum_unit_ne_zero v
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have hqm := TwistedChannel.qn_difference_nat v hv n k 1
  simp only [zpow_ofNat,pow_one] at hqm
  rw [show (n:ℤ)-k+1=(n:ℤ)+1-k by ring] at hqm
  unfold TwistedChannel.chartTop TwistedChannel.firstCoefficient
  simp only [Nat.cast_add,Nat.cast_one,↓reduceIte]
  rw [show 2*((n:ℤ)+1)+1=2*(n:ℤ)+3 by ring,qn_color v hv n 3,hqm]
  simp only [zpow_ofNat]
  rw [show v^(n+1)=v*(v^n) by rw [pow_succ]; ring]
  exact chart_fraction v (v^n) (v^k) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hC

def matrix (v N X : K) : Matrix (Fin 2) (Fin 2) K :=
  let m := RankFourPrimitive811.topMultiplier v N X
  !![m*(-v*(v^2*X-1)/(v^2-1)^2),m*(chart v N X/(v^2-1)^2);0,m^2]

theorem matrix_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    Born23IncidentIndex811.matrixIndex v n k=matrix v (v^n) ((v^k)^2) := by
  unfold Born23IncidentIndex811.matrixIndex matrix
  rw [chart_at]
  simp [TwistedChannel.b0,TwistedChannel.b1]

#print axioms chart_at
#print axioms matrix_at
end
end JonesRec.Holonomic.Born23IndexRational811
