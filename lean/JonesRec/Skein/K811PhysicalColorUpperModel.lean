import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811
import JonesRec.Holonomic.PhysicalCoupledRow174811
namespace JonesRec.Skein.K811PhysicalColorUpperModel
open Holonomic.PhysicalSecondCreatedPrefix811 Holonomic.PhysicalSecondCreated811
open Holonomic.TerminalFirstRecovery811 Holonomic.TerminalFirstRecipes811
open Holonomic.PhysicalCoupledRow174811 Holonomic.PhysicalSecondPrimitiveTopCoefficients811
open QSeries
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
/-- The genuine created child's reciprocal quantum integer, in color variable N. -/
def childRational (v N : K) : K := (v-v⁻¹)/(v^3*N^2-(v^3*N^2)⁻¹)

theorem childRational_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    childRational v (v^n) = 1/qn v (2*(n : ℤ)+3) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hq : qn v (2*(n : ℤ)+3) = Q v (v^3*(v^n)^2) := by
    have hh := TwistedChannel.qn_sum_nat v hv n n 3
    simp only [zpow_ofNat] at hh
    convert hh using 1 <;> congr 1 <;> ring
  rw [hq]
  simp only [childRational,Q,one_div_div]

/-- Actual prefix row after the independently proved terminal source recovery. -/
def recovered6 (v N : K) : Fin 6 → K := ![
  mixedCoefficient v N-constantCoefficient v N*originalValue v N 1 66,
  0,
  mixedCoefficient v N-constantCoefficient v N*originalValue v N 1 66,
  -(constantCoefficient v N)*(originalValue v N 1 67+originalValue v N 1 69),
  0,
  childRational v N-constantCoefficient v N*(originalValue v N 1 68+originalValue v N 1 70)]
def recovered12 (v N : K) (j : Fin 12) : K :=
  recovered6 v N (finProdFinEquiv.symm j : Fin 6 × Fin 2).1

theorem actual_recovered12 (v : K) [Ore.QGeneric v] (n : ℕ) :
    Matrix.vecMul (serializedTerminalRow16 v n) (recoveryMatrix16x12 v (v^n)) =
      recovered12 v (v^n) := by
  funext j
  fin_cases j <;>
    norm_num [Matrix.vecMul,dotProduct,serializedTerminalRow16,terminalRow16,prefixRow,
      recoveryMatrix16x12,recoveryMatrix8x6,recovered12,recovered6,
      Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat] <;>
    first | (simp only [childRational_at,one_div]; ring) | ring

def upperModel (v N Z : K) : Fin 12 → K :=
  canonicalTop12 v N Z +
    Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z • recovered12 v N

theorem actual_upper_model (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    upperRow12 v n k3 (canonicalTop12 v (v^n) ((v^k3)^2)) =
      upperModel v (v^n) ((v^k3)^2) := by
  unfold upperRow12 upperModel
  rw [actual_recovered12]
#print axioms childRational_at
#print axioms actual_recovered12
#print axioms actual_upper_model
end
end JonesRec.Skein.K811PhysicalColorUpperModel
