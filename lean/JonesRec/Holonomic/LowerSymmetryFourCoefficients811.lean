import JonesRec.Holonomic.LowerSymmetryFutureRational811
import JonesRec.Holonomic.LowerSymmetryFuturePrimitive811
import JonesRec.Holonomic.SecondSourceLowerBinding811
import JonesRec.Holonomic.ThirdSourceMoments811

/-! The compact original coefficients of lower symmetry rows 8,9,20,21.
Raw source pin: actual_integrated_lower_symmetry_char0_recipe.json,
SHA256 9ce001413134a3c449707c60e224cbb96cb4f877edce026bdc484f65f8c06e85.
F69/F70 are reused from the checked original future primitive table. -/
namespace JonesRec.Holonomic.LowerSymmetryFourCoefficients811
open LowerSymmetryFutureRational811 LowerSymmetryFutureTransport811
open SecondSourceDirectVolume811 ThirdSourceMoments811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def originalRowID : Fin 4 → ℕ := ![8,9,20,21]
def primitiveIndex : Fin 4 → Fin 12 := ![4,5,10,11]
def incidentIndex : Fin 4 → Fin 10 := ![3,3,8,8]
def directIndex : Fin 4 → Fin 8 := ![2,2,6,6]
def closedTail : Fin 4 → Fin 4 := ![0,1,0,1]
def topTail : Fin 4 → Fin 4 := ![2,3,2,3]
def closedColumn : Fin 4 → Fin 44 := ![12,13,32,33]
def topColumn : Fin 4 → Fin 44 := ![14,15,34,35]
def swappedColumn : Fin 4 → Fin 44 := ![8,9,10,11]
def quotientFirst : Fin 4 → Fin 130 := ![18,19,20,21]
def quotientSecond : Fin 4 → Fin 130 := ![64,65,80,81]
def lowerClosed : Fin 4 → Fin 32 := ![4,5,16,17]
def lowerTop : Fin 4 → Fin 32 := ![6,7,18,19]
def lowerOtherClosed : Fin 4 → Fin 32 := ![8,9,24,25]
def lowerOtherTop : Fin 4 → Fin 32 := ![10,11,26,27]

/-- Original fraction IDs [0,65,66,68,71,72], with their original signs. -/
def literalNumerator (v N : K) : Fin 6 → K :=
  ![-1,v^2-v^4*N^2,-v^2+v^4*N^2,-1+v^4*N^2,
    -v^6*N^2+v^8*N^4,v^6*N^2-v^8*N^4]
def literalDenominator (v N : K) : Fin 6 → K :=
  ![1,1,-1+v^6*N^4,v^2,-1+v^6*N^4,1-2*v^6*N^4+v^12*N^8]
def literalValue (v N : K) (i : Fin 6) : K := literalNumerator v N i/literalDenominator v N i

def A (v N : K) : K := v^2*N^2-1
def C (v N : K) : K := v^6*N^4-1
def R (v Y : K) : K := v^2*Y-1
def H (v N Y : K) : K := v^4*N^2*Y-1
def phi (v N Y : K) : K := Y-v^2*N^2
def q0 (v : K) : K := v^2
def q1 (v N Y : K) : K := v^2*phi v N Y/(Y*A v N*C v N)
def u00 (v Y : K) : K := v^2*Y/R v Y
def u01 (v N Y : K) : K := -(v^2*N^2-Y)*A v N/(N^2*(R v Y)^2*C v N)
def u11 (v N Y : K) : K := -(v^2*N^2-Y)*H v N Y/(N^2*(R v Y)^2)

structure Regular (v N Y : K) : Prop extends LowerSymmetryFutureRational811.Regular v N Y where
  color1 : A v N ≠ 0
  color3 : C v N ≠ 0

theorem regular_at (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    Regular v (v^n) ((v^k)^2) := by
  refine ⟨LowerSymmetryFutureRational811.regular_at v n k hk,?_,?_⟩
  · unfold A
    simp only [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  · unfold C
    simp only [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)

theorem original_quotient_zero (v N Y : K) :
    LowerSymmetryFuturePrimitive811.quotientValue v N Y 20=q0 v := by
  simp [LowerSymmetryFuturePrimitive811.quotientValue,
    LowerSymmetryFuturePrimitive811.quotientNumerator,
    LowerSymmetryFuturePrimitive811.originalDenominator,
    LowerSymmetryFuturePrimitive811.literalQuotientNumerator69,
    LowerSymmetryFuturePrimitive811.literalDenominator69,q0]

theorem original_quotient_one (v N Y : K) :
    LowerSymmetryFuturePrimitive811.quotientValue v N Y 21=q1 v N Y := by
  have hn : LowerSymmetryFuturePrimitive811.literalQuotientNumerator70 v N Y=v^2*phi v N Y := by
    unfold LowerSymmetryFuturePrimitive811.literalQuotientNumerator70 phi
    ring
  have hd : LowerSymmetryFuturePrimitive811.literalDenominator70 v N Y=Y*A v N*C v N := by
    unfold LowerSymmetryFuturePrimitive811.literalDenominator70 A C
    ring
  simpa [LowerSymmetryFuturePrimitive811.quotientValue,
    LowerSymmetryFuturePrimitive811.quotientNumerator,
    LowerSymmetryFuturePrimitive811.originalDenominator,q1] using congrArg (fun x => x) (by
      rw [hn,hd] : LowerSymmetryFuturePrimitive811.literalQuotientNumerator70 v N Y/
        LowerSymmetryFuturePrimitive811.literalDenominator70 v N Y=v^2*phi v N Y/(Y*A v N*C v N))

theorem local_scalar_delta (v N Y : K) (h : Regular v N Y) (x y : K) :
    q0 v*(u00 v Y*x+u01 v N Y*y)+q1 v N (v^2*Y)*(u11 v N Y*y)-
      (q0 v*x+q1 v N Y*y)=v^2/R v Y*x := by
  unfold q0 q1 u00 u01 u11 phi R H
  field_simp [h.v_ne,h.N_ne,h.Y_ne,h.self,h.color1,h.color3]
  unfold A C
  ring

theorem original_ambient_coefficient (v N Y : K) (h : Regular v N Y) :
    1-literalValue v N 3*literalShape v N Y 2=phi v N Y*v^2/R v Y := by
  simp [literalValue,literalNumerator,literalDenominator,literalShape,
    ThirdSourceMoments811.literalNumerator,ThirdSourceMoments811.literalDenominator,phi,R]
  field_simp [h.v_ne,h.self]
  ring

theorem original_lower_coefficients (v N : K) :
    literalValue v N 1 = -v^2*A v N ∧
    literalValue v N 2 = v^2*A v N/C v N ∧
    literalValue v N 4 = v^6*N^2*A v N/C v N ∧
    literalValue v N 5 = -v^6*N^2*A v N/(C v N)^2 := by
  have hd : 1-2*v^6*N^4+v^12*N^8=(C v N)^2 := by unfold C; ring
  have h0 : v^2-v^4*N^2 = -v^2*A v N := by unfold A; ring
  have h1 : -v^2+v^4*N^2 = v^2*A v N := by unfold A; ring
  have h2 : -v^6*N^2+v^8*N^4 = v^6*N^2*A v N := by unfold A; ring
  have h3 : v^6*N^2-v^8*N^4 = -v^6*N^2*A v N := by unfold A; ring
  have hc : -1+v^6*N^4=C v N := by unfold C; ring
  dsimp only [literalValue,literalNumerator,literalDenominator,Matrix.cons_val]
  rw [h0,h1,h2,h3,hd,hc]
  simp

#print axioms regular_at
#print axioms original_quotient_zero
#print axioms original_quotient_one
#print axioms local_scalar_delta
#print axioms original_ambient_coefficient
#print axioms original_lower_coefficients
end
end JonesRec.Holonomic.LowerSymmetryFourCoefficients811
