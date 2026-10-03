import JonesRec.Holonomic.SecondSourceTerminalSource811

/-! Literal original pointwise terminal44-by16 source fractions. The finite
twelve-state constraints are not asserted by this pointwise embedding.
Source SHA256 98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93. -/
namespace JonesRec.Holonomic.SecondSourceTerminalBinding811
open QSeries QSeries.RacahNewton ThirdEndpointSource811 SecondSourceTerminalPoint811
open SecondSourceTerminalSource811 RankFourPrimitive811 RankFourPrimitiveBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

structure Regular (v N Z : K) : Prop where
  v_ne : v≠0
  N_ne : N≠0
  quantum : v^2-1≠0
  color3 : v^6*N^4-1≠0
  color2 : v^4*N^2-1≠0
  topPole : v^2*N^2-Z≠0

def literalNumerator (v N Z : K) : Fin 20 → K :=
  ![(1),(v^2*N^2+(-1)*v^4*N^4*Z+(-1)*v^8*N^6+v^10*N^8*Z),((-1)*v^2),((-1)),((-1)*v^4*N^2),((-1)*v^4*N^2+v^6*N^4*Z+v^10*N^6+(-1)*v^12*N^8*Z),((-1)+v^2*N^2*Z+v^6*N^4+(-1)*v^8*N^6*Z),(v^6*N^4+(-1)*v^8*N^6*Z),(v^2),(1),(v^4*N^2),(v^4*N^2+(-1)*v^6*N^4*Z+(-1)*v^10*N^6+v^12*N^8*Z),(1+(-1)*v^2*N^2*Z+(-1)*v^6*N^4+v^8*N^6*Z),((-1)*v^6*N^4+v^8*N^6*Z),((-1)+v^6*N^4),((-1)+N^2+v^6*N^4+(-1)*v^6*N^6),(v^2),((-1)*v^2+v^4*N^2*Z+2*v^8*N^4+(-2)*v^10*N^6*Z+(-1)*v^14*N^8+v^16*N^10*Z),((-1)+N^2+v^2*N^2*Z+(-1)*v^2*N^4*Z+2*v^6*N^4+(-2)*v^6*N^6+(-2)*v^8*N^6*Z+2*v^8*N^8*Z+(-1)*v^12*N^8+v^12*N^10+v^14*N^10*Z+(-1)*v^14*N^12*Z),(v^4*N^2+(-1)*v^6*N^4*Z+(-1)*v^10*N^6+v^12*N^8*Z)]
def literalDenominator (v N Z : K) : Fin 20 → K :=
  ![(1),(Z+(-1)*v^2*Z+(-1)*v^2*N^2+v^4*N^2),((-1)+v^2),((-1)*v^2*N^2),(1+(-1)*v^6*N^4),((-1)*Z+2*v^2*Z+v^2*N^2+(-1)*v^4*Z+(-2)*v^4*N^2+v^6*N^2),((-1)*Z+v^2*Z+v^2*N^2+(-1)*v^4*N^2),((-1)*Z+v^2*Z+v^2*N^2+(-1)*v^4*N^2),(1+(-1)*v^2),(v^2*N^2),((-1)+v^6*N^4),(Z+(-2)*v^2*Z+(-1)*v^2*N^2+v^4*Z+2*v^4*N^2+(-1)*v^6*N^2),(Z+(-1)*v^2*Z+(-1)*v^2*N^2+v^4*N^2),(Z+(-1)*v^2*Z+(-1)*v^2*N^2+v^4*N^2),((-1)*N^2+v^2*N^2+v^4*N^4+(-1)*v^6*N^4),(v^2*N^4+(-1)*v^4*N^4+(-1)*v^6*N^6+v^8*N^6),((-1)+v^4*N^2),((-1)*Z+2*v^2*Z+v^2*N^2+(-1)*v^4*Z+(-2)*v^4*N^2+v^4*N^2*Z+v^6*N^2+(-2)*v^6*N^2*Z+(-1)*v^6*N^4+v^8*N^2*Z+2*v^8*N^4+(-1)*v^10*N^4),(N^2*Z+(-2)*v^2*N^2*Z+(-1)*v^2*N^4+v^4*N^2*Z+2*v^4*N^4+(-1)*v^4*N^4*Z+(-1)*v^6*N^4+2*v^6*N^4*Z+v^6*N^6+(-1)*v^8*N^4*Z+(-2)*v^8*N^6+v^10*N^6),((-1)*Z+v^2*Z+v^2*N^2+(-1)*v^4*N^2+v^4*N^2*Z+(-1)*v^6*N^2*Z+(-1)*v^6*N^4+v^8*N^4)]
def literalCoefficient (v N Z : K) (f : Fin 20) : K := literalNumerator v N Z f/literalDenominator v N Z f
def primitiveFactor (v N Z : K) : Fin 9 → K :=
  ![((-1)+v),(1+v),(Z+(-1)*v^2*N^2),(N),(v),((-1)+v^3*N^2),(1+v^3*N^2),((-1)+v^2*N),(1+v^2*N)]
def factorDenominator (v N Z : K) : Fin 20 → K :=
  ![(1),(-1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1*(primitiveFactor v N Z 2)^1,(1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1,(-1)*(primitiveFactor v N Z 3)^2*(primitiveFactor v N Z 4)^2,(-1)*(primitiveFactor v N Z 5)^1*(primitiveFactor v N Z 6)^1,(-1)*(primitiveFactor v N Z 0)^2*(primitiveFactor v N Z 1)^2*(primitiveFactor v N Z 2)^1,(1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1*(primitiveFactor v N Z 2)^1,(1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1*(primitiveFactor v N Z 2)^1,(-1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1,(1)*(primitiveFactor v N Z 3)^2*(primitiveFactor v N Z 4)^2,(1)*(primitiveFactor v N Z 5)^1*(primitiveFactor v N Z 6)^1,(1)*(primitiveFactor v N Z 0)^2*(primitiveFactor v N Z 1)^2*(primitiveFactor v N Z 2)^1,(-1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1*(primitiveFactor v N Z 2)^1,(-1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1*(primitiveFactor v N Z 2)^1,(-1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1*(primitiveFactor v N Z 3)^2*(primitiveFactor v N Z 7)^1*(primitiveFactor v N Z 8)^1,(1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1*(primitiveFactor v N Z 4)^2*(primitiveFactor v N Z 3)^4*(primitiveFactor v N Z 7)^1*(primitiveFactor v N Z 8)^1,(1)*(primitiveFactor v N Z 7)^1*(primitiveFactor v N Z 8)^1,(1)*(primitiveFactor v N Z 0)^2*(primitiveFactor v N Z 1)^2*(primitiveFactor v N Z 7)^1*(primitiveFactor v N Z 8)^1*(primitiveFactor v N Z 2)^1,(-1)*(primitiveFactor v N Z 3)^2*(primitiveFactor v N Z 0)^2*(primitiveFactor v N Z 1)^2*(primitiveFactor v N Z 7)^1*(primitiveFactor v N Z 8)^1*(primitiveFactor v N Z 2)^1,(-1)*(primitiveFactor v N Z 0)^1*(primitiveFactor v N Z 1)^1*(primitiveFactor v N Z 7)^1*(primitiveFactor v N Z 8)^1*(primitiveFactor v N Z 2)^1]

theorem denominator_factor_binding (v N Z : K) (f : Fin 20) :
    literalDenominator v N Z f=factorDenominator v N Z f := by
  fin_cases f <;> simp [literalDenominator,factorDenominator,primitiveFactor] <;> ring

theorem primitive_factor_ne (v N Z : K) (h : Regular v N Z) (f : Fin 9) : primitiveFactor v N Z f≠0 := by
  fin_cases f
  · change -1+v≠0
    intro hz
    apply h.quantum
    linear_combination (v+1)*hz
  · change 1+v≠0
    intro hz
    apply h.quantum
    linear_combination (v-1)*hz
  · change Z+(-1)*v^2*N^2≠0
    intro hz
    exact h.topPole (by linear_combination -hz)
  · exact h.N_ne
  · exact h.v_ne
  · change -1+v^3*N^2≠0
    intro hz
    apply h.color3
    linear_combination (v^3*N^2+1)*hz
  · change 1+v^3*N^2≠0
    intro hz
    apply h.color3
    linear_combination (v^3*N^2-1)*hz
  · change -1+v^2*N≠0
    intro hz
    apply h.color2
    linear_combination (v^2*N+1)*hz
  · change 1+v^2*N≠0
    intro hz
    apply h.color2
    linear_combination (v^2*N-1)*hz

theorem literal_denominator_ne (v N Z : K) (h : Regular v N Z) (f : Fin 20) :
    literalDenominator v N Z f≠0 := by
  rw [denominator_factor_binding]
  have hp := primitive_factor_ne v N Z h
  fin_cases f <;>
    simp only [factorDenominator,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  all_goals repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hp 0 | exact hp 1 | exact hp 2 | exact hp 3 | exact hp 4 | exact hp 5 | exact hp 6 | exact hp 7 | exact hp 8 | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero

def compactNumerator (v N : K) : Fin 7 → K :=
  ![1,-v^2,1,v^4*N^2,-(v^6*N^4-1),(v^6*N^4-1)*(1-N^2),v^2]
def compactDenominator (v N : K) : Fin 7 → K :=
  ![1,v^2-1,v^2*N^2,v^6*N^4-1,N^2*(v^2-1)*(v^4*N^2-1),
    v^2*N^4*(v^2-1)*(v^4*N^2-1),v^4*N^2-1]
def positiveNumerator (v N Z : K) : K := v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)
def positiveDenominator (v N Z : K) : K := (v^2-1)*(v^2*N^2-Z)
def targetNumerator (v N Z : K) : Fin 20 → K :=
  ![compactNumerator v N 0,compactNumerator v N 0*positiveNumerator v N Z,compactNumerator v N 1,compactNumerator v N 2,compactNumerator v N 3,compactNumerator v N 1*positiveNumerator v N Z,compactNumerator v N 2*positiveNumerator v N Z,compactNumerator v N 3*positiveNumerator v N Z,compactNumerator v N 1,compactNumerator v N 2,compactNumerator v N 3,compactNumerator v N 1*positiveNumerator v N Z,compactNumerator v N 2*positiveNumerator v N Z,compactNumerator v N 3*positiveNumerator v N Z,compactNumerator v N 4,compactNumerator v N 5,compactNumerator v N 6,compactNumerator v N 4*positiveNumerator v N Z,compactNumerator v N 5*positiveNumerator v N Z,compactNumerator v N 6*positiveNumerator v N Z]
def targetDenominator (v N Z : K) : Fin 20 → K :=
  ![compactDenominator v N 0,compactDenominator v N 0*positiveDenominator v N Z,compactDenominator v N 1,compactDenominator v N 2,compactDenominator v N 3,compactDenominator v N 1*positiveDenominator v N Z,compactDenominator v N 2*positiveDenominator v N Z,compactDenominator v N 3*positiveDenominator v N Z,compactDenominator v N 1,compactDenominator v N 2,compactDenominator v N 3,compactDenominator v N 1*positiveDenominator v N Z,compactDenominator v N 2*positiveDenominator v N Z,compactDenominator v N 3*positiveDenominator v N Z,compactDenominator v N 4,compactDenominator v N 5,compactDenominator v N 6,compactDenominator v N 4*positiveDenominator v N Z,compactDenominator v N 5*positiveDenominator v N Z,compactDenominator v N 6*positiveDenominator v N Z]

theorem target_denominator_ne (v N Z : K) (h : Regular v N Z) (f : Fin 20) :
    targetDenominator v N Z f≠0 := by
  have hc (i : Fin 7) : compactDenominator v N i≠0 := by
    fin_cases i <;> simp only [compactDenominator,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    all_goals repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.v_ne | exact h.N_ne | exact h.quantum | exact h.color2 | exact h.color3 | exact one_ne_zero
  have hp : positiveDenominator v N Z≠0 := mul_ne_zero h.quantum h.topPole
  fin_cases f
  · change compactDenominator v N 0≠0
    exact hc 0
  · change compactDenominator v N 0*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 0) hp
  · change compactDenominator v N 1≠0
    exact hc 1
  · change compactDenominator v N 2≠0
    exact hc 2
  · change compactDenominator v N 3≠0
    exact hc 3
  · change compactDenominator v N 1*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 1) hp
  · change compactDenominator v N 2*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 2) hp
  · change compactDenominator v N 3*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 3) hp
  · change compactDenominator v N 1≠0
    exact hc 1
  · change compactDenominator v N 2≠0
    exact hc 2
  · change compactDenominator v N 3≠0
    exact hc 3
  · change compactDenominator v N 1*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 1) hp
  · change compactDenominator v N 2*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 2) hp
  · change compactDenominator v N 3*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 3) hp
  · change compactDenominator v N 4≠0
    exact hc 4
  · change compactDenominator v N 5≠0
    exact hc 5
  · change compactDenominator v N 6≠0
    exact hc 6
  · change compactDenominator v N 4*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 4) hp
  · change compactDenominator v N 5*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 5) hp
  · change compactDenominator v N 6*positiveDenominator v N Z≠0
    exact mul_ne_zero (hc 6) hp

theorem cross_binding (v N Z : K) (f : Fin 20) :
    literalNumerator v N Z f*targetDenominator v N Z f=
      targetNumerator v N Z f*literalDenominator v N Z f := by
  fin_cases f
  · change (1)*((1))=((1))*(1)
    ring
  · change (v^2*N^2+(-1)*v^4*N^4*Z+(-1)*v^8*N^6+v^10*N^8*Z)*((1)*((v^2-1)*(v^2*N^2-Z)))=((1)*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*(Z+(-1)*v^2*Z+(-1)*v^2*N^2+v^4*N^2)
    ring
  · change ((-1)*v^2)*((v^2-1))=(((-v^2)))*((-1)+v^2)
    ring
  · change ((-1))*((v^2*N^2))=((1))*((-1)*v^2*N^2)
    ring
  · change ((-1)*v^4*N^2)*((v^6*N^4-1))=((v^4*N^2))*(1+(-1)*v^6*N^4)
    ring
  · change ((-1)*v^4*N^2+v^6*N^4*Z+v^10*N^6+(-1)*v^12*N^8*Z)*((v^2-1)*((v^2-1)*(v^2*N^2-Z)))=(((-v^2))*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*((-1)*Z+2*v^2*Z+v^2*N^2+(-1)*v^4*Z+(-2)*v^4*N^2+v^6*N^2)
    ring
  · change ((-1)+v^2*N^2*Z+v^6*N^4+(-1)*v^8*N^6*Z)*((v^2*N^2)*((v^2-1)*(v^2*N^2-Z)))=((1)*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*((-1)*Z+v^2*Z+v^2*N^2+(-1)*v^4*N^2)
    ring
  · change (v^6*N^4+(-1)*v^8*N^6*Z)*((v^6*N^4-1)*((v^2-1)*(v^2*N^2-Z)))=((v^4*N^2)*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*((-1)*Z+v^2*Z+v^2*N^2+(-1)*v^4*N^2)
    ring
  · change (v^2)*((v^2-1))=(((-v^2)))*(1+(-1)*v^2)
    ring
  · change (1)*((v^2*N^2))=((1))*(v^2*N^2)
    ring
  · change (v^4*N^2)*((v^6*N^4-1))=((v^4*N^2))*((-1)+v^6*N^4)
    ring
  · change (v^4*N^2+(-1)*v^6*N^4*Z+(-1)*v^10*N^6+v^12*N^8*Z)*((v^2-1)*((v^2-1)*(v^2*N^2-Z)))=(((-v^2))*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*(Z+(-2)*v^2*Z+(-1)*v^2*N^2+v^4*Z+2*v^4*N^2+(-1)*v^6*N^2)
    ring
  · change (1+(-1)*v^2*N^2*Z+(-1)*v^6*N^4+v^8*N^6*Z)*((v^2*N^2)*((v^2-1)*(v^2*N^2-Z)))=((1)*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*(Z+(-1)*v^2*Z+(-1)*v^2*N^2+v^4*N^2)
    ring
  · change ((-1)*v^6*N^4+v^8*N^6*Z)*((v^6*N^4-1)*((v^2-1)*(v^2*N^2-Z)))=((v^4*N^2)*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*(Z+(-1)*v^2*Z+(-1)*v^2*N^2+v^4*N^2)
    ring
  · change ((-1)+v^6*N^4)*((N^2*(v^2-1)*(v^4*N^2-1)))=(((-(v^6*N^4-1))))*((-1)*N^2+v^2*N^2+v^4*N^4+(-1)*v^6*N^4)
    ring
  · change ((-1)+N^2+v^6*N^4+(-1)*v^6*N^6)*((v^2*N^4*(v^2-1)*(v^4*N^2-1)))=(((v^6*N^4-1)*(1-N^2)))*(v^2*N^4+(-1)*v^4*N^4+(-1)*v^6*N^6+v^8*N^6)
    ring
  · change (v^2)*((v^4*N^2-1))=((v^2))*((-1)+v^4*N^2)
    ring
  · change ((-1)*v^2+v^4*N^2*Z+2*v^8*N^4+(-2)*v^10*N^6*Z+(-1)*v^14*N^8+v^16*N^10*Z)*((N^2*(v^2-1)*(v^4*N^2-1))*((v^2-1)*(v^2*N^2-Z)))=(((-(v^6*N^4-1)))*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*((-1)*Z+2*v^2*Z+v^2*N^2+(-1)*v^4*Z+(-2)*v^4*N^2+v^4*N^2*Z+v^6*N^2+(-2)*v^6*N^2*Z+(-1)*v^6*N^4+v^8*N^2*Z+2*v^8*N^4+(-1)*v^10*N^4)
    ring
  · change ((-1)+N^2+v^2*N^2*Z+(-1)*v^2*N^4*Z+2*v^6*N^4+(-2)*v^6*N^6+(-2)*v^8*N^6*Z+2*v^8*N^8*Z+(-1)*v^12*N^8+v^12*N^10+v^14*N^10*Z+(-1)*v^14*N^12*Z)*((v^2*N^4*(v^2-1)*(v^4*N^2-1))*((v^2-1)*(v^2*N^2-Z)))=(((v^6*N^4-1)*(1-N^2))*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*(N^2*Z+(-2)*v^2*N^2*Z+(-1)*v^2*N^4+v^4*N^2*Z+2*v^4*N^4+(-1)*v^4*N^4*Z+(-1)*v^6*N^4+2*v^6*N^4*Z+v^6*N^6+(-1)*v^8*N^4*Z+(-2)*v^8*N^6+v^10*N^6)
    ring
  · change (v^4*N^2+(-1)*v^6*N^4*Z+(-1)*v^10*N^6+v^12*N^8*Z)*((v^4*N^2-1)*((v^2-1)*(v^2*N^2-Z)))=((v^2)*(v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)))*((-1)*Z+v^2*Z+v^2*N^2+(-1)*v^4*N^2+v^4*N^2*Z+(-1)*v^6*N^2*Z+(-1)*v^6*N^4+v^8*N^4)
    ring

def targetRecipe (v N Z : K) : Fin 20 → K :=
  ![1,positiveRatio v N Z,mixedClosedFactor v,mixedPoleFactor v N,mixedTopFactor v N,
    mixedClosedFactor v*positiveRatio v N Z,mixedPoleFactor v N*positiveRatio v N Z,mixedTopFactor v N*positiveRatio v N Z,
    mixedClosedFactor v,mixedPoleFactor v N,mixedTopFactor v N,
    mixedClosedFactor v*positiveRatio v N Z,mixedPoleFactor v N*positiveRatio v N Z,mixedTopFactor v N*positiveRatio v N Z,
    selfClosedFactor v N,selfPoleFactor v N,selfTopFactor v N,
    selfClosedFactor v N*positiveRatio v N Z,selfPoleFactor v N*positiveRatio v N Z,selfTopFactor v N*positiveRatio v N Z]

theorem target_fraction_binding (v N Z : K) (f : Fin 20) :
    targetNumerator v N Z f/targetDenominator v N Z f=targetRecipe v N Z f := by
  have hc (i : Fin 7) : compactNumerator v N i/compactDenominator v N i=(
    ![1,mixedClosedFactor v,mixedPoleFactor v N,mixedTopFactor v N,selfClosedFactor v N,selfPoleFactor v N,selfTopFactor v N] : Fin 7 → K) i := by
    fin_cases i <;> simp [compactNumerator,compactDenominator,mixedClosedFactor,mixedPoleFactor,mixedTopFactor,selfClosedFactor,selfPoleFactor,selfTopFactor]
  fin_cases f
  · change compactNumerator v N 0/compactDenominator v N 0=1
    exact hc 0
  · simp [targetNumerator,targetDenominator,targetRecipe,compactNumerator,compactDenominator,positiveNumerator,positiveDenominator,positiveRatio]
  · change compactNumerator v N 1/compactDenominator v N 1=mixedClosedFactor v
    exact hc 1
  · change compactNumerator v N 2/compactDenominator v N 2=mixedPoleFactor v N
    exact hc 2
  · change compactNumerator v N 3/compactDenominator v N 3=mixedTopFactor v N
    exact hc 3
  · change (compactNumerator v N 1*positiveNumerator v N Z)/(compactDenominator v N 1*positiveDenominator v N Z)=mixedClosedFactor v*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl
  · change (compactNumerator v N 2*positiveNumerator v N Z)/(compactDenominator v N 2*positiveDenominator v N Z)=mixedPoleFactor v N*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl
  · change (compactNumerator v N 3*positiveNumerator v N Z)/(compactDenominator v N 3*positiveDenominator v N Z)=mixedTopFactor v N*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl
  · change compactNumerator v N 1/compactDenominator v N 1=mixedClosedFactor v
    exact hc 1
  · change compactNumerator v N 2/compactDenominator v N 2=mixedPoleFactor v N
    exact hc 2
  · change compactNumerator v N 3/compactDenominator v N 3=mixedTopFactor v N
    exact hc 3
  · change (compactNumerator v N 1*positiveNumerator v N Z)/(compactDenominator v N 1*positiveDenominator v N Z)=mixedClosedFactor v*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl
  · change (compactNumerator v N 2*positiveNumerator v N Z)/(compactDenominator v N 2*positiveDenominator v N Z)=mixedPoleFactor v N*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl
  · change (compactNumerator v N 3*positiveNumerator v N Z)/(compactDenominator v N 3*positiveDenominator v N Z)=mixedTopFactor v N*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl
  · change compactNumerator v N 4/compactDenominator v N 4=selfClosedFactor v N
    exact hc 4
  · change compactNumerator v N 5/compactDenominator v N 5=selfPoleFactor v N
    exact hc 5
  · change compactNumerator v N 6/compactDenominator v N 6=selfTopFactor v N
    exact hc 6
  · change (compactNumerator v N 4*positiveNumerator v N Z)/(compactDenominator v N 4*positiveDenominator v N Z)=selfClosedFactor v N*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl
  · change (compactNumerator v N 5*positiveNumerator v N Z)/(compactDenominator v N 5*positiveDenominator v N Z)=selfPoleFactor v N*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl
  · change (compactNumerator v N 6*positiveNumerator v N Z)/(compactDenominator v N 6*positiveDenominator v N Z)=selfTopFactor v N*positiveRatio v N Z
    rw [← div_mul_div_comm,hc]
    rfl

theorem literal_fraction_binding (v N Z : K) (h : Regular v N Z) (f : Fin 20) :
    literalCoefficient v N Z f=targetRecipe v N Z f := by
  rw [literalCoefficient,← target_fraction_binding]
  exact (div_eq_div_iff (literal_denominator_ne v N Z h f) (target_denominator_ne v N Z h f)).2
    (cross_binding v N Z f)

def coefficientIndex (i : Fin 11) (t : Fin 4) (a : Fin 8) : Option (Fin 20) :=
  let b := (Boundary13State811.tailBits t).1=0
  if (i=0 ∧ a=0) ∨ (i=1 ∧ a=1) ∨ (i=2 ∧ a=2) ∨ (i=4 ∧ a=3) ∨
      (i=5 ∧ a=4) ∨ (i=6 ∧ a=5) ∨ (i=7 ∧ a=6) ∨ (i=10 ∧ a=7) then some (if b then 0 else 1)
  else if i=3 ∧ a=0 then some (if b then 2 else 5)
  else if i=3 ∧ a=1 then some (if b then 3 else 6)
  else if i=3 ∧ a=2 then some (if b then 4 else 7)
  else if i=8 ∧ a=3 then some (if b then 8 else 11)
  else if i=8 ∧ a=4 then some (if b then 9 else 12)
  else if i=8 ∧ a=6 then some (if b then 10 else 13)
  else if i=9 ∧ a=3 then some (if b then 14 else 17)
  else if i=9 ∧ a=5 then some (if b then 15 else 18)
  else if i=9 ∧ a=6 then some (if b then 16 else 19)
  else none

def originalPointMatrix (v N Z : K) : Matrix (Fin 11 × Fin 4) (Fin 8 × Fin 2) K := fun it ad =>
  if (Boundary13State811.tailBits it.2).2=ad.2 then
    match coefficientIndex it.1 it.2 ad.1 with
    | none => 0
    | some f => literalCoefficient v N Z f
  else 0

theorem original_point_binding (v N Z : K) (h : Regular v N Z) :
    originalPointMatrix v N Z=terminalMatrix v N Z := by
  ext it ad
  rcases it with ⟨i,t⟩
  rcases ad with ⟨a,d⟩
  fin_cases i <;> fin_cases t <;> fin_cases a <;> fin_cases d <;>
    simp [originalPointMatrix,coefficientIndex,literal_fraction_binding v N Z h,targetRecipe,
      terminalMatrix,terminalIncidentMatrix,tailFactor,Boundary13State811.tailBits]

def originalSerializedPointMatrix (v N Z : K) : Matrix (Fin 44) (Fin 16) K := fun i a =>
  originalPointMatrix v N Z (finProdFinEquiv.symm i) (finProdFinEquiv.symm a)

theorem original_serialized_binding (v N Z : K) (h : Regular v N Z) :
    originalSerializedPointMatrix v N Z=serializedTerminalMatrix v N Z := by
  ext i a
  exact congrFun (congrFun (original_point_binding v N Z h) (finProdFinEquiv.symm i)) (finProdFinEquiv.symm a)

theorem regular_at (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) :
    Regular v (v^n) ((v^k3)^2) := by
  have h := RankFourPrimitive811.regular_lattice v n 0
  have hc : v^6*(v^n)^4-1≠0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (6+n*4) (by omega)
  exact ⟨h.v_ne,h.N_ne,h.quantum,hc,h.color2,lower_pole_ne v n k3 hk⟩

theorem original_point_guards_at (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) (f : Fin 20) :
    literalDenominator v (v^n) ((v^k3)^2) f≠0 := literal_denominator_ne _ _ _ (regular_at v n k3 hk) f

theorem actual_original_terminal_point (v : K) [Ore.QGeneric v] (n k3 : ℕ) (hk : k3≤n) :
    serializedSource44 v n n k3=(originalSerializedPointMatrix v (v^n) ((v^k3)^2)).mulVec
      (serializedTerminalSource16 v n k3) := by
  rw [original_serialized_binding _ _ _ (regular_at v n k3 hk)]
  exact actual_serialized_terminal v n k3 hk

theorem actual_original_terminal_contraction {m : ℕ} (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (hk : k3≤n) (A : Matrix (Fin m) (Fin 44) K) :
    A.mulVec (serializedSource44 v n n k3)=
      (A*originalSerializedPointMatrix v (v^n) ((v^k3)^2)).mulVec
        (serializedTerminalSource16 v n k3) := by
  rw [actual_original_terminal_point v n k3 hk,Matrix.mulVec_mulVec]

#print axioms actual_original_terminal_contraction
#print axioms denominator_factor_binding
#print axioms primitive_factor_ne
#print axioms literal_denominator_ne
#print axioms target_denominator_ne
#print axioms cross_binding
#print axioms target_fraction_binding
#print axioms literal_fraction_binding
#print axioms original_point_binding
#print axioms original_serialized_binding
#print axioms regular_at
#print axioms original_point_guards_at
#print axioms actual_original_terminal_point
end
end JonesRec.Holonomic.SecondSourceTerminalBinding811
