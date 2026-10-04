import JonesRec.Skein.K811Color2MovingPoleBornChild811

/-! Shared affine-over-linear form of the actual retained coefficient row.
All expressions come from the original saved polynomial coefficients. -/
namespace JonesRec.Skein.K811Color2MovingPoleRetainedAffine811
open K811Color2FirstAxisMovingPoleProducts811 K811Color2MovingPoleRetained811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def numerator (v N Y : K) : Fin 13 → K := ![coefficientNumerator0 v N Y, coefficientNumerator1 v N Y, coefficientNumerator2 v N Y, coefficientNumerator3 v N Y, coefficientNumerator4 v N Y, coefficientNumerator5 v N Y, coefficientNumerator6 v N Y, coefficientNumerator7 v N Y, coefficientNumerator8 v N Y, coefficientNumerator9 v N Y, coefficientNumerator10 v N Y, coefficientNumerator11 v N Y, coefficientNumerator12 v N Y]
def denominator (v N Y : K) : Fin 13 → K := ![coefficientDenominator0 v N Y, coefficientDenominator1 v N Y, coefficientDenominator2 v N Y, coefficientDenominator3 v N Y, coefficientDenominator4 v N Y, coefficientDenominator5 v N Y, coefficientDenominator6 v N Y, coefficientDenominator7 v N Y, coefficientDenominator8 v N Y, coefficientDenominator9 v N Y, coefficientDenominator10 v N Y, coefficientDenominator11 v N Y, coefficientDenominator12 v N Y]
def slope (v N : K) (i : Fin 13) : K := denominator v N 0 i-denominator v N 1 i
def intercept (v N : K) (i : Fin 13) : K := numerator v N 0 i / slope v N i
def linearPart (v N : K) (i : Fin 13) : K :=
  (numerator v N 1 i-numerator v N 0 i) / slope v N i

theorem numerator_affine (v N Y : K) (i : Fin 13) :
    numerator v N Y i = numerator v N 0 i+(numerator v N 1 i-numerator v N 0 i)*Y := by
  fin_cases i
  · simp [numerator,coefficientNumerator0] <;> ring
  · simp [numerator,coefficientNumerator1] <;> ring
  · simp [numerator,coefficientNumerator2] <;> ring
  · simp [numerator,coefficientNumerator3] <;> ring
  · simp [numerator,coefficientNumerator4] <;> ring
  · simp [numerator,coefficientNumerator5] <;> ring
  · simp [numerator,coefficientNumerator6] <;> ring
  · simp [numerator,coefficientNumerator7] <;> ring
  · simp [numerator,coefficientNumerator8] <;> ring
  · simp [numerator,coefficientNumerator9] <;> ring
  · simp [numerator,coefficientNumerator10] <;> ring
  · simp [numerator,coefficientNumerator11] <;> ring
  · simp [numerator,coefficientNumerator12] <;> ring

theorem denominator_factor (v N Y : K) (i : Fin 13) (hi : i≠3 ∧ i≠9) :
    denominator v N Y i = slope v N i*(v^4*N^2-Y) := by
  fin_cases i
  · simp [denominator,slope,coefficientDenominator0] <;> ring
  · simp [denominator,slope,coefficientDenominator1] <;> ring
  · simp [denominator,slope,coefficientDenominator2] <;> ring
  · simp at hi
  · simp [denominator,slope,coefficientDenominator4] <;> ring
  · simp [denominator,slope,coefficientDenominator5] <;> ring
  · simp [denominator,slope,coefficientDenominator6] <;> ring
  · simp [denominator,slope,coefficientDenominator7] <;> ring
  · simp [denominator,slope,coefficientDenominator8] <;> ring
  · simp at hi
  · simp [denominator,slope,coefficientDenominator10] <;> ring
  · simp [denominator,slope,coefficientDenominator11] <;> ring
  · simp [denominator,slope,coefficientDenominator12] <;> ring

/-- Exact normal form; zero coefficient entries require no denominator guard. -/
theorem saved_affine (v N Y : K) (i : Fin 13) :
    savedCoefficient v N Y i = (intercept v N i+linearPart v N i*Y)/(v^4*N^2-Y) := by
  by_cases h3 : i=3
  · subst i
    simp [savedCoefficient,intercept,linearPart,numerator,coefficientNumerator3]
  by_cases h9 : i=9
  · subst i
    simp [savedCoefficient,intercept,linearPart,numerator,coefficientNumerator9]
  have he : savedCoefficient v N Y i = numerator v N Y i / denominator v N Y i := by
    fin_cases i <;> rfl
  rw [he,denominator_factor v N Y i ⟨h3,h9⟩,numerator_affine]
  simp only [intercept,linearPart,div_eq_mul_inv,mul_inv_rev]
  ring

/-- The original linear elimination from thirteen coefficients to eleven. -/
def retain (v N : K) (a : Fin 13 → K) : Fin 11 → K :=
  ![a 0,a 1,a 2,a 4,a 5,a 6,a 7,
    a 8-a 12*Holonomic.RankFourPrimitive811.gConst v N,a 10,
    a 11-a 12*Holonomic.RankFourPrimitive811.gSelf v N,
    -a 12*Holonomic.RankFourPrimitiveBinding811.literalBirth v N]

def retainedIntercept (v N : K) : Fin 11 → K := retain v N (intercept v N)
def retainedLinearPart (v N : K) : Fin 11 → K := retain v N (linearPart v N)

/-- Every actual retained coefficient has the same single remaining-index pole. -/
theorem retained_affine (v N Y : K) (j : Fin 11) :
    retainedCoefficient v N Y j =
      (retainedIntercept v N j+retainedLinearPart v N j*Y)/(v^4*N^2-Y) := by
  fin_cases j <;>
    simp [retainedCoefficient,retainedIntercept,retainedLinearPart,retain,
      saved_affine,div_eq_mul_inv] <;> ring

/-- Complete rational born row, including both child contributions. -/
theorem actual_retained_row (v : K) [JonesRec.Ore.QGeneric v]
    (n k : ℕ) (hk : k≤n) (j : Fin 11) :
    K811Color2MovingPoleBornRows811.retainedRow v (v^n) (v^k) j =
      K811Color2MovingPoleBornCommon811.compact v (v^n) (v^k) *
        (v*((retainedIntercept v (v^n) j+retainedLinearPart v (v^n) j*(v^k)^2) /
          (v^4*(v^n)^2-(v^k)^2)) +
          if j=10 then K811Color2MovingPoleBornRows811.childCoefficient v (v^n) else 0) := by
  classical
  simp only [K811Color2MovingPoleBornRows811.retainedRow,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pi.single_apply]
  rw [K811Color2MovingPoleBornCommon811.actual_common v n k hk,retained_affine]
  split_ifs <;> ring

#print axioms retained_affine
#print axioms actual_retained_row
#print axioms numerator_affine
#print axioms denominator_factor
#print axioms saved_affine
end
end JonesRec.Skein.K811Color2MovingPoleRetainedAffine811
