import JonesRec.Skein.PeripheralOreRewrite

/-! Ordered meridian/longitude identity in the genuine Laurent Ore algebra.
Only the coefficient-action conventions enter, never a knot relation. -/
namespace JonesRec.Skein.PeripheralOreRewrite
open Multiplicative SkewMonoidAlgebra
noncomputable section
variable {R : Type*} [Field R] [MulSemiringAction (Multiplicative ℤ) R]

def longitude : LaurentOre R := monomial 1 (-1) + monomial (-1) (-1)
def meridian (M : R) : LaurentOre R := C (-(M+M⁻¹))
def backwardWeight (v M : R) : R := v⁻¹*M+v*M⁻¹

/-- λμ+bλ is a forward operator; the backward terms cancel exactly.
The two premises are precisely the +1 and -1 Ore coefficient actions. -/
theorem ordered_raising (v M : R)
    (hp : (ofAdd (1 : ℤ) • (M+M⁻¹) : R) = v*M+v⁻¹*M⁻¹)
    (hm : (ofAdd (-1 : ℤ) • (M+M⁻¹) : R) = v⁻¹*M+v*M⁻¹) :
    longitude * meridian M + C (backwardWeight v M) * longitude =
      monomial 1 ((v-v⁻¹)*(M-M⁻¹)) := by
  have hpn : (ofAdd (1 : ℤ) • (-(M+M⁻¹)) : R) = -(v*M+v⁻¹*M⁻¹) := by
    rw [smul_neg,hp]
  have hmn : (ofAdd (-1 : ℤ) • (-(M+M⁻¹)) : R) = -(v⁻¹*M+v*M⁻¹) := by
    rw [smul_neg,hm]
  unfold longitude meridian C
  rw [add_mul,mul_add,monomial_mul,monomial_mul,monomial_mul,monomial_mul]
  simp only [add_zero,zero_add,show (ofAdd (0 : ℤ) : Multiplicative ℤ)=1 from rfl,
    one_smul,hpn,hmn]
  ext i
  by_cases hi : i = ofAdd (1 : ℤ) <;> by_cases hj : i = ofAdd (-1 : ℤ)
  all_goals simp [monomial,backwardWeight,hi,hj] <;> ring

#print axioms ordered_raising
end
end JonesRec.Skein.PeripheralOreRewrite
