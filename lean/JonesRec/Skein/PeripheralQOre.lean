import JonesRec.Skein.PeripheralLaurentConventions

/-! Specialization to the existing QRat coefficient field, extended from
forward q-Weyl shifts to integer Laurent shifts via the same automorphism. -/
namespace JonesRec.Skein.PeripheralQOre
open JonesRec.Ore Multiplicative
open PeripheralOreRewrite
noncomputable section
variable {K : Type*} [Field K]

instance integerShift (v : K) : MulSemiringAction (Multiplicative ℤ) (QRat K v) :=
  MulSemiringAction.compHom _ (zpowersHom (RingAut (QRat K v)) (QRat.shiftAut v))

theorem integerShift_nat (v : K) (d : ℕ) (a : QRat K v) :
    (ofAdd (d : ℤ) • a : QRat K v) = (ofAdd d • a : QRat K v) := by
  change (QRat.shiftAut v ^ (d : ℤ)) a = (QRat.shiftAut v ^ d) a
  rw [zpow_natCast]

def V (v : K) : QRat K v := algebraMap K (QRat K v) v
def M (v : K) : QRat K v := QRat.ofRat v RatFunc.X
def Z (v : K) (j : ℕ) : QRat K v := V v ^ j * M v - (V v ^ j * M v)⁻¹
def t (v : K) : QRat K v := V v - (V v)⁻¹

theorem forward_M (v : K) (hv : v ≠ 0) (d : ℕ) :
    (ofAdd d • M v : QRat K v) = V v ^ d * M v := by
  rw [M,QRat.smul_X hv]
  simp only [V,QRat.algebraMap_eq,map_mul,map_pow]

theorem forward_V (v : K) (d : ℕ) :
    (ofAdd d • V v : QRat K v) = V v := QRat.smul_algebraMap d v

theorem forward_gap (v : K) (hv : v ≠ 0) (d : ℕ) :
    (ofAdd (d : ℤ) • (t v * Z v 0) : QRat K v) = t v * Z v d := by
  rw [integerShift_nat]
  change (MulSemiringAction.toRingHom (Multiplicative ℕ) (QRat K v) (ofAdd d))
    (t v * Z v 0) = _
  simp only [t,Z,pow_zero,one_mul,map_mul,map_sub,map_inv₀,MulSemiringAction.toRingHom_apply]
  rw [forward_V,forward_M v hv d]

theorem raising_pow (v : K) (hv : v ≠ 0) (d : ℕ) :
    H (t v) (Z v) ^ d = monomial (d : ℤ)
      ((V v-(V v)⁻¹)^d * ∏ j ∈ Finset.range d, Z v j) :=
  H_pow (t v) (Z v) (forward_gap v hv) d

theorem ordered_qraising (v : K) (hv : v ≠ 0) :
    longitude * meridian (M v) + C (backwardWeight (V v) (M v)) * longitude =
      H (t v) (Z v) := by
  have hV : V v ≠ 0 := by
    unfold V
    exact (map_ne_zero (algebraMap K (QRat K v))).mpr hv
  have hp : (ofAdd (1 : ℤ) • (M v+(M v)⁻¹) : QRat K v) =
      V v*M v+(V v)⁻¹*(M v)⁻¹ := by
    change (ofAdd ((1 : ℕ) : ℤ) • _ : QRat K v) = _
    rw [integerShift_nat v 1]
    change (MulSemiringAction.toRingHom (Multiplicative ℕ) (QRat K v) (ofAdd 1))
      (M v+(M v)⁻¹) = _
    simp only [map_add,map_inv₀,MulSemiringAction.toRingHom_apply]
    rw [forward_M v hv 1]
    simp only [pow_one,mul_inv_rev]
    ring
  have hb : (ofAdd (1 : ℤ) • backwardWeight (V v) (M v) : QRat K v) =
      M v+(M v)⁻¹ := by
    change (ofAdd ((1 : ℕ) : ℤ) • _ : QRat K v) = _
    rw [integerShift_nat v 1]
    change (MulSemiringAction.toRingHom (Multiplicative ℕ) (QRat K v) (ofAdd 1))
      (backwardWeight (V v) (M v)) = _
    simp only [backwardWeight,map_add,map_mul,map_inv₀,MulSemiringAction.toRingHom_apply]
    rw [forward_V v 1,forward_M v hv 1]
    simp only [pow_one,mul_inv_rev]
    field_simp [hV]
  have hm : (ofAdd (-1 : ℤ) • (M v+(M v)⁻¹) : QRat K v) =
      backwardWeight (V v) (M v) := by
    have he := congrArg (fun a : QRat K v => ofAdd (-1 : ℤ) • a) hb
    rw [← mul_smul,← ofAdd_add] at he
    simpa using he.symm
  have he := ordered_raising (V v) (M v) hp hm
  simpa only [H,t,Z,pow_zero,one_mul] using he

#print axioms ordered_qraising
#print axioms integerShift_nat
#print axioms forward_gap
#print axioms raising_pow
end
end JonesRec.Skein.PeripheralQOre
