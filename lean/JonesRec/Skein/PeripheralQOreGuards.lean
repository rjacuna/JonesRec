import JonesRec.Skein.PeripheralQOre

/-! Rational meridian-variable guards for the exact Laurent target rewrite. -/
namespace JonesRec.Skein.PeripheralQOre
open JonesRec.Ore PeripheralOreRewrite
noncomputable section
variable {K : Type*} [Field K]

/-- Work entirely in the canonical rational-function field before transporting
through ofRat; mixing the synonym's field instances obstructs rewriting. -/
theorem scaled_X_guard (a : K) (ha : a ≠ 0) :
    (RatFunc.C a * RatFunc.X - (RatFunc.C a * RatFunc.X)⁻¹ : RatFunc K) ≠ 0 := by
  have hx : (RatFunc.C a * RatFunc.X : RatFunc K) ≠ 0 :=
    mul_ne_zero ((map_ne_zero RatFunc.C).mpr ha) RatFunc.X_ne_zero
  intro he
  have hi := sub_eq_zero.mp he
  have hm := congrArg (fun b : RatFunc K => b*(RatFunc.C a*RatFunc.X)) hi
  rw [inv_mul_cancel₀ hx] at hm
  have hs : (RatFunc.C a * RatFunc.X : RatFunc K)^2=1 := by
    simpa only [pow_two] using hm
  let p : Polynomial K := Polynomial.C a^2 * Polynomial.X^2 - 1
  have hp : p ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval (0 : K)) h
    simp [p] at h0
  have hz : algebraMap (Polynomial K) (RatFunc K) p = 0 := by
    simp only [p,map_sub,map_mul,map_pow,map_one,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    apply sub_eq_zero.mpr
    simpa only [mul_pow] using hs
  exact RatFunc.algebraMap_ne_zero hp hz

theorem Z_ne_zero (v : K) (hv : v ≠ 0) (j : ℕ) : Z v j ≠ 0 := by
  have hr := (map_ne_zero (QRat.ofRat v)).mpr
    (scaled_X_guard (v^j) (pow_ne_zero j hv))
  simpa only [Z,V,M,QRat.algebraMap_eq,map_sub,map_mul,map_pow,map_inv₀] using hr

/-- Apply the generic row theorem in the actual established q-rational
coefficient field. All Ore and denominator premises are discharged here. -/
theorem qore_left_cleared_rows (v : K) (hv : v ≠ 0) (r : ℕ)
    (P : List (ℕ × QRat K v)) (hord : ∀ row ∈ P, row.1 ≤ r) :
    C (clearing (t v) (Z v) r) *
      (P.map (fun row => monomial (row.1 : ℤ) (row.2*(Z v 0/Z v row.1)))).sum =
      (P.map (fun row => C (row.2*prefactor (t v) (Z v) r row.1) *
        H (t v) (Z v) ^ row.1)).sum :=
  left_cleared_rows (t v) (Z v) r (forward_gap v hv) P hord
    (fun j _ => Z_ne_zero v hv j)

#print axioms Z_ne_zero
#print axioms qore_left_cleared_rows
end
end JonesRec.Skein.PeripheralQOre
