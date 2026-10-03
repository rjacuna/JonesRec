import JonesRec.Ore.QShift
import Mathlib.Algebra.SkewMonoidAlgebra.Single

/-! Exact Laurent Ore algebra and left denominator clearing. The coefficient
ring/action are the same ingredients as the established q-Weyl framework.
There is no exterior-zero or annihilation premise. -/
namespace JonesRec.Skein.PeripheralOreRewrite
open Multiplicative SkewMonoidAlgebra
open scoped BigOperators
noncomputable section
variable {R : Type*} [Field R] [MulSemiringAction (Multiplicative ℤ) R]
abbrev LaurentOre (R : Type*) [Field R] := SkewMonoidAlgebra R (Multiplicative ℤ)
def monomial (d : ℤ) (a : R) : LaurentOre R := single (ofAdd d) a
def C (a : R) : LaurentOre R := monomial 0 a
def H (t : R) (Z : ℕ → R) : LaurentOre R := monomial 1 (t*Z 0)
def powerCoefficient (t : R) (Z : ℕ → R) (d : ℕ) : R :=
  t^d * ∏ j ∈ Finset.range d, Z j

/-- Actual Ore multiplication, retaining left coefficients. -/
theorem monomial_mul (d e : ℤ) (a b : R) :
    monomial d a * monomial e b =
      monomial (d+e) (a*(ofAdd d • b)) := by
  simp only [monomial,single_mul_single,← ofAdd_add]

/-- A forward raising power has the shifted product, not the ordinary
commutative power of its coefficient. -/
theorem H_pow (t : R) (Z : ℕ → R)
    (hshift : ∀ d : ℕ, (ofAdd (d : ℤ) • (t*Z 0) : R) = t*Z d) (d : ℕ) :
    H t Z ^ d = monomial (d : ℤ) (powerCoefficient t Z d) := by
  induction d with
  | zero => simp [H,monomial,powerCoefficient]
  | succ d ih =>
    rw [pow_succ,ih,H,monomial_mul,hshift]
    simp only [powerCoefficient,pow_succ,Finset.prod_range_succ,Nat.cast_add,Nat.cast_one]
    congr 1
    ring

def clearing (t : R) (Z : ℕ → R) (r : ℕ) : R :=
  t^r * ∏ j ∈ Finset.range (r+1), Z j

def prefactor (t : R) (Z : ℕ → R) (r d : ℕ) : R :=
  Z 0 * t^(r-d) * ∏ j ∈ Finset.Ico (d+1) (r+1), Z j

omit [MulSemiringAction (Multiplicative ℤ) R] in
/-- Exact cross multiplication of each factored target coefficient. -/
theorem prefactor_cross (t : R) (Z : ℕ → R) (r d : ℕ) (hd : d ≤ r) :
    prefactor t Z r d * powerCoefficient t Z d * Z d =
      clearing t Z r * Z 0 := by
  have hp := Finset.prod_range_mul_prod_Ico Z (show d+1 ≤ r+1 by omega)
  rw [Finset.prod_range_succ] at hp
  have ht : t^(r-d)*t^d=t^r := by rw [← pow_add,Nat.sub_add_cancel hd]
  calc
    _ = Z 0 * (t^(r-d)*t^d) *
        ((∏ j ∈ Finset.range d, Z j) * Z d *
          ∏ j ∈ Finset.Ico (d+1) (r+1), Z j) := by
      unfold prefactor powerCoefficient; ring
    _ = clearing t Z r * Z 0 := by rw [ht,hp]; unfold clearing; ring

omit [MulSemiringAction (Multiplicative ℤ) R] in
/-- The left-cleared coefficient agrees with its rational unreduced weight. -/
theorem prefactor_weight (t : R) (Z : ℕ → R) (r d : ℕ)
    (hd : d ≤ r) (hz : Z d ≠ 0) :
    prefactor t Z r d * powerCoefficient t Z d =
      clearing t Z r * (Z 0 / Z d) := by
  rw [← mul_div_assoc]
  exact (eq_div_iff hz).mpr (prefactor_cross t Z r d hd)

/-- Generic finite raw coefficient rows, including duplicate E orders.
The only bound is the stored operator order; no zero relation is assumed. -/
theorem left_cleared_rows (t : R) (Z : ℕ → R) (r : ℕ)
    (hshift : ∀ d : ℕ, (ofAdd (d : ℤ) • (t*Z 0) : R) = t*Z d)
    (P : List (ℕ × R)) (hord : ∀ row ∈ P, row.1 ≤ r)
    (hz : ∀ d ≤ r, Z d ≠ 0) :
    C (clearing t Z r) *
      (P.map (fun row => monomial (row.1 : ℤ) (row.2*(Z 0/Z row.1)))).sum =
      (P.map (fun row => C (row.2*prefactor t Z r row.1) * H t Z ^ row.1)).sum := by
  induction P with
  | nil => simp
  | cons row P ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [ih (fun x hx => hord x (by simp [hx]))]
    congr 1
    rw [H_pow t Z hshift, C,monomial_mul]
    simp only [zero_add,show (ofAdd (0 : ℤ) : Multiplicative ℤ)=1 from rfl,one_smul]
    rw [C,monomial_mul]
    simp only [zero_add,show (ofAdd (0 : ℤ) : Multiplicative ℤ)=1 from rfl,one_smul]
    congr 1
    have h := prefactor_weight t Z r row.1 (hord row (by simp))
      (hz row.1 (hord row (by simp)))
    rw [mul_assoc row.2, h]
    ring

#print axioms H_pow
#print axioms prefactor_cross
#print axioms left_cleared_rows
end
end JonesRec.Skein.PeripheralOreRewrite
