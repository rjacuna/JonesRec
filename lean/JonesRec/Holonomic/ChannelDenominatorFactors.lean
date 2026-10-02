import JonesRec.Ore.Germ
import JonesRec.Recon.RationalCircuit

/-! Factor certificates for original inverse guards. Genericity suffices for
monomial-minus-one factors, not for arbitrary integer polynomials. -/
namespace JonesRec.Holonomic.ChannelDenominatorFactors
open Recon
variable {K : Type*} [Field K]

theorem zpow_ne_one (v : K) [Ore.QGeneric v] (a : ℤ) (ha : a ≠ 0) : v^a ≠ 1 := by
  obtain ⟨a, rfl | rfl⟩ := a.eq_nat_or_neg
  · simpa only [zpow_natCast] using Ore.QGeneric.pow_ne_one (q := v) a (by omega)
  · simpa only [zpow_neg, zpow_natCast, inv_ne_one] using
      Ore.QGeneric.pow_ne_one (q := v) a (by omega)

/-- Exponents may depend affinely on lattice indices; their arithmetic
nonvanishing remains explicit and can be discharged by `omega`. -/
theorem factors_ne_zero (v : K) [Ore.QGeneric v] (exponents : List ℤ)
    (h : ∀ a ∈ exponents, a ≠ 0) :
    (exponents.map (fun a => v^a-1)).prod ≠ 0 := by
  induction exponents with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (zpow_ne_one v a (h a (by simp))))
      (ih (fun b hb => h b (by simp [hb])))

theorem ne_zero_of_factorization (v d unit : K) [Ore.QGeneric v]
    (exponents : List ℤ) (hunit : unit ≠ 0)
    (hexp : ∀ a ∈ exponents, a ≠ 0)
    (hfactor : d = unit*(exponents.map (fun a => v^a-1)).prod) : d ≠ 0 := by
  rw [hfactor]
  exact mul_ne_zero hunit (factors_ne_zero v exponents hexp)

/-- Checked rational factorizations require the original recursive guards of
both expression trees; a nonzero final denominator alone is insufficient. -/
theorem ne_zero_of_checked_factorization {r : ℕ} (xs : Fin r → K)
    (v : K) [Ore.QGeneric v] (a f : RationalCircuit.Expr r)
    (ha : RationalCircuit.Regular xs a) (hf : RationalCircuit.Regular xs f)
    (L base : ℕ) (ms : List ℕ) (fuel : ℕ)
    (hc : PolynomialCircuit.check (RationalCircuit.cross a f) L base ms fuel = true)
    (unit : K) (exponents : List ℤ) (hunit : unit ≠ 0)
    (hexp : ∀ b ∈ exponents, b ≠ 0)
    (hfactors : RationalCircuit.eval xs f = unit*(exponents.map (fun b => v^b-1)).prod) :
    RationalCircuit.eval xs a ≠ 0 := by
  apply ne_zero_of_factorization v _ unit exponents hunit hexp
  exact (RationalCircuit.eq_of_check a f L base ms fuel hc xs ha hf).trans hfactors

/-- Polynomial denominator factorizations need no rational regularity premise.
The checked circuit is the difference between the denominator and its proposed
factor expression; the latter's evaluated factor list is bound explicitly. -/
theorem ne_zero_of_checked_polynomial_factorization {r : ℕ} (xs : Fin r → K)
    (v : K) [Ore.QGeneric v] (a f : PolynomialCircuit.Expr r)
    (L base : ℕ) (ms : List ℕ) (fuel : ℕ)
    (hc : PolynomialCircuit.check (.add a (.mul (.int (-1)) f))
      L base ms fuel = true)
    (unit : K) (exponents : List ℤ) (hunit : unit ≠ 0)
    (hexp : ∀ b ∈ exponents, b ≠ 0)
    (hfactors : PolynomialCircuit.eval xs f =
      unit*(exponents.map (fun b => v^b-1)).prod) :
    PolynomialCircuit.eval xs a ≠ 0 := by
  have he := PolynomialCircuit.check_sound _ L base ms fuel hc xs
  have heq : PolynomialCircuit.eval xs a = PolynomialCircuit.eval xs f := by
    apply sub_eq_zero.mp
    simpa [PolynomialCircuit.eval, sub_eq_add_neg] using he
  exact ne_zero_of_factorization v _ unit exponents hunit hexp (heq.trans hfactors)

/-- All original inverse arguments, including those nested inside inverses. -/
def inverseArguments {r : ℕ} : RationalCircuit.Expr r → List (RationalCircuit.Expr r)
  | .int _ | .var _ => []
  | .add a b | .mul a b => inverseArguments a ++ inverseArguments b
  | .inv a => a :: inverseArguments a
  | .pow a _ => inverseArguments a

theorem regular_iff_inverseArguments {r : ℕ} (xs : Fin r → K)
    (e : RationalCircuit.Expr r) :
    RationalCircuit.Regular xs e ↔
      ∀ a ∈ inverseArguments e, RationalCircuit.eval xs a ≠ 0 := by
  induction e with
  | int c => simp [RationalCircuit.Regular, inverseArguments]
  | var i => simp [RationalCircuit.Regular, inverseArguments]
  | add a b ha hb | mul a b ha hb =>
    simp only [RationalCircuit.Regular, inverseArguments, ha, hb, List.mem_append]
    aesop
  | inv a ha =>
    simp only [RationalCircuit.Regular, inverseArguments, ha, List.mem_cons]
    aesop
  | pow a n ha => exact ha

/-- Factoring every inverse argument establishes regularity of the whole tree. -/
theorem regular_of_inverse_factorizations {r : ℕ} (xs : Fin r → K)
    (v : K) [Ore.QGeneric v] (e : RationalCircuit.Expr r)
    (h : ∀ a ∈ inverseArguments e, ∃ unit : K, ∃ exponents : List ℤ,
      unit ≠ 0 ∧ (∀ b ∈ exponents, b ≠ 0) ∧
      RationalCircuit.eval xs a = unit*(exponents.map (fun b => v^b-1)).prod) :
    RationalCircuit.Regular xs e := by
  apply (regular_iff_inverseArguments xs e).2
  intro a ha
  obtain ⟨unit, exponents, hu, he, hf⟩ := h a ha
  exact ne_zero_of_factorization v _ unit exponents hu he hf

/-- A typical interior pair, deliberately excluding the singular upper face. -/
theorem interior_pair_ne_zero (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k < n) :
    (v^((n : ℤ)-k)-1)*(v^(-((k : ℤ)+1))-1) ≠ 0 := by
  apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> apply zpow_ne_one <;> omega

theorem upper_face_zero (v : K) (n : ℕ) : v^((n : ℤ)-n)-1 = 0 := by simp

/-- Checking only the outer inverse would miss this internal pole. -/
theorem nested_inverse_pole_rejected :
    ¬ RationalCircuit.Regular (fun _ : Fin 1 => (0 : ℚ)) RationalCircuit.singularLeft := by
  norm_num [RationalCircuit.Regular, RationalCircuit.eval, RationalCircuit.singularLeft]

end JonesRec.Holonomic.ChannelDenominatorFactors
