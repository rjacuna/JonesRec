import JonesRec.Holonomic.QuadraticPhase
import JonesRec.Holonomic.ReciprocalProduct

/-! A concrete mixed source: a quadratic monomial phase times any finite
product of affine reciprocal factorials. -/
namespace JonesRec.Holonomic.PhaseReciprocalProduct
open MvPolynomial
variable {K α : Type*} [Field K] {r : ℕ}

noncomputable def source (v : K) (g : QuadraticIndex r) (I : Finset α)
    (a : α → AffineIndex r) : Seq r K :=
  fun n => g.phase v n * ReciprocalProduct.source v I a n

noncomputable def numerator (v : K) (g : QuadraticIndex r) (I : Finset α)
    (a : α → AffineIndex r) (bound : Fin r → ℕ) (s : Index r) : MvPolynomial (Fin r) K :=
  g.commonNumerator v s (g.shiftBudget bound) * ReciprocalProduct.numerator v I a bound s

noncomputable def envelope (v : K) (g : QuadraticIndex r) (I : Finset α)
    (a : α → AffineIndex r) (bound : Fin r → ℕ) (n : Index r) : K :=
  g.phase v n * ReciprocalProduct.envelope v I a bound n

noncomputable def clearing (v : K) (g : QuadraticIndex r) (I : Finset α)
    (a : α → AffineIndex r) (bound : Fin r → ℕ) (n : Index r) : K :=
  eval (fun j => v ^ n j) (AffineMonomial.monomialOf (g.shiftBudget bound)) *
    ReciprocalProduct.clearing v I a bound n

theorem numerator_source (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (n s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    eval (fun j => v ^ n j) (numerator v g I a bound s) * envelope v g I a bound n =
      clearing v g I a bound n * source v g I a (n+s) := by
  simp only [numerator, envelope, clearing, source, eval_mul]
  calc
    _ = (eval (fun j => v ^ n j) (g.commonNumerator v s (g.shiftBudget bound)) *
        g.phase v n) *
      (eval (fun j => v ^ n j) (ReciprocalProduct.numerator v I a bound s) *
        ReciprocalProduct.envelope v I a bound n) := by ring
    _ = _ := by
      rw [← g.phase_shiftBox v hv bound s n hs,
        ReciprocalProduct.numerator_source v hv hd hq I a bound n s hs]
      ring

theorem clearing_ne_zero (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (n : Index r) : clearing v g I a bound n ≠ 0 :=
  mul_ne_zero (g.shiftBox_clearing_ne_zero v hv bound n)
    (ReciprocalProduct.clearing_ne_zero v hv hd I a bound n)

theorem numerator_degree_linear (v : K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (j : Fin r) :
    (numerator v g I a bound s).degreeOf j ≤ 2 * g.shiftBudget bound j +
      ∑ t ∈ I, (∑ l, ((a t).coeff l).natAbs * bound l) * (2 * ((a t).coeff j).natAbs) := by
  apply (degreeOf_mul_le j _ _).trans
  exact Nat.add_le_add (g.shiftBox_numerator_degree v bound s hs j)
    (ReciprocalProduct.numerator_degree_linear v I a bound s hs j)

end JonesRec.Holonomic.PhaseReciprocalProduct

#print axioms JonesRec.Holonomic.PhaseReciprocalProduct.numerator_source
#print axioms JonesRec.Holonomic.PhaseReciprocalProduct.numerator_degree_linear
