import JonesRec.SkeinUV.ProductionDescent
import JonesRec.SkeinUV.ProductionPolynomial

/-! Bind the output of dictionary descent to the exact five-field polynomial
terms consumed by U/V assembly. The b-prime slot is zero; coefficients are
integers, and x/y exponents are nonnegative. -/
namespace JonesRec.SkeinUV.CharacterDescent.ProductionDescent
open WeylDictionary CharacterDictionary
noncomputable section

def terms (p : OutputKey →₀ ℤ) : List ProductionPolynomial.Term :=
  p.support.toList.map fun k => ⟨k.1,(k.2.1:ℤ),0,k.2.2,p k⟩

theorem terms_evaluate {K : Type*} [Field K] (p : OutputKey →₀ ℤ) (t x : Kˣ) (y : K) :
    (ProductionPolynomial.realize t x (terms p)).eval y = evaluateInteger p t (x:K) y := by
  classical
  simp only [ProductionPolynomial.realize,terms,List.map_map,Finset.sum_map_toList,
    Polynomial.eval_finset_sum,evaluateInteger,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [ProductionPolynomial.Term.value,Units.val_zpow_eq_zpow_val]

/-- Successful character descent supplies precisely the polynomial term list
used by the assembly layer. The x unit is the formal boundary character. -/
theorem output_terms_correct {K : Type*} [Field K] {num den : Key →₀ ℚ}
    {out : OutputKey →₀ ℤ} (h : output num den=some out) (f : ℚ →+* K)
    (A u v x : Kˣ)
    (hx : (x:K) = -(((A^(2:ℤ)*u^(2:ℤ):Kˣ):K)+(((A^(2:ℤ)*u^(2:ℤ))⁻¹:Kˣ):K))) :
    (ProductionPolynomial.realize A x (terms out)).eval
      (-(((A^(2:ℤ)*v^(4:ℤ):Kˣ):K)+(((A^(2:ℤ)*v^(4:ℤ))⁻¹:Kˣ):K))) =
      LaurentDictionary.rawValue f num A u v / LaurentDictionary.rawValue f den A u v := by
  rw [terms_evaluate,hx]
  exact output_correct h f A u v

end
end JonesRec.SkeinUV.CharacterDescent.ProductionDescent
#print axioms JonesRec.SkeinUV.CharacterDescent.ProductionDescent.terms_evaluate
#print axioms JonesRec.SkeinUV.CharacterDescent.ProductionDescent.output_terms_correct
