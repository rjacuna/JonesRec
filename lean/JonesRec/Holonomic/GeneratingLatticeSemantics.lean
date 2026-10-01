import JonesRec.Holonomic.InhomogeneousGeneratingField
import JonesRec.Holonomic.GeneratingSourceLift

/-! Interpret the pushed-forward generating source as the actual weighted
lattice sum needed by dimension induction. -/
namespace JonesRec.Holonomic
open scoped LaurentPolynomial
variable {K G : Type*} [Field K] [AddCommGroup G]
noncomputable section

theorem rationalLaurent_pushforward (ψ : G →+ ℤ) (S : AddMonoidAlgebra K G) :
    rationalLaurent (latticePushforward ψ S) =
      S.coeff.sum (fun k c => RatFunc.C c * (RatFunc.X : RatFunc K) ^ ψ k) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single S]
  simp only [Finsupp.sum, latticePushforward, map_sum,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  apply Finset.sum_congr rfl
  intro k _
  rw [LaurentPolynomial.single_eq_C_mul_T]
  simp [rationalLaurent]

theorem rationalLaurent_finite_source (ψ : G →+ ℤ) (f : G → K)
    (hf : Function.HasFiniteSupport f) :
    rationalLaurent (latticePushforward ψ
      (AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite f hf))) =
      ∑ᶠ k, (RatFunc.X : RatFunc K) ^ ψ k * RatFunc.C (f k) := by
  classical
  rw [rationalLaurent_pushforward]
  have hs : Function.support (fun k => (RatFunc.X : RatFunc K)^ψ k * RatFunc.C (f k)) ⊆
      hf.toFinset := by
    intro k hk
    apply hf.mem_toFinset.mpr
    intro hz
    exact hk (by simp [hz])
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp only [Finsupp.sum, Finsupp.ofSupportFinite_coe]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

end
end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.rationalLaurent_finite_source
