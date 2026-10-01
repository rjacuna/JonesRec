import JonesRec.Holonomic.SourceFieldMap

/-! A generating monomial is absorbed into the geometric factors of an
actual mixed source, without changing its support. -/
namespace JonesRec.Holonomic.GeneratingSourceLift
variable {K L α β : Type*} [Field K] [Field L] [DecidableEq α] {r : ℕ}

theorem weight_product (x : L) (hx : x ≠ 0) (w n : Index r) :
    (∏ i, (x ^ w i) ^ n i) = x ^ (∑ i, w i*n i) := by
  have h (S : Finset (Fin r)) :
      (∏ i ∈ S, (x ^ w i) ^ n i) = x ^ (∑ i ∈ S, w i*n i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hx, zpow_mul]
  exact h Finset.univ

theorem source_twist (v x : L) (hx : x ≠ 0) (w : Index r)
    (p : MvPolynomial (Fin r) L) (u : Fin r → L) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (J : Finset β) (b : β → AffineIndex r)
    (n : Index r) :
    MixedFactorialRelation.source v p (fun i => u i * x ^ w i) g I a J b n =
      x ^ (∑ i, w i*n i) * MixedFactorialRelation.source v p u g I a J b n := by
  simp only [MixedFactorialRelation.source, PolynomialPrefactor.source,
    GeometricFactor.source, GeometricFactor.value, mul_zpow, Finset.prod_mul_distrib]
  rw [weight_product x hx w n]
  ring

/-- Both extension and insertion of the generating monomial stay within
the actual mixed source grammar. This applies to x in a rational function field. -/
theorem lift_source (φ : K →+* L) (v : K) (x : L) (hx : x ≠ 0) (w : Index r)
    (p : MvPolynomial (Fin r) K) (u : Fin r → K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (J : Finset β) (b : β → AffineIndex r)
    (n : Index r) :
    MixedFactorialRelation.source (φ v) (MvPolynomial.map φ p)
      (fun i => φ (u i) * x ^ w i) g I a J b n =
      x ^ (∑ i, w i*n i) * φ (MixedFactorialRelation.source v p u g I a J b n) := by
  rw [source_twist _ x hx, SourceFieldMap.map_source]

theorem lifted_support {δ : Type*} (φ : K →+* L) (x : L) (hx : x ≠ 0)
    (f : δ → K) (e : δ → ℤ) :
    Function.support (fun n => x ^ e n * φ (f n)) = Function.support f := by
  ext n
  simp [Function.mem_support, zpow_ne_zero _ hx]

theorem lifted_finiteSupport {δ : Type*} (φ : K →+* L) (x : L) (hx : x ≠ 0)
    (f : δ → K) (e : δ → ℤ) (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport (fun n => x ^ e n * φ (f n)) := by
  simpa only [Function.HasFiniteSupport, lifted_support φ x hx] using hf

end JonesRec.Holonomic.GeneratingSourceLift

#print axioms JonesRec.Holonomic.GeneratingSourceLift.lift_source
#print axioms JonesRec.Holonomic.GeneratingSourceLift.lifted_finiteSupport
