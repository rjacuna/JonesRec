import JonesRec.Holonomic.MixedFactorialRelation

/-! Exact scalar extension of mixed sources. This applies in particular to
adjoining a generating variable to the coefficient field. -/
namespace JonesRec.Holonomic.SourceFieldMap
open QSeries
variable {K L : Type*} [Field K] [Field L]

@[simp] theorem map_qn (φ : K →+* L) (v : K) (m : ℤ) :
    φ (qn v m) = qn (φ v) m := by
  simp [qn, map_div₀, map_zpow₀]

@[simp] theorem map_qfac (φ : K →+* L) (v : K) (m : ℕ) :
    φ (qfac v m) = qfac (φ v) m := by
  induction m with
  | zero => simp
  | succ m ih => simp [qfac_succ, ih]

@[simp] theorem map_rf (φ : K →+* L) (v : K) (m : ℤ) :
    φ (rf v m) = rf (φ v) m := by
  by_cases hm : m < 0 <;> simp [rf, hm]

@[simp] theorem map_factorialZ (φ : K →+* L) (v : K) (m : ℤ) :
    φ (factorialZ v m) = factorialZ (φ v) m := by
  by_cases hm : m < 0 <;> simp [factorialZ, hm]

theorem map_source {α β : Type*} [DecidableEq α] {r : ℕ}
    (φ : K →+* L) (v : K) (p : MvPolynomial (Fin r) K) (u : Fin r → K)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) (n : Index r) :
    φ (MixedFactorialRelation.source v p u g I a J b n) =
      MixedFactorialRelation.source (φ v) (MvPolynomial.map φ p) (fun i => φ (u i))
        g I a J b n := by
  simp only [MixedFactorialRelation.source, PolynomialPrefactor.source,
    GeometricFactor.source, GeometricFactor.value, PhaseReciprocalProduct.source,
    QuadraticIndex.phase, ReciprocalProduct.source, NumeratorFactorialProduct.source,
    MvPolynomial.map_eval, map_zpow₀, map_mul, map_prod, map_rf, map_factorialZ,
    Function.comp_def]

theorem support_map {α : Type*} (φ : K →+* L) (f : α → K) :
    Function.support (fun x => φ (f x)) = Function.support f := by
  ext x
  simp [Function.mem_support]

theorem finiteSupport_map_iff {α : Type*} (φ : K →+* L) (f : α → K) :
    Function.HasFiniteSupport (fun x => φ (f x)) ↔ Function.HasFiniteSupport f := by
  simp only [Function.HasFiniteSupport, support_map]

theorem map_finsum {α : Type*} (φ : K →+* L) (f : α → K)
    (hf : Function.HasFiniteSupport f) :
    φ (∑ᶠ x, f x) = ∑ᶠ x, φ (f x) := φ.toAddMonoidHom.map_finsum hf

end JonesRec.Holonomic.SourceFieldMap

#print axioms JonesRec.Holonomic.SourceFieldMap.map_source
#print axioms JonesRec.Holonomic.SourceFieldMap.map_finsum
