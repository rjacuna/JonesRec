import JonesRec.Holonomic.InternalCoordinateSplit
import JonesRec.Holonomic.BoundaryRestCompiler
import JonesRec.Holonomic.MixedMultisum

namespace JonesRec.Holonomic.MixedFactorialRelation
open NumeratorProductBoundary PolynomialOreAction
variable {K α β : Type*} [Field K] [DecidableEq α] {r : ℕ}
noncomputable section

/-- Each actual numerator correction is recurrent by induction in the number
of internal variables. Support is inherited from the full shifted source. -/
theorem boundaryTerm_hasRecurrence_of_lowerDimension
    (M : ℕ) (hM : 0 < M) (v : K) (hv : v ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+2)) K) (u : Fin (r+2) → K) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I T : Finset α) (hT : T ∈ I.powerset.erase ∅)
    (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2))
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i:ℤ))
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+s)))
    (hIH : ∀ (L : ℕ), 0 < L →
      ∀ (p' : MvPolynomial (Fin (r+1)) K) (u' : Fin (r+1) → K),
      (∀ i, u' i ≠ 0) → ∀ (g' : QuadraticIndex (r+1))
      (I' : Finset (α ⊕ α)) (a' : α ⊕ α → AffineIndex (r+1))
      (J' : Finset (β ⊕ α)) (b' : β ⊕ α → AffineIndex (r+1)),
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        source v p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))) →
      HasRecurrence (v^L) (pow_ne_zero L hv)
        (fun n => ∑ᶠ k : Index r, source v p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))) :
    HasRecurrence (v^M) (pow_ne_zero M hv) (fun n : ℕ => ∑ᶠ k : Index (r+1),
      PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
        boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
          (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) := by
  classical
  obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
  have hsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
  have hl (t : α) (_ : t ∈ I) := ((a t).linear_box_bounds bound s hs).1
  let W := BoundaryRestCompiler.compiled v p u g I T t a J b
    (fun t => (a t).shiftLower bound) (fun t => (a t).linear s) s
  have hW (n : Index (r+2)) :=
    BoundaryRestCompiler.compiled_eq v hv hq p u hu g I T hsub t ht a J b _ _ hl s n
  have he (n : Index (r+2)) :
      PolynomialPrefactor.source v p u g J b (n+s) *
        boundaryTerm v I T (fun t => (a t).eval n)
          (fun t => (a t).shiftLower bound) (fun t => (a t).linear s) =
      W n * numeratorDefect v ((a t).eval n) ((a t).shiftLower bound) ((a t).linear s) := by
    rw [boundaryTerm_eq_defect_mul_rest v I T t ht,show W n = _ from hW n]
    ring
  simp_rw [he]
  have hfin : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      W (Fin.cons (n:ℤ) k) * numeratorDefect v ((a t).eval (Fin.cons (n:ℤ) k))
        ((a t).shiftLower bound) ((a t).linear s)) := by
    intro n
    have hh := weighted_boundaryTerm_finiteSupport v hq I T
      (fun k t => (a t).eval (Fin.cons (n:ℤ) k)) _ _ hl
      (fun k => PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s))
      (by simpa only [source,NumeratorFactorialProduct.source,AffineIndex.eval_add] using hf n)
    simpa only [he] using hh
  by_cases hint : ∃ j : Fin (r+1), (a t).coeff j.succ ≠ 0
  · obtain ⟨j,hj⟩ := hint
    apply internal_atom_hasRecurrence v hv hq M hM W (a t) j hj _ _ (hl t (hsub ht)) hfin
    intro e L hL hf'
    have hmap (n : Index (r+1)) := MixedSourceSubstitution.source_substitute v hv
      (MixedSourceSubstitution.prefactor v p u (BoundaryRestCompiler.translation s))
      (MixedSourceSubstitution.adjustedBases v p u (BoundaryRestCompiler.translation s))
      (BoundaryRestCompiler.compiled_bases_ne_zero v hv p u hu s)
      (g.substitute (BoundaryRestCompiler.translation s))
      ((I.erase t).disjSum (I.erase t)) (BoundaryRestCompiler.numeratorArgs T a (fun i => (a i).shiftLower bound) (fun i => (a i).linear s))
      (J.disjSum (I.erase t)) (BoundaryRestCompiler.reciprocalArgs T a (fun i => (a i).shiftLower bound) b s) e n
    have hgood := MixedSourceSubstitution.adjustedBases_ne_zero v hv
      (MixedSourceSubstitution.prefactor v p u (BoundaryRestCompiler.translation s))
      (MixedSourceSubstitution.adjustedBases v p u (BoundaryRestCompiler.translation s))
      (BoundaryRestCompiler.compiled_bases_ne_zero v hv p u hu s) e
    have hmap' : ∀ n : Index (r+1), W (fun i => (e i).eval n) = _ := hmap
    have hh := hIH L hL _ _ hgood _ _ _ _ _ (by
      intro n
      simpa only [hmap'] using hf' n)
    simpa only [hmap'] using hh
  · have hi : ∀ j : Fin (r+1), (a t).coeff j.succ = 0 := by
      simpa only [not_exists,not_not] using hint
    by_cases hext : (a t).coeff 0 = 0
    · have hz (n : Index (r+2)) : numeratorDefect v ((a t).eval n)
          ((a t).shiftLower bound) ((a t).linear s) = 0 := by
        apply constant_atom_defect_zero
        intro i
        exact Fin.cases hext hi i
      simp only [hz,mul_zero,finsum_zero]
      exact ⟨1,one_ne_zero,by exact map_zero _⟩
    · exact external_atom_hasRecurrence (v^M) v (pow_ne_zero M hv)
        (a t) hi hext _ _ (hl t (hsub ht)) (fun n k => W (Fin.cons (n:ℤ) k))

end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.boundaryTerm_hasRecurrence_of_lowerDimension
