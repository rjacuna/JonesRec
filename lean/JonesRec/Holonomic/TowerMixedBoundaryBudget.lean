import JonesRec.Holonomic.TowerBoundaryResidueBudget
import JonesRec.Holonomic.MixedBoundaryInduction

namespace JonesRec.Holonomic.QuantitativeBoundary
open Polynomial PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* F}

def internalBudget (B : ℕ) (a : AffineIndex (r+2)) (j : Fin (r+1))
    (lower offset : ℤ)
    (bsub : (Fin (r+2) → AffineIndex (r+1)) → RecurrenceBudget) : RecurrenceBudget :=
  (RecurrenceBudget.sup (Finset.range (offset-lower).toNat)
    (fun l => guardedBudget B (dropInternal a j) (a.coeff j.succ) (-offset+(l:ℤ))
      (fun b => bsub (fun i => (splitAffine j i).substitute b)))).finiteSum B
        (Finset.range (offset-lower).toNat).card

theorem internal_atom_hasBudget
    (hφ : Function.Injective φ)
    (v : F) (hv : v ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (M : ℕ) (hM : 0 < M)
    (hbase : TowerBaseHeight.Bounded h φ (v^M) B) (W : Seq (r+2) F)
    (a : AffineIndex (r+2)) (j : Fin (r+1)) (hs : a.coeff j.succ ≠ 0)
    (lower offset : ℤ) (hl : lower ≤ offset)
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      W (Fin.cons (n:ℤ) k) * numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset))
    (bsub : (Fin (r+2) → AffineIndex (r+1)) → RecurrenceBudget)
    (hsub : ∀ (b : Fin (r+2) → AffineIndex (r+1)),
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        W (fun i => (b i).eval (Fin.cons (n:ℤ) k)))) →
      TowerOre.HasRecurrenceBudget φ (v^(M*(a.coeff j.succ).natAbs)) (pow_ne_zero _ hv)
        (fun n : ℕ => ∑ᶠ k : Index r, W (fun i => (b i).eval (Fin.cons (n:ℤ) k))) (bsub b)) :
    TowerOre.HasRecurrenceBudget φ (v^M) (pow_ne_zero M hv)
      (fun n => ∑ᶠ k : Index (r+1), W (Fin.cons (n:ℤ) k) *
        numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset)
      (internalBudget B a j lower offset bsub) := by
  classical
  let W' : Seq (r+2) F := fun n => W (fun i => (splitAffine j i).eval n)
  let H (l : ℕ) (n : ℕ) :=
    ∑ᶠ k : Index r, guardedBoundarySlice W' (dropInternal a j) (a.coeff j.succ)
      (-offset+(l:ℤ)) n k
  have hH : ∀ l ∈ Finset.range (offset-lower).toNat,
      TowerOre.HasRecurrenceBudget φ (v^M) (pow_ne_zero M hv) (H l)
        (guardedBudget B (dropInternal a j) (a.coeff j.succ) (-offset+(l:ℤ))
          (fun b => bsub (fun i => (splitAffine j i).substitute b))) := by
    intro l hl'
    have hlt := Finset.mem_range.mp hl'
    have hfinite : ∀ n : ℕ, Function.HasFiniteSupport
        (guardedBoundarySlice W' (dropInternal a j) (a.coeff j.succ) (-offset+(l:ℤ)) n) := by
      intro n
      let f : Index r → Index (r+1) := fun k => j.insertNth
        ((-offset+(l:ℤ)-(dropInternal a j).eval (Fin.cons (n:ℤ) k))/a.coeff j.succ) k
      have hfin := (hf n).fun_comp_of_injective (g := f) (by
        intro k k' he
        exact (Fin.insertNth_inj.mp he).2)
      apply hfin.subset
      intro k hk
      have hd : a.coeff j.succ ∣ -offset+(l:ℤ)-(dropInternal a j).eval (Fin.cons (n:ℤ) k) := by
        by_contra h
        exact hk (by simp [guardedBoundarySlice,h])
      have he : a.eval (Fin.cons (n:ℤ) (f k)) = -offset+(l:ℤ) := by
        rw [eval_splitInternal]
        rw [Int.mul_ediv_cancel' hd]
        ring
      have hdef : numeratorDefect v (a.eval (Fin.cons (n:ℤ) (f k))) lower offset =
          QSeries.qfac v l := by
        rw [he, numeratorDefect, factorialZ_of_neg v (by omega : -offset+(l:ℤ)+lower < 0)]
        simp [factorialZ]
      have hqfac : QSeries.qfac v l ≠ 0 := by
        apply QSeries.qfac_ne_zero (L := l) _ l le_rfl
        intro z hz _
        have hh := hq ((z:ℤ)-1) (by omega)
        simpa using hh
      have hw : W (Fin.cons (n:ℤ) (f k)) ≠ 0 := by
        simpa only [Function.mem_support,guardedBoundarySlice,if_pos hd,W',splitAffine_eval,f] using hk
      exact mul_ne_zero hw (hdef ▸ hqfac)
    apply guardedBoundarySum_hasBudget hφ v hv M hM hbase W' _ _ _ hs hfinite
    intro b hfin
    let b' : Fin (r+2) → AffineIndex (r+1) := fun i => (splitAffine j i).substitute b
    have he (n : Index (r+1)) : W' (fun i => (b i).eval n) =
        W (fun i => (b' i).eval n) := by
      simp only [W',b',AffineIndex.substitute_eval]
    have hf' : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        W (fun i => (b' i).eval (Fin.cons (n:ℤ) k))) := by
      intro n
      simpa only [he] using hfin n
    simpa only [he] using hsub b' hf'
  have heq : (fun n : ℕ => ∑ᶠ k : Index (r+1), W (Fin.cons (n:ℤ) k) *
      numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset) =
      ∑ l ∈ Finset.range (offset-lower).toNat,
        (fun n => QSeries.qfac v l * H l n) := by
    funext n
    rw [finsum_internal_defect v W a j hs lower offset hl n (hf n)]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro l hl'
    rw [mul_finsum]
    apply finsum_congr
    intro k
    simp only [H,guardedBoundarySlice,W',splitAffine_eval]
    split_ifs <;> ring
  rw [heq]
  exact TowerOre.HasRecurrenceBudget.finset_sum_variable hφ _ hbase
    (Finset.range (offset-lower).toNat) _ _
    (fun l hl' => (hH l hl').const_mul _ (QSeries.qfac v l))

end
end JonesRec.Holonomic.QuantitativeBoundary

namespace JonesRec.Holonomic.QuantitativeBoundary
open Polynomial SkewPolynomial JonesRec.Ore PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* F}

def externalBudget (a : AffineIndex (r+2)) (lower offset : ℤ) : RecurrenceBudget :=
  ⟨a.constant.natAbs+lower.natAbs+offset.natAbs+1,0,0,0⟩

theorem budget_of_zero_tail (q : F) (hq : q ≠ 0) (f : ℕ → F) (s : ℕ)
    (hf : ∀ n, s ≤ n → f n = 0) :
    TowerOre.HasRecurrenceBudget φ q hq f ⟨s,0,0,0⟩ := by
  refine ⟨1,one_ne_zero,?_,?_,?_,?_⟩
  · intro j hj
    simp [SkewPolynomial.coeff_one,show ¬ 0=j by omega]
  · intro j
    simp only [SkewPolynomial.coeff_one]
    split_ifs <;> simp
  · intro j k
    simp only [SkewPolynomial.coeff_one]
    split_ifs
    · simp only [map_one,Polynomial.coeff_one]
      split_ifs
      · exact TowerBaseHeight.one h φ
      · exact TowerBaseHeight.zero h φ
    · simpa only [map_zero,Polynomial.coeff_zero] using TowerBaseHeight.zero h φ
  · intro n hn
    simpa using hf n hn

theorem external_atom_hasBudget (q v : F) (hq : q ≠ 0)
    (a : AffineIndex (r+2)) (hi : ∀ j : Fin (r+1), a.coeff j.succ = 0)
    (he : a.coeff 0 ≠ 0) (lower offset : ℤ) (hl : lower ≤ offset)
    (W : Seq (r+2) F) :
    TowerOre.HasRecurrenceBudget φ q hq (fun n => ∑ᶠ k : Index (r+1),
      W (Fin.cons (n:ℤ) k)*numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset)
      (externalBudget a lower offset) := by
  apply budget_of_zero_tail
  intro n hn
  apply finsum_eq_zero_of_forall_eq_zero
  intro k
  have hz : numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset = 0 := by
    rw [a.eval_external_only hi]
    by_contra hz
    have hh := external_defect_index_bound v a.constant (a.coeff 0) lower offset he hl n hz
    omega
  rw [hz,mul_zero]
end
end JonesRec.Holonomic.QuantitativeBoundary

namespace JonesRec.Holonomic.QuantitativeBoundary
open Polynomial PolynomialOreAction
noncomputable section
variable {K F α β : Type*} [Field K] [Field F] [DecidableEq α] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* F}

abbrev LowerBudget (F : Type*) [Field F] (r : ℕ) (α β : Type*) :=
  ℕ → MvPolynomial (Fin (r+1)) F → (Fin (r+1) → F) → QuadraticIndex (r+1) →
  Finset (α ⊕ α) → (α ⊕ α → AffineIndex (r+1)) →
  Finset (β ⊕ α) → (β ⊕ α → AffineIndex (r+1)) → RecurrenceBudget

/-- The actual lower-dimensional source recipe, including translated weight,
factorial corrections, and the subsequent signed affine boundary embedding. -/
def boundaryRecipeBudget (v : F) (p : MvPolynomial (Fin (r+2)) F)
    (u : Fin (r+2) → F) (g : QuadraticIndex (r+2)) (I T : Finset α)
    (t : α) (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2)) (bIH : LowerBudget F r α β)
    (L : ℕ) (e : Fin (r+2) → AffineIndex (r+1)) : RecurrenceBudget :=
  let e0 := BoundaryRestCompiler.translation s
  let p0 := MixedSourceSubstitution.prefactor v p u e0
  let u0 := MixedSourceSubstitution.adjustedBases v p u e0
  bIH L (MixedSourceSubstitution.prefactor v p0 u0 e)
    (MixedSourceSubstitution.adjustedBases v p0 u0 e) ((g.substitute e0).substitute e)
    ((I.erase t).disjSum (I.erase t))
    (fun i => (BoundaryRestCompiler.numeratorArgs T a
      (fun i => (a i).shiftLower bound) (fun i => (a i).linear s) i).substitute e)
    (J.disjSum (I.erase t))
    (fun i => (BoundaryRestCompiler.reciprocalArgs T a
      (fun i => (a i).shiftLower bound) b s i).substitute e)

def boundaryAtomBudget (B M : ℕ) (v : F) (p : MvPolynomial (Fin (r+2)) F)
    (u : Fin (r+2) → F) (g : QuadraticIndex (r+2)) (I T : Finset α)
    (t : α) (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2)) (bIH : LowerBudget F r α β) :
    Option (Fin (r+1)) → RecurrenceBudget
  | none => externalBudget (a t) ((a t).shiftLower bound) ((a t).linear s)
  | some j => internalBudget B (a t) j ((a t).shiftLower bound) ((a t).linear s)
      (boundaryRecipeBudget v p u g I T t a J b bound s bIH (M*((a t).coeff j.succ).natAbs))

def boundaryTermBudget (B M : ℕ) (v : F) (p : MvPolynomial (Fin (r+2)) F)
    (u : Fin (r+2) → F) (g : QuadraticIndex (r+2)) (I T : Finset α)
    (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2)) (bIH : LowerBudget F r α β) : RecurrenceBudget :=
  RecurrenceBudget.sup T (fun t => RecurrenceBudget.sup Finset.univ
    (boundaryAtomBudget B M v p u g I T t a J b bound s bIH))

end
end JonesRec.Holonomic.QuantitativeBoundary

namespace JonesRec.Holonomic.MixedFactorialRelation
open Polynomial NumeratorProductBoundary PolynomialOreAction QuantitativeBoundary
noncomputable section
variable {K F α β : Type*} [Field K] [Field F] [DecidableEq α] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* F}
theorem boundaryTerm_hasBudget_of_lowerDimension
    (hφ : Function.Injective φ)
    (M : ℕ) (hM : 0 < M) (v : F) (hv : v ≠ 0)
    (hbase : TowerBaseHeight.Bounded h φ (v^M) B)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+2)) F) (u : Fin (r+2) → F) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I T : Finset α) (hT : T ∈ I.powerset.erase ∅)
    (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2))
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i:ℤ))
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+s)))
    (bIH : LowerBudget F r α β)
    (hIH : ∀ (L : ℕ), 0 < L →
      ∀ (p' : MvPolynomial (Fin (r+1)) F) (u' : Fin (r+1) → F),
      (∀ i, u' i ≠ 0) → ∀ (g' : QuadraticIndex (r+1))
      (I' : Finset (α ⊕ α)) (a' : α ⊕ α → AffineIndex (r+1))
      (J' : Finset (β ⊕ α)) (b' : β ⊕ α → AffineIndex (r+1)),
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        source v p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))) →
      TowerOre.HasRecurrenceBudget φ (v^L) (pow_ne_zero L hv)
        (fun n => ∑ᶠ k : Index r, source v p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))
        (bIH L p' u' g' I' a' J' b')) :
    TowerOre.HasRecurrenceBudget φ (v^M) (pow_ne_zero M hv) (fun n : ℕ => ∑ᶠ k : Index (r+1),
      PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
        boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
          (fun t => (a t).shiftLower bound) (fun t => (a t).linear s))
      (boundaryTermBudget B M v p u g I T a J b bound s bIH) := by
  classical
  obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
  have hsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
  have liftBudget {f : ℕ → F} (z : Option (Fin (r+1)))
      (hf : TowerOre.HasRecurrenceBudget φ (v^M) (pow_ne_zero M hv) f
        (boundaryAtomBudget B M v p u g I T t a J b bound s bIH z)) :
      TowerOre.HasRecurrenceBudget φ (v^M) (pow_ne_zero M hv) f
        (boundaryTermBudget B M v p u g I T a J b bound s bIH) := by
    apply hf.mono (pow_ne_zero M hv)
    · exact le_trans (Finset.le_sup (f:=fun z =>
        (boundaryAtomBudget B M v p u g I T t a J b bound s bIH z).onset) (Finset.mem_univ z))
        (Finset.le_sup (f:=fun t => (RecurrenceBudget.sup Finset.univ
          (boundaryAtomBudget B M v p u g I T t a J b bound s bIH)).onset) ht)
    · exact le_trans (Finset.le_sup (f:=fun z =>
        (boundaryAtomBudget B M v p u g I T t a J b bound s bIH z).order) (Finset.mem_univ z))
        (Finset.le_sup (f:=fun t => (RecurrenceBudget.sup Finset.univ
          (boundaryAtomBudget B M v p u g I T t a J b bound s bIH)).order) ht)
    · exact le_trans (Finset.le_sup (f:=fun z =>
        (boundaryAtomBudget B M v p u g I T t a J b bound s bIH z).qDegree) (Finset.mem_univ z))
        (Finset.le_sup (f:=fun t => (RecurrenceBudget.sup Finset.univ
          (boundaryAtomBudget B M v p u g I T t a J b bound s bIH)).qDegree) ht)
    · exact le_trans (Finset.le_sup (f:=fun z =>
        (boundaryAtomBudget B M v p u g I T t a J b bound s bIH z).height) (Finset.mem_univ z))
        (Finset.le_sup (f:=fun t => (RecurrenceBudget.sup Finset.univ
          (boundaryAtomBudget B M v p u g I T t a J b bound s bIH)).height) ht)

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
    apply liftBudget (some j)
    apply internal_atom_hasBudget hφ v hv hq M hM hbase W (a t) j hj _ _ (hl t (hsub ht)) hfin
    intro e hf'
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
    have hh := hIH (M*((a t).coeff j.succ).natAbs)
      (Nat.mul_pos hM (Int.natAbs_pos.mpr hj)) _ _ hgood _ _ _ _ _ (by
      intro n
      simpa only [hmap'] using hf' n)
    simpa only [hmap',boundaryRecipeBudget] using hh
  · have hi : ∀ j : Fin (r+1), (a t).coeff j.succ = 0 := by
      simpa only [not_exists,not_not] using hint
    by_cases hext : (a t).coeff 0 = 0
    · have hz (n : Index (r+2)) : numeratorDefect v ((a t).eval n)
          ((a t).shiftLower bound) ((a t).linear s) = 0 := by
        apply constant_atom_defect_zero
        intro i
        exact Fin.cases hext hi i
      simp only [hz,mul_zero,finsum_zero]
      apply liftBudget none
      exact budget_of_zero_tail (v^M) (pow_ne_zero M hv) _ _ (by simp)
    · apply liftBudget none
      exact external_atom_hasBudget (v^M) v (pow_ne_zero M hv)
        (a t) hi hext _ _ (hl t (hsub ht)) W

end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.QuantitativeBoundary.internal_atom_hasBudget
#print axioms JonesRec.Holonomic.MixedFactorialRelation.boundaryTerm_hasBudget_of_lowerDimension
