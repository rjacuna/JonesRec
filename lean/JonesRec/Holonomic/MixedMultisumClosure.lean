import JonesRec.Holonomic.MixedBoundaryInduction
import JonesRec.Holonomic.LatticeLinearWeight
import JonesRec.Holonomic.PolynomialOreWeights

set_option maxHeartbeats 1200000

namespace JonesRec.Holonomic.MixedFactorialRelation
open NumeratorProductBoundary PolynomialOreAction
universe u
noncomputable section

def RecurrenceClosure (r : ℕ) : Prop :=
  ∀ {K : Type u} [Field K] (v : K) (hv : v ≠ 0), v-v⁻¹ ≠ 0 →
    (∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0) →
    ∀ (M : ℕ), 0 < M → ∀ {α β : Type u} [DecidableEq α]
    (p : MvPolynomial (Fin (r+1)) K) (u : Fin (r+1) → K),
    (∀ i, u i ≠ 0) → ∀ (g : QuadraticIndex (r+1)) (I : Finset α)
    (a : α → AffineIndex (r+1)) (J : Finset β) (b : β → AffineIndex (r+1)),
    (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
      source v p u g I a J b (Fin.cons (n:ℤ) k))) →
    HasRecurrence (v^M) (pow_ne_zero M hv)
      (fun n => ∑ᶠ k : Index r, source v p u g I a J b (Fin.cons (n:ℤ) k))

section Map
variable {K L : Type u} [Field K] [Field L] {α : Type u} [DecidableEq α]

theorem map_defect (φ : K →+* L) (v : K) (m lower offset : ℤ) :
    φ (numeratorDefect v m lower offset) = numeratorDefect (φ v) m lower offset := by
  simp [numeratorDefect,factorialMultiplier,SourceFieldMap.map_factorialZ,
    SourceFieldMap.map_qn]

theorem map_interior (φ : K →+* L) (v : K) (m lower offset : ℤ) :
    φ (interior v m lower offset) = interior (φ v) m lower offset := by
  simp [NumeratorProductBoundary.interior,factorialMultiplier,SourceFieldMap.map_factorialZ,SourceFieldMap.map_qn]

theorem map_boundaryTerm (φ : K →+* L) (v : K) (I T : Finset α)
    (m lower offset : α → ℤ) :
    φ (boundaryTerm v I T m lower offset) = boundaryTerm (φ v) I T m lower offset := by
  simp only [boundaryTerm,map_mul,map_prod,map_defect,map_interior]

theorem map_prefactor {β : Type u} {r : ℕ}
    (φ : K →+* L) (v : K) (p : MvPolynomial (Fin r) K) (u : Fin r → K)
    (g : QuadraticIndex r) (J : Finset β) (b : β → AffineIndex r) (n : Index r) :
    φ (PolynomialPrefactor.source v p u g J b n) =
      PolynomialPrefactor.source (φ v) (MvPolynomial.map φ p) (fun i => φ (u i)) g J b n := by
  have hh := SourceFieldMap.map_source φ v p u g (∅ : Finset Unit)
    (fun _ => FactorialRecipe.constant 0) J b n
  simpa only [source,NumeratorFactorialProduct.source,Finset.prod_empty,mul_one] using hh

end Map

/-- The induction statement applies to the actual boundary generating source,
using a constant inverse monomial to account for the shifted lattice index. -/
theorem weighted_boundaryTerm_hasRecurrence
    {K α β : Type u} [Field K] [DecidableEq α] {r : ℕ}
    (ih : RecurrenceClosure.{u} r)
    (M : ℕ) (hM : 0 < M) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+2)) K) (u : Fin (r+2) → K) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I T : Finset α) (hT : T ∈ I.powerset.erase ∅)
    (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2))
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i:ℤ))
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+s)))
    (ψ : Index (r+1) →+ ℤ) :
    HasRecurrence (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv)
      (fun n : ℕ => ∑ᶠ k : Index (r+1),
        (RatFunc.X : RatFunc K)^ψ k * RatFunc.C
          (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
            boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
              (fun t => (a t).shiftLower bound) (fun t => (a t).linear s))) := by
  let w : Index (r+2) := Fin.cons 0 (fun i => ψ (latticeBasis i))
  let u' : Fin (r+2) → RatFunc K := fun i => RatFunc.C (u i) * RatFunc.X ^ w i
  have hu' (i : Fin (r+2)) : u' i ≠ 0 := by
    exact mul_ne_zero (by simpa using hu i) (zpow_ne_zero _ RatFunc.X_ne_zero)
  have hv' : RatFunc.C v ≠ 0 := by simpa using hv
  have hd' : RatFunc.C v - (RatFunc.C v)⁻¹ ≠ 0 := by
    rw [← map_inv₀,← map_sub]
    exact (map_ne_zero RatFunc.C).mpr hd
  have hq' (m : ℤ) (hm : 0 ≤ m) : QSeries.qn (RatFunc.C v) (m+1) ≠ 0 := by
    rw [← SourceFieldMap.map_qn]
    exact (map_ne_zero RatFunc.C).mpr (hq m hm)
  have hweight (n : ℕ) (k : Index (r+1)) :
      (∑ i, w i * (Fin.cons (n:ℤ) k+s : Index (r+2)) i) = ψ k+ψ (fun i => s i.succ) := by
    rw [Fin.sum_univ_succ]
    simp only [w,Fin.cons_zero,Fin.cons_succ,Pi.add_apply,zero_mul,zero_add,
      mul_add,Finset.sum_add_distrib]
    rw [← latticeWeight_eq ψ k,← latticeWeight_eq ψ (fun i => s i.succ)]
  have hpref (n : ℕ) (k : Index (r+1)) :
      PolynomialPrefactor.source (RatFunc.C v) (MvPolynomial.map RatFunc.C p) u' g J b
        (Fin.cons (n:ℤ) k+s) =
      RatFunc.X ^ (ψ k+ψ (fun i => s i.succ)) *
        RatFunc.C (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s)) := by
    have hh := GeneratingSourceLift.lift_source RatFunc.C v RatFunc.X RatFunc.X_ne_zero w p u g
      (∅ : Finset α) a J b (Fin.cons (n:ℤ) k+s)
    simpa only [source,NumeratorFactorialProduct.source,Finset.prod_empty,mul_one,hweight,u'] using hh
  have hf' : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      source (RatFunc.C v) (MvPolynomial.map RatFunc.C p) u' g I a J b (Fin.cons (n:ℤ) k+s)) := by
    intro n
    have hh := GeneratingSourceLift.lifted_finiteSupport RatFunc.C RatFunc.X RatFunc.X_ne_zero
      _ (fun k => ∑ i, w i*(Fin.cons (n:ℤ) k+s : Index (r+2)) i) (hf n)
    have he (k : Index (r+1)) := GeneratingSourceLift.lift_source RatFunc.C v RatFunc.X RatFunc.X_ne_zero w p u g I a J b (Fin.cons (n:ℤ) k+s)
    dsimp only [u']
    simp_rw [he]
    exact hh
  have hh := boundaryTerm_hasRecurrence_of_lowerDimension M hM (RatFunc.C v) hv' hq'
    (MvPolynomial.map RatFunc.C p) u' hu' g I T hT a J b bound s hs hf'
    (fun L hL p' u'' hu'' g' I' a' J' b' hf'' =>
      ih (RatFunc.C v) hv' hd' hq' L hL p' u'' hu'' g' I' a' J' b' hf'')
  have hout := hasRecurrence_const_mul _ _
    ((RatFunc.X : RatFunc K)^(-ψ (fun i => s i.succ))) _ hh
  have hpoint (n : ℕ) (k : Index (r+1)) :
      (RatFunc.X : RatFunc K)^(-ψ (fun i => s i.succ)) *
        (PolynomialPrefactor.source (RatFunc.C v) (MvPolynomial.map RatFunc.C p) u' g J b
          (Fin.cons (n:ℤ) k+s) *
          boundaryTerm (RatFunc.C v) I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
            (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) =
      RatFunc.X ^ ψ k * RatFunc.C
        (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
          boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
            (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) := by
    rw [hpref,← map_boundaryTerm, map_mul]
    have hz : (RatFunc.X : RatFunc K)^(-ψ (fun i => s i.succ)) *
        RatFunc.X^(ψ k+ψ (fun i => s i.succ)) = RatFunc.X^ψ k := by
      rw [← zpow_add₀ RatFunc.X_ne_zero]
      congr 1
      omega
    linear_combination
      (RatFunc.C (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s)) *
        RatFunc.C (boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
          (fun t => (a t).shiftLower bound) (fun t => (a t).linear s))) * hz

  have heq : (fun n : ℕ => (RatFunc.X : RatFunc K)^(-ψ (fun i => s i.succ)) *
      ∑ᶠ k : Index (r+1),
        PolynomialPrefactor.source (RatFunc.C v) (MvPolynomial.map RatFunc.C p) u' g J b
          (Fin.cons (n:ℤ) k+s) *
          boundaryTerm (RatFunc.C v) I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
            (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) =
      (fun n : ℕ => ∑ᶠ k : Index (r+1),
        (RatFunc.X : RatFunc K)^ψ k * RatFunc.C
          (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
            boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
              (fun t => (a t).shiftLower bound) (fun t => (a t).linear s))) := by
    funext n
    rw [mul_finsum]
    simp_rw [hpoint]
  rw [heq] at hout
  simpa only [← map_pow] using hout


theorem correction_slice_finiteSupport
    {K α β : Type u} [Field K] [DecidableEq α] {r : ℕ}
    (v : K) (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+1)) K) (u : Fin (r+1) → K)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1))
    (J : Finset β) (b : β → AffineIndex (r+1))
    (bound : Fin (r+1) → ℕ) (s : Index (r+1))
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i:ℤ)) (n : ℕ)
    (hf : Function.HasFiniteSupport (fun k : Index r =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+s))) :
    Function.HasFiniteSupport (fun k : Index r =>
      correction v p u g I a J b bound (Fin.cons (n:ℤ) k) s) := by
  have hh := weighted_boundary_finiteSupport v hq I
    (fun k t => (a t).eval (Fin.cons (n:ℤ) k))
      (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)
    (fun t _ => ((a t).linear_box_bounds bound s hs).1)
    (fun k => PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s))
    (by simpa only [source,NumeratorFactorialProduct.source,AffineIndex.eval_add] using hf)
  simpa only [correction,NumeratorFactorialProduct.boundary] using hh

theorem weighted_correction_hasRecurrence
    {K α β : Type u} [Field K] [DecidableEq α] {r : ℕ}
    (ih : RecurrenceClosure.{u} r)
    (M : ℕ) (hM : 0 < M) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+2)) K) (u : Fin (r+2) → K) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I : Finset α) (a : α → AffineIndex (r+2))
    (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2))
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i:ℤ))
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+s)))
    (ψ : Index (r+1) →+ ℤ) :
    HasRecurrence (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv)
      (fun n : ℕ => ∑ᶠ k : Index (r+1),
        (RatFunc.X : RatFunc K)^ψ k * RatFunc.C
          (correction v p u g I a J b bound (Fin.cons (n:ℤ) k) s)) := by
  classical
  let term (T : Finset α) (n : ℕ) (k : Index (r+1)) :=
    PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
      boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
        (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)
  have htfinite (T : Finset α) (n : ℕ) : Function.HasFiniteSupport (term T n) := by
    have hh := weighted_boundaryTerm_finiteSupport v hq I T
      (fun k t => (a t).eval (Fin.cons (n:ℤ) k))
      (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)
      (fun t _ => ((a t).linear_box_bounds bound s hs).1)
      (fun k => PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s))
      (by simpa only [source,NumeratorFactorialProduct.source,AffineIndex.eval_add] using hf n)
    exact hh
  let H (T : Finset α) (n : ℕ) := ∑ᶠ k : Index (r+1),
    (RatFunc.X : RatFunc K)^ψ k * RatFunc.C (term T n k)
  have hH : ∀ T ∈ I.powerset.erase ∅,
      HasRecurrence (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv) (H T) := by
    intro T hT
    exact weighted_boundaryTerm_hasRecurrence ih M hM v hv hd hq p u hu g I T hT a J b bound s hs hf ψ
  have heq : (fun n : ℕ => ∑ᶠ k : Index (r+1),
      (RatFunc.X : RatFunc K)^ψ k * RatFunc.C
        (correction v p u g I a J b bound (Fin.cons (n:ℤ) k) s)) =
      ∑ T ∈ I.powerset.erase ∅, H T := by
    funext n
    simp only [correction,NumeratorFactorialProduct.boundary,NumeratorProductBoundary.boundary,
      Finset.mul_sum,map_sum,Finset.sum_apply,H,term]
    rw [finsum_sum_comm]
    intro T _
    exact GeneratingSourceLift.lifted_finiteSupport RatFunc.C RatFunc.X RatFunc.X_ne_zero _ ψ (htfinite T n)
  rw [heq]
  exact hasRecurrence_sum _ _ _ H hH


theorem weighted_relationBoundary_hasRecurrence
    {K α β : Type u} {ι : Type*} [Field K] [DecidableEq α] [Fintype ι] {r : ℕ}
    (ih : RecurrenceClosure.{u} r)
    (M : ℕ) (hM : 0 < M) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+2)) K) (u : Fin (r+2) → K) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I : Finset α) (a : α → AffineIndex (r+2))
    (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (sh : ι → Index (r+2)) (c : ι → Polynomial K)
    (hs : ∀ z i, 0 ≤ sh z i ∧ sh z i ≤ (bound i:ℤ))
    (hf : ∀ z (n : ℕ), Function.HasFiniteSupport (fun k : Index (r+1) =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+sh z)))
    (ψ : Index (r+1) →+ ℤ) :
    HasRecurrence (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv)
      (fun n : ℕ => ∑ᶠ k : Index (r+1),
        (RatFunc.X : RatFunc K)^ψ k * RatFunc.C
          (∑ z, (c z).eval ((v^M)^n) * correction v p u g I a J b bound (Fin.cons (n:ℤ) k) (sh z))) := by
  classical
  let H (z : ι) (n : ℕ) := ((c z).map RatFunc.C).eval ((RatFunc.C (v^M))^n) *
    ∑ᶠ k : Index (r+1), (RatFunc.X : RatFunc K)^ψ k *
      RatFunc.C (correction v p u g I a J b bound (Fin.cons (n:ℤ) k) (sh z))
  have hH (z : ι) : HasRecurrence (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv) (H z) := by
    exact hasRecurrence_polynomial_mul _ _ ((c z).map RatFunc.C) _
      (weighted_correction_hasRecurrence ih M hM v hv hd hq p u hu g I a J b bound (sh z) (hs z) (hf z) ψ)
  have heq : (fun n : ℕ => ∑ᶠ k : Index (r+1),
      (RatFunc.X : RatFunc K)^ψ k * RatFunc.C
        (∑ z, (c z).eval ((v^M)^n) * correction v p u g I a J b bound (Fin.cons (n:ℤ) k) (sh z))) =
      ∑ z, H z := by
    funext n
    simp only [map_sum,map_mul,Finset.mul_sum,Finset.sum_apply,H]
    rw [finsum_sum_comm]
    · apply Finset.sum_congr rfl
      intro z _
      rw [mul_finsum]
      apply finsum_congr
      intro k
      have he : ((c z).map RatFunc.C).eval ((RatFunc.C (v^M))^n) =
          RatFunc.C ((c z).eval ((v^M)^n)) := by
        rw [← map_pow, Polynomial.eval_map,Polynomial.eval₂_at_apply]
      rw [he]
      ring
    · intro z _
      have hfin := correction_slice_finiteSupport v hq p u g I a J b bound (sh z) (hs z) n (hf z n)
      have hh := GeneratingSourceLift.lifted_finiteSupport RatFunc.C RatFunc.X RatFunc.X_ne_zero _ ψ hfin
      apply hh.subset
      intro k hk
      obtain ⟨hx,hc⟩ := mul_ne_zero_iff.mp hk
      exact mul_ne_zero hx ((mul_ne_zero_iff.mp hc).2)
  rw [heq]
  exact hasRecurrence_sum _ _ _ H (fun z _ => hH z)


/-- Arbitrary finite-support mixed factorial multisums are q-holonomic.
The proof constructs a relation from the presentation and closes its exact
boundary by induction in the number of summed lattice coordinates. -/
theorem recurrenceClosure (r : ℕ) : RecurrenceClosure.{u} r := by
  induction r with
  | zero =>
    intro K inst v hv hd hq M hM α β instα p u hu g I a J b hf
    have hh := source_zeroDimension_hasRecurrence_basePower M hM v hv hd hq p u hu g I a J b
    have heq : (fun n : ℕ => ∑ᶠ k : Index 0, source v p u g I a J b (Fin.cons (n:ℤ) k)) =
        (fun n : ℕ => source v p u g I a J b (fun _ => (n:ℤ))) := by
      funext n
      rw [finsum_eq_sum_of_fintype]
      simp only [Finset.univ_unique,Finset.sum_singleton]
      congr 1
      funext i
      fin_cases i
      rfl
    rwa [heq]
  | succ r ih =>
    intro K inst v hv hd hq M hM α β instα p u hu g I a J b hf
    classical
    let A := complexity g I a J b
    let C := PolynomialPrefactor.prefactorDegree p
    let E := ResidueBoxRelation.externalSize M (r+1) A
    let L := ResidueBoxRelation.internalSize M (r+1) A C
    let box := ResidueBoxRelation.box M (r+1) A C
    let sh := ResidueBoxRelation.shift M (r+1) A C
    obtain ⟨c,hc,hrel⟩ := exists_kFree_relation_basePower M hM v hv hd hq p u hu g I a J b
    let shift : (Fin (r+1) → Fin L) → Index (r+1) := fun l i => ((l i).val:ℤ)
    have hinj : Function.Injective shift := by
      intro l l' he
      funext i
      apply Fin.ext
      have hh := congrFun he i
      change ((l i).val:ℤ)=((l' i).val:ℤ) at hh
      exact_mod_cast hh
    have hsplit (n : ℕ) (k : Index (r+1)) (z : Fin E × (Fin (r+1) → Fin L)) :
        Fin.cons (n:ℤ) k + sh z = Fin.cons ((n+z.1.val:ℕ):ℤ) (k+shift z.2) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [sh,ResidueBoxRelation.shift]
      · simp [sh,ResidueBoxRelation.shift,shift]
    have hshiftfinite (z : Fin E × (Fin (r+1) → Fin L)) (n : ℕ) :
        Function.HasFiniteSupport (fun k : Index (r+1) =>
          source v p u g I a J b (Fin.cons (n:ℤ) k+sh z)) := by
      have hh := (hf (n+z.1.val)).fun_comp_of_injective
        (g := fun k : Index (r+1) => k+shift z.2) (add_left_injective _)
      simpa only [Function.comp_def,hsplit] using hh
    have hcorrfinite (z : Fin E × (Fin (r+1) → Fin L)) (n : ℕ) :
        Function.HasFiniteSupport (fun k : Index (r+1) =>
          correction v p u g I a J b box (Fin.cons (n:ℤ) k) (sh z)) := by
      exact correction_slice_finiteSupport v hq p u g I a J b box (sh z)
        (ResidueBoxRelation.shift_mem_box M A C z) n (hshiftfinite z n)
    let BF (n : ℕ) (k : Index (r+1)) := ∑ z : Fin E × (Fin (r+1) → Fin L),
      (c z).eval ((v^M)^n) * correction v p u g I a J b box (Fin.cons (n:ℤ) k) (sh z)
    have hbfinite (n : ℕ) : Function.HasFiniteSupport (BF n) :=
      Function.HasFiniteSupport.sum (fun z => Function.HasFiniteSupport.mul_right _ (hcorrfinite z n)) _
    let F (n : ℕ) : AddMonoidAlgebra K (Index (r+1)) :=
      AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
        (fun k => source v p u g I a J b (Fin.cons (n:ℤ) k)) (hf n))
    let B (n : ℕ) : AddMonoidAlgebra K (Index (r+1)) :=
      AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (BF n) (hbfinite n))
    have hbrec (ψ : Index (r+1) →+ ℤ) :
        HasRecurrence (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv)
          (fun n => rationalLaurent (latticePushforward ψ (B n))) := by
      have hh := weighted_relationBoundary_hasRecurrence ih M hM v hv hd hq p u hu g I a J b
        box sh c (fun z => ResidueBoxRelation.shift_mem_box M A C z) hshiftfinite ψ
      have heq : (fun n => rationalLaurent (latticePushforward ψ (B n))) =
          (fun n => ∑ᶠ k : Index (r+1), (RatFunc.X : RatFunc K)^ψ k * RatFunc.C (BF n k)) := by
        funext n
        exact rationalLaurent_finite_source ψ (BF n) (hbfinite n)
      rw [heq]
      exact hh
    have hh := hasRecurrence_of_lattice_boundary (v^M) (pow_ne_zero M hv) (r+1) E
      shift hinj (fun j l => c (j,l))
      (by obtain ⟨⟨j,l⟩,hj⟩ := hc; exact ⟨j,l,hj⟩) F B
      (by
        intro n k
        have he := hrel (Fin.cons (n:ℤ) k)
        have hsht : ResidueBoxRelation.shift M (r+1) (complexity g I a J b)
            (PolynomialPrefactor.prefactorDegree p) = sh := rfl
        have hbox : ResidueBoxRelation.box M (r+1) (complexity g I a J b)
            (PolynomialPrefactor.prefactorDegree p) = box := rfl
        rw [hsht,hbox] at he
        simpa only [F,B,BF,Finsupp.ofSupportFinite_coe,Fintype.sum_prod_type,
          hsplit,Fin.cons_zero,zpow_natCast] using he) hbrec
    have heq : (fun n => (F n).coeff.sum (fun _ x => x)) =
        (fun n : ℕ => ∑ᶠ k : Index (r+1), source v p u g I a J b (Fin.cons (n:ℤ) k)) := by
      funext n
      symm
      apply finsum_eq_finsetSum_of_support_subset
      intro k hk
      exact Finsupp.mem_support_iff.mpr hk
    rwa [heq] at hh

/-- Public all-index recurrence theorem for the actual mixed source grammar. -/
theorem source_multisum_hasRecurrence
    {K α β : Type u} [Field K] [DecidableEq α] {r : ℕ}
    (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (M : ℕ) (hM : 0 < M)
    (p : MvPolynomial (Fin (r+1)) K) (u : Fin (r+1) → K) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1))
    (J : Finset β) (b : β → AffineIndex (r+1))
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
      source v p u g I a J b (Fin.cons (n:ℤ) k))) :
    HasRecurrence (v^M) (pow_ne_zero M hv)
      (fun n => ∑ᶠ k : Index r, source v p u g I a J b (Fin.cons (n:ℤ) k)) :=
  recurrenceClosure r v hv hd hq M hM p u hu g I a J b hf

end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.weighted_boundaryTerm_hasRecurrence

#print axioms JonesRec.Holonomic.MixedFactorialRelation.source_multisum_hasRecurrence
