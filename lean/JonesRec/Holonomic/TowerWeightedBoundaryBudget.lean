import JonesRec.Holonomic.TowerMixedBoundaryBudget
import JonesRec.Holonomic.MixedMultisumClosure

namespace JonesRec.Holonomic.QuantitativeBoundary
open Polynomial PolynomialOreAction
noncomputable section
variable {K : Type*} {F α β : Type u} [Field K] [Field F] [DecidableEq α] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* RatFunc F}

def weightedTermBudget (B M : ℕ) (v : F) (p : MvPolynomial (Fin (r+2)) F)
    (u : Fin (r+2) → F) (g : QuadraticIndex (r+2)) (I T : Finset α)
    (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2)) (ψ : Index (r+1) →+ ℤ)
    (bIH : LowerBudget (RatFunc F) r α β) : RecurrenceBudget :=
  boundaryTermBudget B M (RatFunc.C v) (MvPolynomial.map RatFunc.C p)
    (fun i => RatFunc.C (u i) * RatFunc.X ^ ((Fin.cons (0:ℤ) (fun j => ψ (latticeBasis j)) : Index (r+2)) i))
    g I T a J b bound s bIH
end
end JonesRec.Holonomic.QuantitativeBoundary

namespace JonesRec.Holonomic.MixedFactorialRelation
open Polynomial NumeratorProductBoundary PolynomialOreAction QuantitativeBoundary
noncomputable section
variable {K : Type*} {F α β : Type u} [Field K] [Field F] [DecidableEq α] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* RatFunc F}
theorem weighted_boundaryTerm_hasBudget
    (hφ : Function.Injective φ)
    (M : ℕ) (hM : 0 < M) (v : F) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+2)) F) (u : Fin (r+2) → F) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I T : Finset α) (hT : T ∈ I.powerset.erase ∅)
    (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2))
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i:ℤ))
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+s)))
    (ψ : Index (r+1) →+ ℤ)
    (hbase : TowerBaseHeight.Bounded h φ (RatFunc.C (v^M)) B)
    (bIH : LowerBudget (RatFunc F) r α β)
    (hIH : ∀ (L : ℕ), 0 < L →
      ∀ (p' : MvPolynomial (Fin (r+1)) (RatFunc F)) (u' : Fin (r+1) → RatFunc F),
      (∀ i, u' i ≠ 0) → ∀ (g' : QuadraticIndex (r+1))
      (I' : Finset (α ⊕ α)) (a' : α ⊕ α → AffineIndex (r+1))
      (J' : Finset (β ⊕ α)) (b' : β ⊕ α → AffineIndex (r+1)),
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        source (RatFunc.C v) p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))) →
      TowerOre.HasRecurrenceBudget φ ((RatFunc.C v)^L) (pow_ne_zero L (by simpa using hv))
        (fun n => ∑ᶠ k : Index r, source (RatFunc.C v) p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))
        (bIH L p' u' g' I' a' J' b')) :
    TowerOre.HasRecurrenceBudget φ (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv)
      (fun n : ℕ => ∑ᶠ k : Index (r+1),
        (RatFunc.X : RatFunc F)^ψ k * RatFunc.C
          (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
            boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
              (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)))
      (weightedTermBudget B M v p u g I T a J b bound s ψ bIH) := by
  let w : Index (r+2) := Fin.cons 0 (fun i => ψ (latticeBasis i))
  let u' : Fin (r+2) → RatFunc F := fun i => RatFunc.C (u i) * RatFunc.X ^ w i
  have hu' (i : Fin (r+2)) : u' i ≠ 0 := by
    exact mul_ne_zero (by simpa using hu i) (zpow_ne_zero _ RatFunc.X_ne_zero)
  have hv' : RatFunc.C v ≠ 0 := by simpa using hv
  have hd' : RatFunc.C v - (RatFunc.C v)⁻¹ ≠ 0 := by
    rw [← map_inv₀,← map_sub]
    exact (_root_.map_ne_zero RatFunc.C).mpr hd
  have hq' (m : ℤ) (hm : 0 ≤ m) : QSeries.qn (RatFunc.C v) (m+1) ≠ 0 := by
    rw [← SourceFieldMap.map_qn]
    exact (_root_.map_ne_zero RatFunc.C).mpr (hq m hm)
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
  have hh := boundaryTerm_hasBudget_of_lowerDimension hφ M hM (RatFunc.C v) hv'
    (by simpa only [map_pow] using hbase) hq'
    (MvPolynomial.map RatFunc.C p) u' hu' g I T hT a J b bound s hs hf' bIH hIH
  have hout := hh.const_mul _ ((RatFunc.X : RatFunc F)^(-ψ (fun i => s i.succ)))
  have hpoint (n : ℕ) (k : Index (r+1)) :
      (RatFunc.X : RatFunc F)^(-ψ (fun i => s i.succ)) *
        (PolynomialPrefactor.source (RatFunc.C v) (MvPolynomial.map RatFunc.C p) u' g J b
          (Fin.cons (n:ℤ) k+s) *
          boundaryTerm (RatFunc.C v) I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
            (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) =
      RatFunc.X ^ ψ k * RatFunc.C
        (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
          boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
            (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) := by
    rw [hpref,← map_boundaryTerm, map_mul]
    have hz : (RatFunc.X : RatFunc F)^(-ψ (fun i => s i.succ)) *
        RatFunc.X^(ψ k+ψ (fun i => s i.succ)) = RatFunc.X^ψ k := by
      rw [← zpow_add₀ RatFunc.X_ne_zero]
      congr 1
      omega
    linear_combination
      (RatFunc.C (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s)) *
        RatFunc.C (boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
          (fun t => (a t).shiftLower bound) (fun t => (a t).linear s))) * hz

  have heq : (fun n : ℕ => (RatFunc.X : RatFunc F)^(-ψ (fun i => s i.succ)) *
      ∑ᶠ k : Index (r+1),
        PolynomialPrefactor.source (RatFunc.C v) (MvPolynomial.map RatFunc.C p) u' g J b
          (Fin.cons (n:ℤ) k+s) *
          boundaryTerm (RatFunc.C v) I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
            (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) =
      (fun n : ℕ => ∑ᶠ k : Index (r+1),
        (RatFunc.X : RatFunc F)^ψ k * RatFunc.C
          (PolynomialPrefactor.source v p u g J b (Fin.cons (n:ℤ) k+s) *
            boundaryTerm v I T (fun t => (a t).eval (Fin.cons (n:ℤ) k))
              (fun t => (a t).shiftLower bound) (fun t => (a t).linear s))) := by
    funext n
    rw [mul_finsum]
    simp_rw [hpoint]
  rw [heq] at hout
  simpa only [← map_pow,weightedTermBudget] using hout


end
end JonesRec.Holonomic.MixedFactorialRelation

namespace JonesRec.Holonomic.QuantitativeBoundary
open Polynomial PolynomialOreAction
noncomputable section
variable {F α β : Type u} [Field F] [DecidableEq α] {r : ℕ}
def weightedCorrectionBudget (B M : ℕ) (v : F) (p : MvPolynomial (Fin (r+2)) F)
    (u : Fin (r+2) → F) (g : QuadraticIndex (r+2)) (I : Finset α)
    (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2)) (ψ : Index (r+1) →+ ℤ)
    (bIH : LowerBudget (RatFunc F) r α β) : RecurrenceBudget :=
  (RecurrenceBudget.sup (I.powerset.erase ∅)
    (fun T => weightedTermBudget B M v p u g I T a J b bound s ψ bIH)).finiteSum B
      (I.powerset.erase ∅).card
end
end JonesRec.Holonomic.QuantitativeBoundary
namespace JonesRec.Holonomic.MixedFactorialRelation
open Polynomial NumeratorProductBoundary PolynomialOreAction QuantitativeBoundary
noncomputable section
variable {K : Type*} {F α β : Type u} [Field K] [Field F] [DecidableEq α] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* RatFunc F}
theorem weighted_correction_hasBudget
    (hφ : Function.Injective φ)
    (M : ℕ) (hM : 0 < M) (v : F) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+2)) F) (u : Fin (r+2) → F) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I : Finset α) (a : α → AffineIndex (r+2))
    (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (s : Index (r+2))
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i:ℤ))
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+s)))
    (ψ : Index (r+1) →+ ℤ)
    (hbase : TowerBaseHeight.Bounded h φ (RatFunc.C (v^M)) B)
    (bIH : LowerBudget (RatFunc F) r α β)
    (hIH : ∀ (L : ℕ), 0 < L →
      ∀ (p' : MvPolynomial (Fin (r+1)) (RatFunc F)) (u' : Fin (r+1) → RatFunc F),
      (∀ i, u' i ≠ 0) → ∀ (g' : QuadraticIndex (r+1))
      (I' : Finset (α ⊕ α)) (a' : α ⊕ α → AffineIndex (r+1))
      (J' : Finset (β ⊕ α)) (b' : β ⊕ α → AffineIndex (r+1)),
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        source (RatFunc.C v) p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))) →
      TowerOre.HasRecurrenceBudget φ ((RatFunc.C v)^L) (pow_ne_zero L (by simpa using hv))
        (fun n => ∑ᶠ k : Index r, source (RatFunc.C v) p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))
        (bIH L p' u' g' I' a' J' b')) :
    TowerOre.HasRecurrenceBudget φ (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv)
      (fun n : ℕ => ∑ᶠ k : Index (r+1),
        (RatFunc.X : RatFunc F)^ψ k * RatFunc.C
          (correction v p u g I a J b bound (Fin.cons (n:ℤ) k) s))
      (weightedCorrectionBudget B M v p u g I a J b bound s ψ bIH) := by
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
    (RatFunc.X : RatFunc F)^ψ k * RatFunc.C (term T n k)
  have hH : ∀ T ∈ I.powerset.erase ∅,
      TowerOre.HasRecurrenceBudget φ (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv) (H T) (weightedTermBudget B M v p u g I T a J b bound s ψ bIH) := by
    intro T hT
    exact weighted_boundaryTerm_hasBudget hφ M hM v hv hd hq p u hu g I T hT a J b bound s hs hf ψ hbase bIH hIH
  have heq : (fun n : ℕ => ∑ᶠ k : Index (r+1),
      (RatFunc.X : RatFunc F)^ψ k * RatFunc.C
        (correction v p u g I a J b bound (Fin.cons (n:ℤ) k) s)) =
      ∑ T ∈ I.powerset.erase ∅, H T := by
    funext n
    simp only [correction,NumeratorFactorialProduct.boundary,NumeratorProductBoundary.boundary,
      Finset.mul_sum,map_sum,Finset.sum_apply,H,term]
    rw [finsum_sum_comm]
    intro T _
    exact GeneratingSourceLift.lifted_finiteSupport RatFunc.C RatFunc.X RatFunc.X_ne_zero _ ψ (htfinite T n)
  rw [heq]
  exact TowerOre.HasRecurrenceBudget.finset_sum_variable hφ _ hbase _ H _ hH

end
end JonesRec.Holonomic.MixedFactorialRelation

namespace JonesRec.Holonomic.QuantitativeBoundary
open Polynomial PolynomialOreAction
noncomputable section
variable {F α β : Type u} [Field F] [DecidableEq α] {r : ℕ}
def weightedRelationBudget {ι : Type*} [Fintype ι]
    (B M D : ℕ) (v : F) (p : MvPolynomial (Fin (r+2)) F)
    (u : Fin (r+2) → F) (g : QuadraticIndex (r+2)) (I : Finset α)
    (a : α → AffineIndex (r+2)) (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (sh : ι → Index (r+2)) (ψ : Index (r+1) →+ ℤ)
    (bIH : LowerBudget (RatFunc F) r α β) : RecurrenceBudget :=
  (RecurrenceBudget.sup Finset.univ (fun z => TowerOre.polynomialWeightBudget B D
    (weightedCorrectionBudget B M v p u g I a J b bound (sh z) ψ bIH))).finiteSum B (Fintype.card ι)
end
end JonesRec.Holonomic.QuantitativeBoundary
namespace JonesRec.Holonomic.MixedFactorialRelation
open Polynomial NumeratorProductBoundary PolynomialOreAction QuantitativeBoundary
noncomputable section
variable {K : Type*} {F α β : Type u} [Field K] [Field F] [DecidableEq α] {r h : ℕ}
  {φ : PolyTower.ring K[X] h →+* RatFunc F}
theorem weighted_relationBoundary_hasBudget
    {ι : Type*} [Fintype ι] (hφ : Function.Injective φ)
    (M : ℕ) (hM : 0 < M) (v : F) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+2)) F) (u : Fin (r+2) → F) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex (r+2)) (I : Finset α) (a : α → AffineIndex (r+2))
    (J : Finset β) (b : β → AffineIndex (r+2))
    (bound : Fin (r+2) → ℕ) (sh : ι → Index (r+2)) (c : ι → Polynomial F)
    (hs : ∀ z i, 0 ≤ sh z i ∧ sh z i ≤ (bound i:ℤ))
    (hf : ∀ z (n : ℕ), Function.HasFiniteSupport (fun k : Index (r+1) =>
      source v p u g I a J b (Fin.cons (n:ℤ) k+sh z)))
    (ψ : Index (r+1) →+ ℤ) (D : ℕ) (hcD : ∀ z, (c z).natDegree ≤ D)
    (hbase : TowerBaseHeight.Bounded h φ (RatFunc.C (v^M)) B)
    (bIH : LowerBudget (RatFunc F) r α β)
    (hIH : ∀ (L : ℕ), 0 < L →
      ∀ (p' : MvPolynomial (Fin (r+1)) (RatFunc F)) (u' : Fin (r+1) → RatFunc F),
      (∀ i, u' i ≠ 0) → ∀ (g' : QuadraticIndex (r+1))
      (I' : Finset (α ⊕ α)) (a' : α ⊕ α → AffineIndex (r+1))
      (J' : Finset (β ⊕ α)) (b' : β ⊕ α → AffineIndex (r+1)),
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        source (RatFunc.C v) p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))) →
      TowerOre.HasRecurrenceBudget φ ((RatFunc.C v)^L) (pow_ne_zero L (by simpa using hv))
        (fun n => ∑ᶠ k : Index r, source (RatFunc.C v) p' u' g' I' a' J' b' (Fin.cons (n:ℤ) k))
        (bIH L p' u' g' I' a' J' b')) :
    TowerOre.HasRecurrenceBudget φ (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv)
      (fun n : ℕ => ∑ᶠ k : Index (r+1),
        (RatFunc.X : RatFunc F)^ψ k * RatFunc.C
          (∑ z, (c z).eval ((v^M)^n) * correction v p u g I a J b bound (Fin.cons (n:ℤ) k) (sh z)))
      (weightedRelationBudget B M D v p u g I a J b bound sh ψ bIH) := by
  classical
  let H (z : ι) (n : ℕ) := ((c z).map RatFunc.C).eval ((RatFunc.C (v^M))^n) *
    ∑ᶠ k : Index (r+1), (RatFunc.X : RatFunc F)^ψ k *
      RatFunc.C (correction v p u g I a J b bound (Fin.cons (n:ℤ) k) (sh z))
  have hH (z : ι) : TowerOre.HasRecurrenceBudget φ (RatFunc.C (v^M)) (by simpa using pow_ne_zero M hv) (H z)
      (TowerOre.polynomialWeightBudget B D (weightedCorrectionBudget B M v p u g I a J b bound (sh z) ψ bIH)) := by
    exact (weighted_correction_hasBudget hφ M hM v hv hd hq p u hu g I a J b bound (sh z) (hs z) (hf z) ψ hbase bIH hIH).polynomial_mul
      hφ _ hbase ((c z).map RatFunc.C) D (Polynomial.natDegree_map_le.trans (hcD z))
  have heq : (fun n : ℕ => ∑ᶠ k : Index (r+1),
      (RatFunc.X : RatFunc F)^ψ k * RatFunc.C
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
  exact TowerOre.HasRecurrenceBudget.finset_sum_variable hφ _ hbase Finset.univ H _ (fun z _ => hH z)
end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.weighted_boundaryTerm_hasBudget
#print axioms JonesRec.Holonomic.MixedFactorialRelation.weighted_correction_hasBudget
#print axioms JonesRec.Holonomic.MixedFactorialRelation.weighted_relationBoundary_hasBudget
