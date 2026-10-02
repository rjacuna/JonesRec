import JonesRec.Holonomic.TowerLatticeBoundaryBudget
import JonesRec.Holonomic.TowerWeightedBoundaryBudget
import JonesRec.Holonomic.TowerEventualBase
import JonesRec.Holonomic.RectangularSeparation

namespace JonesRec.Holonomic.MixedFactorialRelation
open Polynomial PolynomialOreAction QuantitativeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
universe u

abbrev BudgetFamily (K : Type u) [Field K] (r : ℕ) :=
  ∀ (t : ℕ) (α β : Type u), [DecidableEq α] →
    ℕ → (v : TowerBaseHeight.field K t) →
    MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t) →
    (Fin (r+1) → TowerBaseHeight.field K t) → QuadraticIndex (r+1) →
    Finset α → (α → AffineIndex (r+1)) → Finset β → (β → AffineIndex (r+1)) → RecurrenceBudget

/-- This budget is defined only from the source presentation. Recurrence
coefficients, reconstructed operators and sequence samples are not inputs. -/
def sourceBudget {K : Type u} [Field K] : (r : ℕ) → BudgetFamily K r
  | 0 => fun t α β _ M v p u g I a J b => zeroDimensionTowerBudget M v p u g I a J b
  | r+1 => fun t α β _ M v p u g I a J b =>
      let A := complexity g I a J b
      let C := PolynomialPrefactor.prefactorDegree p
      let E := ResidueBoxRelation.externalSize M (r+1) A
      let L := ResidueBoxRelation.internalSize M (r+1) A C
      let box := ResidueBoxRelation.box M (r+1) A C
      let sh := ResidueBoxRelation.shift M (r+1) A C
      let ψ := RectangularSeparation.weight (r+1) L
      let B := TowerBaseHeight.intrinsic t (v^M)
      let D := TowerSourceHeight.relationQBudget M (r+1) A C
      let H := TowerSourceHeight.relationHeightBudget M A C (numerator v p u g I a J b)
      let bIH : LowerBudget (RatFunc (TowerBaseHeight.field K t)) r α β :=
        fun m p' u' g' I' a' J' b' => sourceBudget r (t+1) (α⊕α) (β⊕α) m
          (RatFunc.C v) p' u' g' I' a' J' b'
      TowerOre.latticeClosureBudget B E D H (Fintype.card (Fin (r+1) → Fin L))
        (weightedRelationBudget B M D v p u g I a J b box sh ψ bIH)

/-- A generic source-derived budget, proved by rank induction through exact
boundary recipes. No recurrence or annihilation of the source is a premise. -/
theorem source_multisum_hasBudget {K : Type u} [Field K] (r : ℕ) :
    ∀ (t : ℕ) (α β : Type u) [DecidableEq α]
      (M : ℕ) (hM : 0 < M) (v : TowerBaseHeight.field K t)
      (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
      (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
      (p : MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t))
      (u : Fin (r+1) → TowerBaseHeight.field K t) (hu : ∀ i, u i ≠ 0)
      (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1))
      (J : Finset β) (b : β → AffineIndex (r+1))
      (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        source v p u g I a J b (Fin.cons (n:ℤ) k))),
      TowerOre.HasRecurrenceBudget (TowerBaseHeight.embedding t) (v^M) (pow_ne_zero M hv)
        (fun n => ∑ᶠ k : Index r, source v p u g I a J b (Fin.cons (n:ℤ) k))
        (sourceBudget r t α β M v p u g I a J b) := by
  induction r with
  | zero =>
    intro t α β instα M hM v hv hd hq p u hu g I a J b hf
    have hh := source_zeroDimension_tower_budget M hM v hv hd hq p u hu g I a J b
    have heq : (fun n : ℕ => ∑ᶠ k : Index 0, source v p u g I a J b (Fin.cons (n:ℤ) k)) =
        (fun n : ℕ => source v p u g I a J b (fun _ => (n:ℤ))) := by
      funext n
      rw [finsum_eq_sum_of_fintype]
      simp only [Finset.univ_unique,Finset.sum_singleton]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [heq]
    exact hh
  | succ r ih =>
    intro t α β instα M hM v hv hd hq p u hu g I a J b hf
    classical
    let A := complexity g I a J b
    let C := PolynomialPrefactor.prefactorDegree p
    let E := ResidueBoxRelation.externalSize M (r+1) A
    let L := ResidueBoxRelation.internalSize M (r+1) A C
    let box := ResidueBoxRelation.box M (r+1) A C
    let sh := ResidueBoxRelation.shift M (r+1) A C
    obtain ⟨c,hc,hcD,hcH,hrel⟩ := exists_tower_bounded_kFree_relation_basePower M hM v hv hd hq p u hu g I a J b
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
    let F (n : ℕ) : AddMonoidAlgebra (TowerBaseHeight.field K t) (Index (r+1)) :=
      AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
        (fun k => source v p u g I a J b (Fin.cons (n:ℤ) k)) (hf n))
    let B (n : ℕ) : AddMonoidAlgebra (TowerBaseHeight.field K t) (Index (r+1)) :=
      AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (BF n) (hbfinite n))
    let ψ := RectangularSeparation.weight (r+1) L
    let baseH := TowerBaseHeight.intrinsic t (v^M)
    let coeffD := TowerSourceHeight.relationQBudget M (r+1) A C
    let coeffH := TowerSourceHeight.relationHeightBudget M A C (numerator v p u g I a J b)
    let bIH : LowerBudget (RatFunc (TowerBaseHeight.field K t)) r α β :=
      fun m p' u' g' I' a' J' b' => sourceBudget r (t+1) (α⊕α) (β⊕α) m
        (RatFunc.C v) p' u' g' I' a' J' b'
    have hbase := TowerBaseHeight.bounded_intrinsic t (v^M)
    have hv' : RatFunc.C v ≠ 0 := by exact (_root_.map_ne_zero RatFunc.C).mpr hv
    have hd' : RatFunc.C v - (RatFunc.C v)⁻¹ ≠ 0 := by
      rw [←map_inv₀,←map_sub]
      exact (_root_.map_ne_zero RatFunc.C).mpr hd
    have hq' (m : ℤ) (hm : 0 ≤ m) : QSeries.qn (RatFunc.C v) (m+1) ≠ 0 := by
      rw [←SourceFieldMap.map_qn]
      exact (_root_.map_ne_zero RatFunc.C).mpr (hq m hm)
    let bBoundary := weightedRelationBudget baseH M coeffD v p u g I a J b box sh ψ bIH
    have hbrec : TowerOre.HasRecurrenceBudget (TowerBaseHeight.embedding (t+1))
        (RatFunc.C (v^M)) (by exact (_root_.map_ne_zero RatFunc.C).mpr (pow_ne_zero M hv))
        (fun n => rationalLaurent (latticePushforward ψ (B n))) bBoundary := by
      have hh := weighted_relationBoundary_hasBudget (TowerBaseHeight.embedding_injective (t+1))
        M hM v hv hd hq p u hu g I a J b box sh c
        (fun z => ResidueBoxRelation.shift_mem_box M A C z) hshiftfinite ψ coeffD hcD
        (TowerBaseHeight.lift_constant hbase) bIH
        (fun m hm p' u' hu' g' I' a' J' b' hf' =>
          ih (t+1) (α⊕α) (β⊕α) m hm (RatFunc.C v) hv' hd' hq' p' u' hu' g' I' a' J' b' hf')
      have heq : (fun n => rationalLaurent (latticePushforward ψ (B n))) =
          (fun n => ∑ᶠ k : Index (r+1), (RatFunc.X : RatFunc (TowerBaseHeight.field K t))^ψ k * RatFunc.C (BF n k)) := by
        funext n
        exact rationalLaurent_finite_source ψ (BF n) (hbfinite n)
      rw [heq]
      exact hh
    have hL : 0 < L := by dsimp [L,ResidueBoxRelation.internalSize]; omega
    have hψ : Function.Injective (fun l => ψ (shift l)) :=
      RectangularSeparation.injective (r+1) L hL
    have hh := TowerOre.of_lattice_boundary (v^M) (pow_ne_zero M hv) hbase (r+1) E shift ψ hψ
      (fun j l => c (j,l)) (by obtain ⟨⟨j,l⟩,hj⟩ := hc; exact ⟨j,l,hj⟩)
      coeffD coeffH (fun j l => hcD (j,l)) (fun j l k => hcH (j,l) k) F B
      (by
        intro n k
        have he := hrel (Fin.cons (n:ℤ) k)
        have hsht : ResidueBoxRelation.shift M (r+1) (complexity g I a J b)
            (PolynomialPrefactor.prefactorDegree p) = sh := rfl
        have hbox : ResidueBoxRelation.box M (r+1) (complexity g I a J b)
            (PolynomialPrefactor.prefactorDegree p) = box := rfl
        rw [hsht,hbox] at he
        simpa only [F,B,BF,Finsupp.ofSupportFinite_coe,Fintype.sum_prod_type,
          hsplit,Fin.cons_zero,zpow_natCast] using he) bBoundary hbrec
    have heq : (fun n => (F n).coeff.sum (fun _ x => x)) =
        (fun n : ℕ => ∑ᶠ k : Index (r+1), source v p u g I a J b (Fin.cons (n:ℤ) k)) := by
      funext n
      symm
      apply finsum_eq_finsetSum_of_support_subset
      intro k hk
      exact Finsupp.mem_support_iff.mpr hk
    rw [heq] at hh
    exact hh

end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.source_multisum_hasBudget
