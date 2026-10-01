import JonesRec.Holonomic.MixedEventualBase
import JonesRec.Holonomic.TowerParameterRelation
import JonesRec.Holonomic.TowerRecurrenceBudget

/-! Actual dimension-zero source producer retaining the original quantum
parameter height through arbitrary auxiliary generating-field towers. -/
namespace JonesRec.Holonomic.MixedFactorialRelation
open NumeratorProductBoundary PolynomialOreAction
variable {K α β : Type*} [Field K] [DecidableEq α] {t : ℕ}
noncomputable section

/-- Nonzero eventual recurrence with explicit source-derived onset, order,
Q-degree and parameter height. No source recurrence or zero residual is assumed. -/
theorem source_zeroDimension_tower_eventual_bounds
    (M : ℕ) (hM : 0 < M) (v : TowerBaseHeight.field K t) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin 1) (TowerBaseHeight.field K t)) (u : Fin 1 → TowerBaseHeight.field K t)
    (hu : ∀ j, u j ≠ 0) (g : QuadraticIndex 1)
    (I : Finset α) (a : α → AffineIndex 1)
    (J : Finset β) (b : β → AffineIndex 1) :
    let A := complexity g I a J b
    let C := PolynomialPrefactor.prefactorDegree p
    ∃ c : Fin (ResidueBoxRelation.externalSize M 0 A) → Polynomial (TowerBaseHeight.field K t),
      (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ TowerSourceHeight.relationQBudget M 0 A C) ∧
      (∀ i j, TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) ((c i).coeff j)
        (TowerSourceHeight.relationHeightBudget M A C (numerator v p u g I a J b))) ∧
      ∀ n : ℕ, zeroDimensionOnset M A C I a ≤ n →
        ∑ i, (c i).eval ((v^M)^n)*
          source v p u g I a J b (fun _ => ((n+i.val:ℕ):ℤ)) = 0 := by
  classical
  dsimp only
  let A := complexity g I a J b
  let C := PolynomialPrefactor.prefactorDegree p
  obtain ⟨c,hc,hQ,hH,hr⟩ := exists_tower_bounded_kFree_relation_basePower
    M hM v hv hd hq p u hu g I a J b
  let coeff : Fin (ResidueBoxRelation.externalSize M 0 A) → Polynomial (TowerBaseHeight.field K t) :=
    fun j => c (j,fun z => Fin.elim0 z)
  have hn : ∃ j, coeff j ≠ 0 := by
    obtain ⟨⟨j,l⟩,hj⟩ := hc
    have hl : l = (fun z => Fin.elim0 z) := Subsingleton.elim _ _
    exact ⟨j,by simpa [coeff,hl] using hj⟩
  refine ⟨coeff,hn,fun i => hQ _,fun i j => hH _ j,?_⟩
  intro n hn
  have hzero (i : ResidueBoxRelation.Labels M 0 A C) :
      correction v p u g I a J b (ResidueBoxRelation.box M 0 A C)
        (fun _ => (n:ℤ)) (ResidueBoxRelation.shift M 0 A C i) = 0 := by
    apply correction_zero_after_onset _ _ _ _ _ _ _ _ _ _
      (ResidueBoxRelation.shift_mem_box M A C i) n
    exact (Finset.le_sup (f := fun i => correctionOnset I a
      (ResidueBoxRelation.box M 0 A C) (ResidueBoxRelation.shift M 0 A C i))
      (Finset.mem_univ i)).trans hn
  simp only [A,C] at hzero
  have he := hr (fun _ => (n:ℤ))
  simp only [hzero,mul_zero,Finset.sum_const_zero] at he
  have hshift (i : ResidueBoxRelation.Labels M 0 A C) :
      (fun _ : Fin 1 => (n:ℤ))+ResidueBoxRelation.shift M 0 A C i =
        (fun _ => ((n+i.1.val:ℕ):ℤ)) := by
    funext z
    fin_cases z
    rfl
  simp only [A,C] at hshift
  have huq : (default : Fin 0 → Fin (ResidueBoxRelation.internalSize M 0 A C)) =
      (fun z => Fin.elim0 z) := Subsingleton.elim _ _
  simp only [hshift,Fintype.sum_prod_type,Finset.univ_unique,
    Finset.sum_singleton,zpow_natCast,huq] at he
  exact he

/-- Numerical data for the zero-dimensional source induction base. -/
def zeroDimensionTowerBudget
    (M : ℕ) (v : TowerBaseHeight.field K t)
    (p : MvPolynomial (Fin 1) (TowerBaseHeight.field K t))
    (u : Fin 1 → TowerBaseHeight.field K t) (g : QuadraticIndex 1)
    (I : Finset α) (a : α → AffineIndex 1)
    (J : Finset β) (b : β → AffineIndex 1) : RecurrenceBudget :=
  let A := complexity g I a J b
  let C := PolynomialPrefactor.prefactorDegree p
  ⟨zeroDimensionOnset M A C I a, ResidueBoxRelation.externalSize M 0 A,
    TowerSourceHeight.relationQBudget M 0 A C,
    TowerSourceHeight.relationHeightBudget M A C (numerator v p u g I a J b)⟩

/-- The producer has no recurrence premise: its recurrence follows from the
actual source relation and the proved finite external-defect onset. -/
theorem source_zeroDimension_tower_budget
    (M : ℕ) (hM : 0 < M) (v : TowerBaseHeight.field K t)
    (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin 1) (TowerBaseHeight.field K t))
    (u : Fin 1 → TowerBaseHeight.field K t) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex 1) (I : Finset α) (a : α → AffineIndex 1)
    (J : Finset β) (b : β → AffineIndex 1) :
    TowerOre.HasRecurrenceBudget (TowerBaseHeight.embedding t) (v^M) (pow_ne_zero M hv)
      (fun n : ℕ => source v p u g I a J b (fun _ => (n:ℤ)))
      (zeroDimensionTowerBudget M v p u g I a J b) := by
  classical
  obtain ⟨c,hc,hQ,hH,hr⟩ := source_zeroDimension_tower_eventual_bounds
    M hM v hv hd hq p u hu g I a J b
  refine ⟨ofCoefficients (v^M) c,ofCoefficients_ne_zero _ c hc,?_,?_,?_,?_⟩
  · intro j hj
    exact ofCoefficients_ordLT _ c j (by dsimp [zeroDimensionTowerBudget] at hj; omega)
  · exact ofCoefficients_CoeffQBound _ c hQ
  · exact TowerOre.ofCoefficients_coefficient_height c _ hH
  · intro n hn
    rw [act_ofCoefficients]
    exact hr n hn

end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.source_zeroDimension_tower_budget
