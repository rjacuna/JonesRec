import JonesRec.Holonomic.MixedParameterRelation
import JonesRec.Holonomic.MixedMultisum

/-! The quantitative dimension-zero induction base. Finite external defects
are handled by a source-derived onset rather than coefficient homogenization. -/
namespace JonesRec.Holonomic.MixedFactorialRelation
open NumeratorProductBoundary
variable {K α β : Type*} [Field K] [DecidableEq α]
noncomputable section

def correctionOnset (I : Finset α) (a : α → AffineIndex 1)
    (bound : Fin 1 → ℕ) (s : Index 1) : ℕ :=
  I.sup (fun t => (a t).constant.natAbs + ((a t).shiftLower bound).natAbs +
    ((a t).linear s).natAbs)+1

theorem correction_zero_after_onset
    (v : K) (p : MvPolynomial (Fin 1) K) (u : Fin 1 → K)
    (g : QuadraticIndex 1) (I : Finset α) (a : α → AffineIndex 1)
    (J : Finset β) (b : β → AffineIndex 1) (bound : Fin 1 → ℕ) (s : Index 1)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (n : ℕ)
    (hn : correctionOnset I a bound s ≤ n) :
    correction v p u g I a J b bound (fun _ => (n:ℤ)) s = 0 := by
  classical
  have hatom (t : α) (ht : t ∈ I) :
      numeratorDefect v ((a t).eval (fun _ => (n:ℤ)))
        ((a t).shiftLower bound) ((a t).linear s) = 0 := by
    by_cases he : (a t).coeff 0 = 0
    · exact constant_atom_defect_zero v (a t)
        (fun j => by simpa only [Fin.fin_one_eq_zero] using he) bound _ s
    · by_contra hz
      have hl := ((a t).linear_box_bounds bound s hs).1
      have heval : (a t).eval (fun _ => (n:ℤ)) =
          (a t).constant+(a t).coeff 0*(n:ℤ) := by
        simp [AffineIndex.eval,AffineIndex.linear]
      rw [heval] at hz
      have hb := external_defect_index_bound v (a t).constant ((a t).coeff 0)
        ((a t).shiftLower bound) ((a t).linear s) he hl n hz
      have hsup := Finset.le_sup (f := fun t => (a t).constant.natAbs +
        ((a t).shiftLower bound).natAbs + ((a t).linear s).natAbs) ht
      unfold correctionOnset at hn
      omega
  simp only [correction,NumeratorFactorialProduct.boundary,
    NumeratorProductBoundary.boundary]
  have hsum : (∑ T ∈ I.powerset.erase ∅, boundaryTerm v I T
      (fun t => (a t).eval (fun _ => (n:ℤ)))
      (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) = 0 := by
    apply Finset.sum_eq_zero
    intro T hT
    obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
    have hsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    rw [boundaryTerm_eq_defect_mul_rest v I T t ht,hatom t (hsub ht),zero_mul]
  rw [hsum,mul_zero]

def zeroDimensionOnset (M A C : ℕ) (I : Finset α) (a : α → AffineIndex 1) : ℕ :=
  (Finset.univ : Finset (ResidueBoxRelation.Labels M 0 A C)).sup
    (fun i => correctionOnset I a (ResidueBoxRelation.box M 0 A C)
      (ResidueBoxRelation.shift M 0 A C i))

/-- Nonzero eventual recurrence with explicit source-derived onset, order,
Q-degree and parameter height. No source recurrence or zero residual is assumed. -/
theorem source_zeroDimension_eventual_bounds
    (M : ℕ) (hM : 0 < M) (v : RatFunc K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin 1) (RatFunc K)) (u : Fin 1 → RatFunc K)
    (hu : ∀ j, u j ≠ 0) (g : QuadraticIndex 1)
    (I : Finset α) (a : α → AffineIndex 1)
    (J : Finset β) (b : β → AffineIndex 1) :
    let A := complexity g I a J b
    let C := PolynomialPrefactor.prefactorDegree p
    ∃ c : Fin (ResidueBoxRelation.externalSize M 0 A) → Polynomial (RatFunc K),
      (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ MixedSourceHeight.relationQBudget M 0 A C) ∧
      (∀ i j, RatFuncHeight.Bounded ((c i).coeff j)
        (MixedSourceHeight.relationHeightBudget M A C (numerator v p u g I a J b))) ∧
      ∀ n : ℕ, zeroDimensionOnset M A C I a ≤ n →
        ∑ i, (c i).eval ((v^M)^n)*
          source v p u g I a J b (fun _ => ((n+i.val:ℕ):ℤ)) = 0 := by
  classical
  dsimp only
  let A := complexity g I a J b
  let C := PolynomialPrefactor.prefactorDegree p
  obtain ⟨c,hc,hQ,hH,hr⟩ := exists_parameter_bounded_kFree_relation_basePower
    M hM v hv hd hq p u hu g I a J b
  let coeff : Fin (ResidueBoxRelation.externalSize M 0 A) → Polynomial (RatFunc K) :=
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

end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.source_zeroDimension_eventual_bounds
