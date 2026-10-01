import JonesRec.Holonomic.MixedBasePowerRelation
import JonesRec.Holonomic.BoundaryRecurrence
import JonesRec.Holonomic.NumeratorBoundarySupport

/-! The genuine dimension-zero base of mixed-factorial summation closure.
The inhomogeneous correction is proved finitely supported from its explicit
factorial strips; no residual recurrence is an input. -/
namespace JonesRec.Holonomic.MixedFactorialRelation
open NumeratorProductBoundary PolynomialOreAction
variable {K α β : Type*} [Field K] [DecidableEq α]
noncomputable section

theorem finiteSupport_sum_mem {ι γ : Type*} (S : Finset ι) (f : ι → γ → K)
    (hf : ∀ i ∈ S, Function.HasFiniteSupport (f i)) :
    Function.HasFiniteSupport (fun n => ∑ i ∈ S, f i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Function.hasFiniteSupport_zero : Function.HasFiniteSupport (fun _ : γ => (0 : K)))
  | @insert i S hi ih =>
    have h := (hf i (by simp)).add (ih (fun j hj => hf j (by simp [hj])))
    apply h.subset
    intro n hn
    simpa only [Function.mem_support, Pi.add_apply, Finset.sum_insert hi] using hn

theorem boundaryTerm_zeroDimension_finiteSupport
    (v : K) (I T : Finset α) (hT : T ∈ I.powerset.erase ∅)
    (a : α → AffineIndex 1) (bound : Fin 1 → ℕ) (s : Index 1)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    Function.HasFiniteSupport (fun n : ℕ => boundaryTerm v I T
      (fun t => (a t).eval (fun _ => (n : ℤ)))
      (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)) := by
  classical
  obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
  have hsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
  simp_rw [boundaryTerm_eq_defect_mul_rest v I T t ht]
  by_cases he : (a t).coeff 0 = 0
  · have hz : ∀ n : ℕ, numeratorDefect v ((a t).eval (fun _ => (n:ℤ)))
        ((a t).shiftLower bound) ((a t).linear s) = 0 := by
      intro n
      exact constant_atom_defect_zero v (a t)
        (fun j => by simpa only [Fin.fin_one_eq_zero] using he) bound _ s
    simp only [hz, zero_mul]
    exact Function.hasFiniteSupport_zero
  · have hf := external_defect_finiteSupport v (a t).constant ((a t).coeff 0)
      ((a t).shiftLower bound) ((a t).linear s) he
      ((a t).linear_box_bounds bound s hs).1
    have heval (n : ℕ) : (a t).eval (fun _ => (n:ℤ)) =
        (a t).constant + (a t).coeff 0 * (n:ℤ) := by
      simp [AffineIndex.eval, AffineIndex.linear]
    have h := hf.mul_left
      (fun n => boundaryRest v I T t (fun t => (a t).eval (fun _ => (n:ℤ)))
        (fun t => (a t).shiftLower bound) (fun t => (a t).linear s))
    apply h.subset
    intro n hn
    simpa only [Function.mem_support, Pi.mul_apply, heval] using hn

theorem correction_zeroDimension_finiteSupport
    (v : K) (p : MvPolynomial (Fin 1) K) (u : Fin 1 → K)
    (g : QuadraticIndex 1) (I : Finset α) (a : α → AffineIndex 1)
    (J : Finset β) (b : β → AffineIndex 1) (bound : Fin 1 → ℕ) (s : Index 1)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    Function.HasFiniteSupport (fun n : ℕ =>
      correction v p u g I a J b bound (fun _ => (n:ℤ)) s) := by
  classical
  simp only [correction, NumeratorFactorialProduct.boundary,
    NumeratorProductBoundary.boundary, Finset.mul_sum]
  apply finiteSupport_sum_mem
  intro T hT
  exact Function.HasFiniteSupport.mul_right _ (boundaryTerm_zeroDimension_finiteSupport v I T hT a bound s hs)

/-- Every actual one-variable mixed source has a nonzero all-index recurrence
in every positive external base power. Numerator support boundaries are
homogenized after their finite support has been proved explicitly. -/
theorem source_zeroDimension_hasRecurrence_basePower
    (M : ℕ) (hM : 0 < M) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin 1) K) (u : Fin 1 → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex 1) (I : Finset α) (a : α → AffineIndex 1)
    (J : Finset β) (b : β → AffineIndex 1) :
    HasRecurrence (v^M) (pow_ne_zero M hv)
      (fun n : ℕ => source v p u g I a J b (fun _ => (n:ℤ))) := by
  classical
  let A := complexity g I a J b
  let C := PolynomialPrefactor.prefactorDegree p
  obtain ⟨c,hc,hrel⟩ := exists_kFree_relation_basePower M hM v hv hd hq p u hu g I a J b
  let coeff : Fin (ResidueBoxRelation.externalSize M 0 A) → Polynomial K :=
    fun j => c (j, fun z => Fin.elim0 z)
  have hn : ∃ j, coeff j ≠ 0 := by
    obtain ⟨⟨j,l⟩,hj⟩ := hc
    have hl : l = (fun z => Fin.elim0 z) := Subsingleton.elim _ _
    exact ⟨j, by simpa [coeff,hl] using hj⟩
  let F : ℕ → K := fun n => source v p u g I a J b (fun _ => (n:ℤ))
  let H : ℕ → K := fun n => ∑ i,
    (c i).eval ((v^M)^(n:ℤ)) * correction v p u g I a J b
      (ResidueBoxRelation.box M 0 A C) (fun _ => (n:ℤ))
      (ResidueBoxRelation.shift M 0 A C i)
  have hH : Function.HasFiniteSupport H := by
    apply Function.HasFiniteSupport.sum
    intro i
    exact Function.HasFiniteSupport.mul_right _ (correction_zeroDimension_finiteSupport v p u g I a J b _ _
      (ResidueBoxRelation.shift_mem_box M A C i))
  apply hasRecurrence_of_inhomogeneous (v^M) (pow_ne_zero M hv)
    (ofCoefficients (v^M) coeff) (ofCoefficients_ne_zero _ coeff hn) F H
  · funext n
    rw [act_ofCoefficients]
    have he := hrel (fun _ => (n:ℤ))
    have hshift (i : ResidueBoxRelation.Labels M 0 A C) :
        (fun _ : Fin 1 => (n:ℤ)) + ResidueBoxRelation.shift M 0 A C i =
          (fun _ => ((n+i.1.val : ℕ):ℤ)) := by
      funext z
      fin_cases z
      rfl
    have huq : (default : Fin 0 → Fin (ResidueBoxRelation.internalSize M 0 A C)) =
        (fun z => Fin.elim0 z) := Subsingleton.elim _ _
    simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, zpow_natCast] at he
    simp only [H,Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, zpow_natCast]
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    rw [huq]
    congr 1
    exact congrArg (source v p u g I a J b) (hshift (i,fun z => Fin.elim0 z)).symm
  · exact hasRecurrence_of_finiteSupport _ _ H hH

end
end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.source_zeroDimension_hasRecurrence_basePower
