import JonesRec.Holonomic.PlatProperFlat

/-! An actual plat block as one finite-support sum over three integer
coordinates: its fusion label and its two Racah summation indices. -/
namespace JonesRec.Holonomic.PlatBlockFlat
open JonesRec.Engine JonesRec.Engine.Plat PlatProperAtoms FiniteContraction
noncomputable section
variable {K : Type*} [Field K]

def delta (e : ℕ) (i : ℤ) : K := if i = (e : ℤ) then 1 else 0

theorem delta_finiteSupport (e : ℕ) : Function.HasFiniteSupport (delta (K := K) e) := by
  apply (Set.finite_singleton (e : ℤ)).subset
  intro i hi
  by_contra h
  have he : i ≠ (e : ℤ) := by simpa using h
  exact hi (by simp [delta, he])

@[simp] theorem finsum_delta (e : ℕ) : (∑ᶠ i : ℤ, delta (K := K) e i) = 1 := by
  have hs : Function.support (delta (K := K) e) ⊆ ({(e : ℤ)} : Finset ℤ) := by
    intro i hi
    by_contra h
    have he : i ≠ (e : ℤ) := by simpa using h
    exact hi (by simp [delta, he])
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp [delta]

def coefficient (A : K) (x n z : ℕ) (pos : Bool) (y' e : ℕ) : K :=
  Engine.twist A n n e pos * wE A x n z e * dY A x n z y'

def coordinateTerm (A : K) (x n z : ℕ) (pos : Bool) (y y' e : ℕ)
    (t : ℤ × ℤ × ℤ) : K :=
  delta e t.1 * (recoupleProperSummand A x n y' n z e t.2.1 *
    (recoupleProperSummand A x n y n z e t.2.2 * coefficient A x n z pos y' e))

theorem coordinateTerm_finiteSupport (A : K) (x n z : ℕ) (pos : Bool) (y y' e : ℕ) :
    Function.HasFiniteSupport (coordinateTerm A x n z pos y y' e) := by
  exact separated_product_finiteSupport _ _ (delta_finiteSupport e)
    (separated_product_finiteSupport _ _ (recoupleProperSummand_finiteSupport A x n y' n z e)
      ((recoupleProperSummand_finiteSupport A x n y n z e).mul_left (fun _ => coefficient A x n z pos y' e)))

theorem finsum_coordinateTerm (A : K) (x n z : ℕ) (pos : Bool) (y y' e : ℕ) :
    (∑ᶠ t : ℤ × ℤ × ℤ, coordinateTerm A x n z pos y y' e t) =
      Engine.recouple A x n y n z e * Engine.twist A n n e pos * wE A x n z e *
      Engine.recouple A x n y' n z e * dY A x n z y' := by
  unfold coordinateTerm
  let f := recoupleProperSummand A x n y' n z e
  let g := fun s => recoupleProperSummand A x n y n z e s * coefficient A x n z pos y' e
  have hf : Function.HasFiniteSupport f := recoupleProperSummand_finiteSupport A x n y' n z e
  have hg : Function.HasFiniteSupport g :=
    (recoupleProperSummand_finiteSupport A x n y n z e).mul_left (fun _ => coefficient A x n z pos y' e)
  change (∑ᶠ t : ℤ × ℤ × ℤ, delta e t.1 * (f t.2.1 * g t.2.2)) = _
  rw [← mul_finsums (delta e) (fun rs : ℤ × ℤ => f rs.1 * g rs.2)
    (delta_finiteSupport e) (separated_product_finiteSupport f g hf hg)]
  rw [finsum_delta, one_mul]
  rw [← mul_finsums f g hf hg]
  dsimp [f, g]
  rw [← finsum_mul, ← recouple_eq_finsum_proper, ← recouple_eq_finsum_proper]
  unfold coefficient
  ring

def blockTerm (A : K) (x n z : ℕ) (pos : Bool) (y y' : ℕ) (t : ℤ × ℤ × ℤ) : K :=
  ∑ e ∈ (chE x n z).toFinset, coordinateTerm A x n z pos y y' e t

theorem blockTerm_finiteSupport (A : K) (x n z : ℕ) (pos : Bool) (y y' : ℕ) :
    Function.HasFiniteSupport (blockTerm A x n z pos y y') := by
  exact Function.HasFiniteSupport.sum (fun e => coordinateTerm_finiteSupport A x n z pos y y' e) _

theorem blk_eq_finsum (A : K) (x n z : ℕ) (pos : Bool) (y y' : ℕ) :
    blk A x n z pos y y' = ∑ᶠ t : ℤ × ℤ × ℤ, blockTerm A x n z pos y y' t := by
  unfold blockTerm
  rw [finsum_sum_comm _ _ (fun e he => coordinateTerm_finiteSupport A x n z pos y y' e)]
  simp_rw [finsum_coordinateTerm]
  exact (List.sum_toFinset _ (chE_nodup x n z)).symm

/-- The apparent finite channel sum in blockTerm collapses to a single
admissibility guard on its first integer coordinate. There is no hidden
color-sized sum in the integrand. -/
theorem blockTerm_eq_guard (A : K) (x n z : ℕ) (pos : Bool) (y y' : ℕ) (t : ℤ × ℤ × ℤ) :
    blockTerm A x n z pos y y' t =
      if 0 ≤ t.1 ∧ t.1.toNat ∈ chE x n z then
        recoupleProperSummand A x n y' n z t.1.toNat t.2.1 *
          (recoupleProperSummand A x n y n z t.1.toNat t.2.2 * coefficient A x n z pos y' t.1.toNat)
      else 0 := by
  classical
  unfold blockTerm
  by_cases ht : 0 ≤ t.1
  · have he : t.1 = (t.1.toNat : ℤ) := by omega
    by_cases hm : t.1.toNat ∈ chE x n z
    · rw [if_pos ⟨ht,hm⟩, Finset.sum_eq_single t.1.toNat]
      · simp only [coordinateTerm, delta, if_pos he, one_mul]
      · intro j hj hne
        have hj' : t.1 ≠ (j : ℤ) := by omega
        simp [coordinateTerm, delta, hj']
      · intro hnot
        exact False.elim (hnot (List.mem_toFinset.mpr hm))
    · rw [if_neg (by simp [hm])]
      apply Finset.sum_eq_zero
      intro j hj
      have hne : j ≠ t.1.toNat := by
        intro hz
        subst j
        exact hm (List.mem_toFinset.mp hj)
      have hj' : t.1 ≠ (j : ℤ) := by omega
      simp [coordinateTerm, delta, hj']
  · rw [if_neg (by simp [ht])]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : t.1 ≠ (j : ℤ) := by omega
    simp [coordinateTerm, delta, hj']

/-- The channel domain is a conjunction of affine inequalities and parity
conditions on the integer lattice, with no `toNat` in its formulation. -/
abbrev channelGuard (x n z : ℕ) (e : ℤ) : Prop :=
  0 ≤ e ∧ e % 2 = 0 ∧ e ≤ 2 * (n : ℤ) ∧
  ((x : ℤ) + e + (z : ℤ)) % 2 = 0 ∧
  (x : ℤ) ≤ e + (z : ℤ) ∧ e ≤ (x : ℤ) + (z : ℤ) ∧
  (z : ℤ) ≤ (x : ℤ) + e

theorem channelGuard_iff (x n z : ℕ) (e : ℤ) :
    channelGuard x n z e ↔ 0 ≤ e ∧ e.toNat ∈ chE x n z := by
  rw [mem_chE]
  unfold channelGuard JonesRec.TLC.TLCat.Adm
  omega

theorem blockTerm_eq_affine_guard (A : K) (x n z : ℕ) (pos : Bool)
    (y y' : ℕ) (t : ℤ × ℤ × ℤ) :
    blockTerm A x n z pos y y' t =
      if channelGuard x n z t.1 then
        recoupleProperSummand A x n y' n z t.1.toNat t.2.1 *
          (recoupleProperSummand A x n y n z t.1.toNat t.2.2 *
            coefficient A x n z pos y' t.1.toNat)
      else 0 := by
  classical
  simp only [blockTerm_eq_guard, channelGuard_iff]

#print axioms channelGuard_iff
#print axioms blockTerm_eq_affine_guard
#print axioms blk_eq_finsum
#print axioms blockTerm_eq_guard

end
end JonesRec.Holonomic.PlatBlockFlat
