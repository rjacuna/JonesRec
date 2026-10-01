import JonesRec.Holonomic.NumeratorProductBoundary
import JonesRec.Holonomic.AffineBoundary

/-! Boundary pieces inherit finite support from the actual shifted source.
The remaining weight need not have finite support on its own. -/
namespace JonesRec.Holonomic
open QSeries
variable {K : Type*} [Field K]

theorem factorialZ_ne_zero_iff (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0) (m : ℤ) :
    factorialZ v m ≠ 0 ↔ 0 ≤ m := by
  by_cases hm : 0 ≤ m
  · have hg : Generic v m.toNat := by
      intro j hj _
      have h := hq ((j:ℤ)-1) (by omega)
      simpa using h
    simp [factorialZ, not_lt.mpr hm, hm, qfac_ne_zero hg _ le_rfl]
  · simp [factorialZ, show m < 0 by omega, hm]

namespace NumeratorProductBoundary
variable {α β : Type*} [DecidableEq α]

theorem interior_support (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (m lower offset : ℤ) (hl : lower ≤ offset)
    (h : interior v m lower offset ≠ 0) : factorialZ v (m+offset) ≠ 0 := by
  have hn := (mul_ne_zero_iff.mp h).1
  have hm := (factorialZ_ne_zero_iff v hq (m+lower)).mp hn
  exact (factorialZ_ne_zero_iff v hq (m+offset)).mpr (by omega)

theorem defect_support (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (m lower offset : ℤ) (hl : lower ≤ offset)
    (h : numeratorDefect v m lower offset ≠ 0) : factorialZ v (m+offset) ≠ 0 := by
  have hm := numeratorDefect_support v m lower offset hl h
  exact (factorialZ_ne_zero_iff v hq (m+offset)).mpr (by omega)

/-- Every individual correction is supported inside the full shifted
factorial product, even when different corrections cancel each other. -/
theorem boundaryTerm_support (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (I T : Finset α) (m lower offset : α → ℤ)
    (hl : ∀ t ∈ I, lower t ≤ offset t)
    (h : boundaryTerm v I T m lower offset ≠ 0) :
    (∏ t ∈ I, factorialZ v (m t+offset t)) ≠ 0 := by
  obtain ⟨hdef, hint⟩ := mul_ne_zero_iff.mp h
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  by_cases hmem : t ∈ T
  · exact defect_support v hq _ _ _ (hl t ht)
      ((Finset.prod_ne_zero_iff.mp hdef) t hmem)
  · exact interior_support v hq _ _ _ (hl t ht)
      ((Finset.prod_ne_zero_iff.mp hint) t (Finset.mem_sdiff.mpr ⟨ht,hmem⟩))

theorem weighted_boundaryTerm_finiteSupport (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (I T : Finset α) (m : β → α → ℤ)
    (lower offset : α → ℤ) (hl : ∀ t ∈ I, lower t ≤ offset t) (w : β → K)
    (hf : Function.HasFiniteSupport
      (fun x => w x * ∏ t ∈ I, factorialZ v (m x t+offset t))) :
    Function.HasFiniteSupport (fun x => w x * boundaryTerm v I T (m x) lower offset) := by
  apply hf.subset
  intro x hx
  obtain ⟨hw, hb⟩ := mul_ne_zero_iff.mp hx
  exact mul_ne_zero hw (boundaryTerm_support v hq I T (m x) lower offset hl hb)

theorem weighted_boundary_finiteSupport (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (I : Finset α) (m : β → α → ℤ) (lower offset : α → ℤ)
    (hl : ∀ t ∈ I, lower t ≤ offset t) (w : β → K)
    (hf : Function.HasFiniteSupport
      (fun x => w x * ∏ t ∈ I, factorialZ v (m x t+offset t))) :
    Function.HasFiniteSupport (fun x => w x * boundary v I (m x) lower offset) := by
  classical
  simp only [boundary, Finset.mul_sum]
  exact Function.HasFiniteSupport.sum
    (fun T => weighted_boundaryTerm_finiteSupport v hq I T m lower offset hl w hf) _

noncomputable def boundaryRest (v : K) (I T : Finset α) (t : α)
    (m lower offset : α → ℤ) : K :=
  (∏ u ∈ T.erase t, numeratorDefect v (m u) (lower u) (offset u)) *
    ∏ u ∈ I \ T, interior v (m u) (lower u) (offset u)

theorem boundaryTerm_eq_defect_mul_rest (v : K) (I T : Finset α) (t : α)
    (ht : t ∈ T) (m lower offset : α → ℤ) :
    boundaryTerm v I T m lower offset =
      numeratorDefect v (m t) (lower t) (offset t) *
        boundaryRest v I T t m lower offset := by
  unfold boundaryTerm boundaryRest
  rw [← Finset.mul_prod_erase T _ ht]
  ring

/-- A chosen boundary atom in an actual mixed source removes one lattice
coordinate. Finite support is inherited from the complete shifted source. -/
theorem finsum_boundaryTerm_reduce (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (I T : Finset α) (hT : T ⊆ I) (t : α) (ht : t ∈ T)
    (m : β × ℤ → α → ℤ) (lower offset : α → ℤ)
    (hl : ∀ u ∈ I, lower u ≤ offset u) (w : β × ℤ → K)
    (hf : Function.HasFiniteSupport
      (fun p => w p * ∏ u ∈ I, factorialZ v (m p u+offset u)))
    (s : ℤ) (hs : s ≠ 0) (c : β → ℤ)
    (hm : ∀ p, m p t = s*p.2+c p.1) :
    (∑ᶠ p : β × ℤ, w p * boundaryTerm v I T (m p) lower offset) =
      ∑ j ∈ Finset.range (offset t-lower t).toNat, ∑ᶠ x : β,
        if s ∣ -offset t+(j:ℤ)-c x then
          let p := (x, (-offset t+(j:ℤ)-c x)/s)
          (w p * boundaryRest v I T t (m p) lower offset) * qfac v j else 0 := by
  have he : ∀ p, w p * boundaryTerm v I T (m p) lower offset =
      (w p * boundaryRest v I T t (m p) lower offset) *
        numeratorDefect v (s*p.2+c p.1) (lower t) (offset t) := by
    intro p
    rw [boundaryTerm_eq_defect_mul_rest v I T t ht, hm]
    ring
  have hfin := weighted_boundaryTerm_finiteSupport v hq I T m lower offset hl w hf
  simp_rw [he] at hfin ⊢
  exact finsum_numeratorDefect_lattice_of_finiteSupport v
    (fun p => w p * boundaryRest v I T t (m p) lower offset)
    s c (lower t) (offset t) hs (hl t (hT ht)) hfin

end NumeratorProductBoundary
end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.NumeratorProductBoundary.weighted_boundaryTerm_finiteSupport
#print axioms JonesRec.Holonomic.NumeratorProductBoundary.finsum_boundaryTerm_reduce
