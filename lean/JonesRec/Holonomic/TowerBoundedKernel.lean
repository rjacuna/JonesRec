import JonesRec.Holonomic.TowerBaseHeight
import JonesRec.Holonomic.ParameterTowerSwap
import JonesRec.Holonomic.MixedCoefficientHeight

/-! Finite matrix dimension counting with simultaneous external Q-degree and
base-parameter A-height bounds, through arbitrary generating-variable towers.
No kernel vector or recurrence is an input. -/
namespace JonesRec.Holonomic.TowerBoundedKernel
open Polynomial JonesRec.Ore
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F : Type*} [Field K] [Field F]

/-- A strict row/column deficit produces a nonzero polynomial-Q kernel with
explicit base-parameter height, uniformly through all auxiliary towers. -/
theorem exists_bounded_kernel {r : ℕ}
    (φ : PolyTower.ring K[X] r →+* F) (hφ : Function.Injective φ)
    {α β : Type*} [Fintype α] [Fintype β] (a : Matrix α β F[X])
    (hcard : Fintype.card α < Fintype.card β) (D H : ℕ)
    (hD : ∀ i j, (a i j).natDegree ≤ D)
    (hH : ∀ i j (k : Fin (D+1)), TowerBaseHeight.Bounded r φ ((a i j).coeff k.val) H) :
    ∃ z : β → F[X], (∃ j, z j ≠ 0) ∧
      (∀ j, (z j).natDegree ≤ Fintype.card β*D) ∧
      (∀ j n, TowerBaseHeight.Bounded r φ ((z j).coeff n)
        ((Fintype.card β*(Fintype.card β*D+1))*
          (Fintype.card α*Fintype.card β*(D+1)*H))) ∧
      ∀ i, ∑ j, a i j*z j = 0 := by
  classical
  obtain ⟨d,hd,_,p,hp,hb,he⟩ := TowerBaseHeight.clear_polynomial_family φ
    (fun ij : α × β => a ij.1 ij.2) D H
    (fun ij => hD ij.1 ij.2) (fun ij k => hH ij.1 ij.2 k)
  let s := ParameterTowerSwap.swap (K:=K) r
  let f : Polynomial (PolyTower.ring K r) →+* F := φ.comp s.symm.toRingHom
  have hf : Function.Injective f := hφ.comp s.symm.injective
  let mat : Matrix α β (Polynomial (Polynomial (PolyTower.ring K r))) :=
    fun i j => (p (i,j)).map s.toRingHom
  let W := Fintype.card α*Fintype.card β*(D+1)*H
  have hmD : ∀ i j, (mat i j).natDegree ≤ D := by
    intro i j
    exact Polynomial.natDegree_map_le.trans (hp (i,j))
  have hmW : ∀ i j n, ((mat i j).coeff n).natDegree ≤ W := by
    intro i j n
    rw [show (mat i j).coeff n = s ((p (i,j)).coeff n) from Polynomial.coeff_map _ _]
    apply (ParameterTowerSwap.band_iff_degree r W _).mp
    simpa only [Fintype.card_prod,W] using hb (i,j) n
  obtain ⟨c,hc,hcd,hcw,hcr⟩ := exists_bidegree_bounded_kernel f hf mat hcard D W hmD hmW
  let z : β → F[X] := fun j => (c j).map f
  have hmap : ∀ i j, (mat i j).map f = C (φ d)*a i j := by
    intro i j
    have hh := he (i,j)
    change ((p (i,j)).map s.toRingHom).map f = _
    rw [Polynomial.map_map]
    have hfcomp : f.comp s.toRingHom = φ := by
      ext x
      simp [f]
    rw [hfcomp]
    exact hh
  refine ⟨z,?_,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := hc
    exact ⟨j,fun hz => hj ((Polynomial.map_injective f hf) (by simpa only [z,Polynomial.map_zero] using hz))⟩
  · intro j
    exact Polynomial.natDegree_map_le.trans (hcd j)
  · intro j n
    have hband : s.symm ((c j).coeff n) ∈ TowerBaseHeight.band r
        ((Fintype.card β*(Fintype.card β*D+1))*W) := by
      apply (ParameterTowerSwap.band_iff_degree r _ _).mpr
      change (s (s.symm ((c j).coeff n))).natDegree ≤ _
      simpa only [s.apply_symm_apply] using hcw j n
    have hh := TowerBaseHeight.polynomial φ _ hband
    change TowerBaseHeight.Bounded r φ (((c j).map f).coeff n) _
    rw [Polynomial.coeff_map]
    exact hh
  · intro i
    have hh := congrArg (Polynomial.map f) (hcr i)
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_zero,hmap] at hh
    have hdC : (C (φ d) : F[X]) ≠ 0 := by simpa using hd
    apply (mul_eq_zero.mp (show C (φ d)*(∑ j, a i j*z j) = 0 from ?_)).resolve_left hdC
    simpa only [Finset.mul_sum,mul_assoc,z] using hh

end
end JonesRec.Holonomic.TowerBoundedKernel
#print axioms JonesRec.Holonomic.TowerBoundedKernel.exists_bounded_kernel
