import JonesRec.Holonomic.JonesSourceRecipe
import JonesRec.Holonomic.LatticeResidue

/-! Finite fibers of the actual compiled knot source on residue classes.
Support is inherited from the exact engine source, not postulated. -/
namespace JonesRec.Holonomic.JonesSourceSupport
open PlatGlobalSource JonesSourceRecipe
noncomputable section
variable {K : Type*} [Field K]

theorem residuePoint_compose {r : ℕ} (ρ σ x : Index r) :
    AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x) =
      AffineIndex.residuePoint 4 (fun i => ρ i+2*σ i) x := by
  funext i
  simp only [AffineIndex.residuePoint]
  ring

def fiber (P : Engine.Plat) (ρ σ : Index (coordinateCount P+1)) (n : ℤ)
    (k : Index (coordinateCount P)) : Index (coordinateCount P) :=
  Fin.tail (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ (Fin.cons n k)))

theorem fiber_injective (P : Engine.Plat) (ρ σ : Index (coordinateCount P+1)) (n : ℤ) :
    Function.Injective (fiber P ρ σ n) := by
  intro a b hab
  funext i
  have he := congrFun hab i
  simp only [fiber,Fin.tail,AffineIndex.residuePoint,Fin.cons_succ] at he
  omega

theorem external_color (P : Engine.Plat) (ρ σ : Index (coordinateCount P+1)) (n : ℤ)
    (k : Index (coordinateCount P)) :
    (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ (Fin.cons n k))) 0 =
      ρ 0+2*σ 0+4*n := by
  simp only [AffineIndex.residuePoint,Fin.cons_zero]
  ring

/-- All finite-support obligations of the mixed summation compiler are
discharged for the concrete residue recipe of any plat presentation. -/
theorem compiled_fiber_finiteSupport (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (ρ σ : Index (coordinateCount P+1)) (n : ℤ)
    (hn : 0 ≤ ρ 0+2*σ 0+4*n) :
    Function.HasFiniteSupport (fun k : Index (coordinateCount P) =>
      MixedRecipe.compiled (A^2) (JonesSourceRecipe.recipe A P ρ σ) (Fin.cons n k)) := by
  have hf := PlatCoordinateEquiv.jonesSource_finiteSupport A
    (fun m => hq m (by omega)) P (ρ 0+2*σ 0+4*n).toNat
  have hg := Function.HasFiniteSupport.fun_comp_of_injective
    (g := fiber P ρ σ n) (fiber_injective P ρ σ n) hf
  have he : (fun k : Index (coordinateCount P) =>
      MixedRecipe.compiled (A^2) (JonesSourceRecipe.recipe A P ρ σ) (Fin.cons n k)) =
      fun k => PlatCoordinateEquiv.jonesSource A P (ρ 0+2*σ 0+4*n).toNat (fiber P ρ σ n k) := by
    funext k
    rw [JonesSourceRecipe.compiled_eq A hA hq P ρ σ (Fin.cons n k)
      (by simpa only [external_color] using hn)]
    simp only [external_color,fiber]
  rw [he]
  exact hg

theorem compiled_nat_fibers_finiteSupport (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (ρ σ : Index (coordinateCount P+1))
    (hρ : 0 ≤ ρ 0) (hσ : 0 ≤ σ 0) (n : ℕ) :
    Function.HasFiniteSupport (fun k : Index (coordinateCount P) =>
      MixedRecipe.compiled (A^2) (JonesSourceRecipe.recipe A P ρ σ) (Fin.cons (n:ℤ) k)) :=
  compiled_fiber_finiteSupport A hA hq P ρ σ n (by omega)

def low {r : ℕ} (ρ : Index r) : Index r := fun i => ρ i % 2
def high {r : ℕ} (ρ : Index r) : Index r := fun i => ρ i / 2

theorem binary_residue {r : ℕ} (ρ x : Index r) :
    AffineIndex.residuePoint 2 (low ρ) (AffineIndex.residuePoint 2 (high ρ) x) =
      AffineIndex.residuePoint 4 ρ x := by
  funext i
  simp only [AffineIndex.residuePoint,low,high]
  omega

def recipe4 (A : K) (P : Engine.Plat) (ρ : Index (coordinateCount P+1)) :
    MixedRecipe.Data K (coordinateCount P+1) :=
  JonesSourceRecipe.recipe A P (low ρ) (high ρ)

theorem recipe4_bases_nonzero (A : K) (hA : A ≠ 0) (P : Engine.Plat)
    (ρ : Index (coordinateCount P+1)) (i : Fin (coordinateCount P+1)) :
    (recipe4 A P ρ).bases i ≠ 0 := JonesSourceRecipe.bases_nonzero A hA _ _ _ i

theorem compiled4_eq (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (ρ : Index (coordinateCount P+1)) (n : ℤ)
    (k : Index (coordinateCount P)) (hn : 0 ≤ ρ 0+4*n) :
    MixedRecipe.compiled (A^2) (recipe4 A P ρ) (Fin.cons n k) =
      PlatCoordinateEquiv.jonesSource A P (ρ 0+4*n).toNat
        (AffineIndex.residuePoint 4 (Fin.tail ρ) k) := by
  have he : low ρ 0 + 2*(high ρ 0+2*n) = ρ 0+4*n := by
    simp only [low,high]
    omega
  rw [recipe4, JonesSourceRecipe.compiled_eq A hA hq P (low ρ) (high ρ) (Fin.cons n k)]
  · rw [binary_residue]
    rfl
  · change 0 ≤ low ρ 0+2*(high ρ 0+2*n)
    rw [he]
    exact hn

theorem compiled4_finiteSupport (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (ρ : Index (coordinateCount P+1)) (hρ : 0 ≤ ρ 0) (n : ℕ) :
    Function.HasFiniteSupport (fun k : Index (coordinateCount P) =>
      MixedRecipe.compiled (A^2) (recipe4 A P ρ) (Fin.cons (n:ℤ) k)) := by
  apply compiled_nat_fibers_finiteSupport A hA hq
  · simp only [low]; omega
  · simp only [high]; omega

def totalResidue (P : Engine.Plat) (r₀ : Fin 4) (ρ : Fin (coordinateCount P) → Fin 4) :
    Index (coordinateCount P+1) := Fin.cons (r₀ : ℤ) (fun i => (ρ i : ℤ))

/-- Exact presentation-derived residue decomposition of the full Jones
evaluation. This supplies the finite sum of concrete mixed multisums used
to establish q-holonomicity of each external color residue. -/
theorem jonesSum_eq_residue_multisums [DecidableEq K] (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (r₀ : Fin 4) (n : ℕ) :
    Ore.PlatSource.jonesSum A P (4*n+r₀.val) =
      ∑ ρ : Fin (coordinateCount P) → Fin 4,
        ∑ᶠ k : Index (coordinateCount P),
          MixedRecipe.compiled (A^2) (recipe4 A P (totalResidue P r₀ ρ)) (Fin.cons (n:ℤ) k) := by
  rw [PlatCoordinateEquiv.jones_eq_source A (fun m => hq m (by omega))]
  rw [finsum_lattice_residues (coordinateCount P) 4 _
    (PlatCoordinateEquiv.jonesSource_finiteSupport A (fun m => hq m (by omega)) P _)]
  apply Finset.sum_congr rfl
  intro ρ _
  apply finsum_congr
  intro k
  rw [compiled4_eq A hA hq P (totalResidue P r₀ ρ) n k
    (by simp only [totalResidue,Fin.cons_zero]; omega)]
  simp only [totalResidue,Fin.cons_zero,Fin.tail_cons]
  congr 1
  omega

#print axioms compiled4_eq
#print axioms compiled4_finiteSupport
#print axioms jonesSum_eq_residue_multisums

end
end JonesRec.Holonomic.JonesSourceSupport

#print axioms JonesRec.Holonomic.JonesSourceSupport.compiled_nat_fibers_finiteSupport
