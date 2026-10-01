import JonesRec.Holonomic.PlatInternalRecipe
import JonesRec.Holonomic.PlatCoordinateEquiv
import JonesRec.Holonomic.JonesFramingRecipe

namespace JonesRec.Holonomic.JonesSourceRecipe
open Engine.Plat PlatGlobalSource PlatCoordinateEquiv FactorialRecipe RecoupleRecipe PlatInternalRecipe
noncomputable section
variable {K : Type*} [Field K]

def projection {r : ℕ} (i : Fin r) : AffineIndex r :=
  ⟨0,fun j => if i=j then 1 else 0⟩

@[simp] theorem projection_eval {r : ℕ} (i : Fin r) (x : Index r) :
    (projection i).eval x = x i := by
  simp [projection,AffineIndex.eval,AffineIndex.linear]

def color (P : Engine.Plat) : AffineIndex (coordinateCount P+1) := projection 0
def form (P : Engine.Plat) (s : Slot P) : AffineIndex (coordinateCount P+1) :=
  projection (slot P s).succ
def blocks (P : Engine.Plat) (j : Fin (wordSize P)) : BlockIndices (coordinateCount P+1) :=
  ⟨form P (.first j),form P (.second j),form P (.third j)⟩

def closure (A : K) (P : Engine.Plat) (ρ σ : Index (coordinateCount P+1)) :=
  closureRecipe A P (color P) (fun j => form P (.path j))
    (fun j => form P (.history j)) (fun j => form P (.top j))
    (fun j => form P (.bot j)) (blocks P) ρ σ

def recipe (A : K) (P : Engine.Plat) (ρ σ : Index (coordinateCount P+1)) :
    MixedRecipe.Data K (coordinateCount P+1) :=
  MixedRecipe.mul (JonesFramingRecipe.recipe A (platWrithe P)
    (residue (residue (color P) ρ) σ)) (closure A P ρ σ)

theorem bases_nonzero (A : K) (hA : A ≠ 0) (P : Engine.Plat)
    (ρ σ : Index (coordinateCount P+1)) (i : Fin (coordinateCount P+1)) :
    (recipe A P ρ σ).bases i ≠ 0 := by
  apply MixedRecipe.mul_bases_nonzero
  · intro j
    exact JonesFramingRecipe.recipe_bases_nonzero A hA _ _ j
  · intro j
    exact closureRecipe_bases_nonzero A hA _ _ _ _ _ _ _ _ _ j

theorem coordinates_eq (P : Engine.Plat) (x : Index (coordinateCount P+1)) :
    ((fun j => (form P (.path j)).eval x),
      (fun j => (form P (.history j)).eval x),
      (fun j => (form P (.top j)).eval x),
      (fun j => (form P (.bot j)).eval x),
      (fun j => ((blocks P j).channel.eval x,(blocks P j).left.eval x,
        (blocks P j).right.eval x))) =
      (equiv P).symm (Fin.tail x) := by
  apply Prod.ext
  · funext j
    simpa [form,projection_eval,Fin.tail,lookup] using
      (lookup_flat P (Fin.tail x) (.path j)).symm
  · apply Prod.ext
    · funext j
      simpa [form,projection_eval,Fin.tail,lookup] using
        (lookup_flat P (Fin.tail x) (.history j)).symm
    · apply Prod.ext
      · funext j
        simpa [form,projection_eval,Fin.tail,lookup] using
          (lookup_flat P (Fin.tail x) (.top j)).symm
      · apply Prod.ext
        · funext j
          simpa [form,projection_eval,Fin.tail,lookup] using
            (lookup_flat P (Fin.tail x) (.bot j)).symm
        · funext j
          apply Prod.ext
          · simpa [blocks,form,projection_eval,Fin.tail,lookup] using
              (lookup_flat P (Fin.tail x) (.first j)).symm
          · apply Prod.ext
            · simpa [blocks,form,projection_eval,Fin.tail,lookup] using
                (lookup_flat P (Fin.tail x) (.second j)).symm
            · simpa [blocks,form,projection_eval,Fin.tail,lookup] using
                (lookup_flat P (Fin.tail x) (.third j)).symm

/-- Actual whole normalized Jones source as a concrete mixed recipe, on
every residue class. Only the external color is required nonnegative. -/
theorem compiled_eq (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (ρ σ x : Index (coordinateCount P+1))
    (hn : 0 ≤ (AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)) 0) :
    let u := AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)
    MixedRecipe.compiled (A^2) (recipe A P ρ σ) x =
      PlatCoordinateEquiv.jonesSource A P (u 0).toNat (Fin.tail u) := by
  dsimp only
  rw [recipe,MixedRecipe.mul_compiled (A^2) (pow_ne_zero 2 hA)]
  have hf := JonesFramingRecipe.compiled_framing A hA
    (fun m => hq m (by omega)) P (residue (residue (color P) ρ) σ)
    (fun i => dvd_mul_right 2 ((residue (color P) ρ).coeff i)) x
    (by simpa only [residue_eval,color,projection_eval] using hn)
  have hcolor (v : Index (coordinateCount P+1)) : (color P).eval v = v 0 := projection_eval 0 v
  simp only [residue_eval,hcolor] at hf
  rw [hf]
  have hs := closureRecipe_compiled A hA hq P (color P)
    (fun j => form P (.path j)) (fun j => form P (.history j))
    (fun j => form P (.top j)) (fun j => form P (.bot j)) (blocks P) ρ σ x
    (by simpa only [color,projection_eval] using hn)
  simp only [hcolor,coordinates_eq] at hs
  rw [closure,hs]
  rfl

end
end JonesRec.Holonomic.JonesSourceRecipe

#print axioms JonesRec.Holonomic.JonesSourceRecipe.compiled_eq
