import JonesRec.Holonomic.JonesSourceRecipe
import JonesRec.Holonomic.CyclotomicSource

/-! Full C source and its concrete mixed recipes at each doubled residue.
All Jones and inverse-kernel factors are constructed, including negative
inner-index walls, before any recurrence closure theorem is invoked. -/
namespace JonesRec.Holonomic.CyclotomicSourceRecipe
open JonesRec.Ore JonesRec.Holonomic.HabiroKernelSupport
open PlatCoordinateEquiv JonesSourceRecipe RecoupleRecipe
noncomputable section

abbrev dimension (P : Engine.Plat) := PlatGlobalSource.coordinateCount P+1

def consEquiv (r : ℕ) : (ℤ × Index r) ≃ Index (r+1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0,Fin.tail x)
  left_inv p := by simp
  right_inv x := by simp

def coordinatesEquiv (P : Engine.Plat) : CyclotomicSource.Coordinates P ≃ Index (dimension P) :=
  (Equiv.prodCongr (Equiv.refl ℤ) (PlatCoordinateEquiv.equiv P)).trans
    (consEquiv (PlatGlobalSource.coordinateCount P))

def source (P : Engine.Plat) (k : ℤ) (z : Index (dimension P)) : RatFunc ℚ :=
  weight ((RatFunc.X : RatFunc ℚ)^2) k (z 0) *
    PlatCoordinateEquiv.jonesSource (RatFunc.X : RatFunc ℚ) P (z 0).toNat (Fin.tail z)

theorem source_eq (P : Engine.Plat) (k : ℕ) (z : Index (dimension P)) :
    source P (k : ℤ) z = CyclotomicSource.positiveCompiledKnotSource P k
      ((coordinatesEquiv P).symm z) := by
  letI := CyclotomicSource.symbolic_fourth_generic
  simp [source, CyclotomicSource.positiveCompiledKnotSource,
    HabiroInverseRecipe.mixedData_compiled_eq, coordinatesEquiv, consEquiv,
    PlatCoordinateEquiv.jonesSource]

theorem source_finiteSupport (P : Engine.Plat) (k : ℕ) :
    Function.HasFiniteSupport (source P (k : ℤ)) := by
  have hf : Function.HasFiniteSupport
      (CyclotomicSource.positiveCompiledKnotSource P k) := by
    rw [CyclotomicSource.positiveCompiledKnotSource_eq]
    exact CyclotomicSource.knotSource_finiteSupport P k
  have he : source P (k : ℤ) = fun z =>
      CyclotomicSource.positiveCompiledKnotSource P k ((coordinatesEquiv P).symm z) :=
    funext (source_eq P k)
  rw [he]
  exact Function.HasFiniteSupport.fun_comp_of_injective (g := (coordinatesEquiv P).symm)
    (coordinatesEquiv P).symm.injective hf

theorem habiro_eq_source (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) (k : ℕ) :
    HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k =
      ∑ᶠ z : Index (dimension P), source P (k : ℤ) z := by
  rw [CyclotomicSource.habiro_eq_positive_compiled_source P hP]
  have he : source P (k : ℤ) = fun z =>
      CyclotomicSource.positiveCompiledKnotSource P k ((coordinatesEquiv P).symm z) :=
    funext (source_eq P k)
  rw [he]
  exact (finsum_comp_equiv (coordinatesEquiv P).symm).symm

def dropOuter (P : Engine.Plat) : Fin (dimension P) → AffineIndex (dimension P+1) :=
  fun j => projection j.succ

def residueForm (P : Engine.Plat) (j : Fin (dimension P+1))
    (ρ σ : Index (dimension P+1)) : AffineIndex (dimension P+1) :=
  residue (residue (projection j) ρ) σ

def recipe (P : Engine.Plat) (ρ σ : Index (dimension P+1)) :
    MixedRecipe.Data (RatFunc ℚ) (dimension P+1) :=
  HabiroInverseRecipe.inverseProduct ((RatFunc.X : RatFunc ℚ)^2)
    (MixedRecipe.substitute ((RatFunc.X : RatFunc ℚ)^2)
      (JonesSourceRecipe.recipe (RatFunc.X : RatFunc ℚ) P (Fin.tail ρ) (Fin.tail σ))
      (dropOuter P))
    ![residueForm P 0 ρ σ,residueForm P 1 ρ σ]

theorem bases_nonzero (P : Engine.Plat) (ρ σ : Index (dimension P+1))
    (j : Fin (dimension P+1)) : (recipe P ρ σ).bases j ≠ 0 := by
  letI := CyclotomicSource.symbolic_fourth_generic
  apply HabiroInverseRecipe.inverseProduct_bases_nonzero
  intro i
  exact MixedRecipe.substitute_bases_nonzero _ (pow_ne_zero _ RatFunc.X_ne_zero) _
    (JonesSourceRecipe.bases_nonzero _ RatFunc.X_ne_zero P _ _) _ i

theorem compiled_eq (P : Engine.Plat) (ρ σ x : Index (dimension P+1)) :
    let u := AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)
    MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) (recipe P ρ σ) x =
      source P (u 0) (Fin.tail u) := by
  letI := CyclotomicSource.symbolic_fourth_generic
  dsimp only
  rw [recipe, HabiroInverseRecipe.inverseProduct_compiled,
    MixedRecipe.substitute_compiled _ (pow_ne_zero _ RatFunc.X_ne_zero) _
      (JonesSourceRecipe.bases_nonzero _ RatFunc.X_ne_zero P _ _)]
  simp only [dropOuter, projection_eval, residueForm, residue_eval,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have htail : (fun i => x i.succ) = Fin.tail x := rfl
  rw [htail]
  let u := AffineIndex.residuePoint 2 ρ (AffineIndex.residuePoint 2 σ x)
  have hu : AffineIndex.residuePoint 2 (Fin.tail ρ)
      (AffineIndex.residuePoint 2 (Fin.tail σ) (Fin.tail x)) = Fin.tail u := by
    rfl
  have h01 : (0 : Fin (dimension P)).succ = (1 : Fin (dimension P+1)) := by
    apply Fin.ext
    simp [dimension, Fin.val_one']
  by_cases hi : 0 ≤ u 1
  · have hJ := JonesSourceRecipe.compiled_eq (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
      (fun m hm => HabiroKernel.qn_int_succ_ne_zero ((RatFunc.X : RatFunc ℚ)^2) m hm)
      P (Fin.tail ρ) (Fin.tail σ) (Fin.tail x)
      (by simpa only [hu, Fin.tail, h01] using hi)
    dsimp only at hJ
    rw [hu] at hJ
    rw [hJ]
    rfl
  · have hz := weight_negative_i ((RatFunc.X : RatFunc ℚ)^2) (u 0) (u 1) (by omega)
    change weight _ (u 0) (u 1) * _ = source P (u 0) (Fin.tail u)
    simp only [source, Fin.tail, h01, hz, zero_mul]

end
end JonesRec.Holonomic.CyclotomicSourceRecipe

#print axioms JonesRec.Holonomic.CyclotomicSourceRecipe.compiled_eq
#print axioms JonesRec.Holonomic.CyclotomicSourceRecipe.habiro_eq_source
