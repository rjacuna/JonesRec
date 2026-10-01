import JonesRec.Holonomic.PlatGlobalSource
import JonesRec.Holonomic.PlatHabiro
import JonesRec.Holonomic.HabiroKernelSupport
import JonesRec.Holonomic.HabiroInverseRecipe

/-! The cyclotomic knot sequence as one fixed-dimensional finite lattice sum.
The Jones summation coordinates are retained and one inverse-transform
coordinate is added. Neither recurrence existence nor guessed annihilation
is assumed in these source and support identities. -/
namespace JonesRec.Holonomic.CyclotomicSource
open JonesRec.Ore JonesRec.Ore.HabiroInverse
open HabiroKernel HabiroKernelSupport
noncomputable section
variable {K α : Type*} [Field K]

/-- Lift an arbitrary finite-slice source through the inverse Habiro kernel. -/
def source (v : K) (s : ℕ → α → K) (k : ℕ) (z : ℤ × α) : K :=
  weight v (k : ℤ) z.1 * s z.1.toNat z.2

/-- The inverse kernel restricts its new coordinate to 0,...,k. This proves
joint support despite the Jones support depending on that coordinate. -/
theorem source_finiteSupport (v : K) (s : ℕ → α → K)
    (hs : ∀ n, Function.HasFiniteSupport (s n)) (k : ℕ) :
    Function.HasFiniteSupport (source v s k) := by
  classical
  have hf := PlatGlobalSource.guarded_joint_finiteSupport
    (fun i : ℤ => i ∈ Set.Icc 0 (k : ℤ)) (Set.finite_Icc 0 (k : ℤ))
    (fun i z => weight v (k : ℤ) i * s i.toNat z)
    (fun i _ => (hs i.toNat).mul_right _)
  convert hf using 1
  funext z
  by_cases hi : z.1 ∈ Set.Icc 0 (k : ℤ)
  · simp [source, hi]
  · have hz : weight v (k : ℤ) z.1 = 0 := by
      by_contra hn
      exact hi (weight_support v (k : ℤ) hn)
    simp [source, hi, hz]

/-- Flatten the inverse transform and the original finite-slice presentation.
This is the concrete summation input for the cyclotomic closure theorem. -/
theorem coefficients_eq_source (v : K) [QGeneric (v^2)]
    (s : ℕ → α → K) (hs : ∀ n, Function.HasFiniteSupport (s n)) (k : ℕ) :
    coefficients (node (v^2)) (fun n => ∑ᶠ z, s n z) k =
      ∑ᶠ z : ℤ × α, source v s k z := by
  rw [inverse_source_finsum, finsum_curry _ (source_finiteSupport v s hs k)]
  apply finsum_congr
  intro i
  exact mul_finsum (s i.toNat) (weight v (k : ℤ) i)

/-- The inverse transform is injective; no recurrence hypothesis is involved. -/
theorem coefficients_injective (q : K) [QGeneric q] :
    Function.Injective (coefficients (node q) : (ℕ → K) → ℕ → K) := by
  intro F G h
  funext n
  rw [forward_inverse q F n, forward_inverse q G n, h]

theorem symbolic_fourth_generic :
    QGeneric (((RatFunc.X : RatFunc ℚ)^2)^2) := by
  constructor
  · exact pow_ne_zero _ (pow_ne_zero _ RatFunc.X_ne_zero)
  · intro n hn he
    apply QGeneric.pow_ne_one (q := (RatFunc.X : RatFunc ℚ)) (4*n) (by omega)
    simpa only [← pow_mul] using he

theorem symbolic_qn_nonzero (m : ℕ) :
    QSeries.qn ((RatFunc.X : RatFunc ℚ)^2) (m+1) ≠ 0 := by
  letI := symbolic_fourth_generic
  exact qn_nat_ne_zero _ (m+1) (by omega)

abbrev Coordinates (P : Engine.Plat) := ℤ × PlatGlobalSource.Coordinates P

/-- Exact full cyclotomic source for the repository's symbolic parameter. -/
def knotSource (P : Engine.Plat) (k : ℕ) : Coordinates P → RatFunc ℚ :=
  source PlatHabiro.v (PlatGlobalSource.jonesSource (RatFunc.X : RatFunc ℚ) P) k

theorem knotSource_finiteSupport (P : Engine.Plat) (k : ℕ) :
    Function.HasFiniteSupport (knotSource P k) := by
  apply source_finiteSupport
  intro n
  exact PlatGlobalSource.jonesSource_finiteSupport _ symbolic_qn_nonzero P n

/-- All-index C of an arbitrary plat knot equals this jointly finite-support
source. Its integer coordinate type depends on P only, not on k. -/
theorem habiro_eq_source (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) (k : ℕ) :
    HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k =
      ∑ᶠ z : Coordinates P, knotSource P k z := by
  classical
  rw [PlatHabiro.coefficients_eq P hP]
  have he : PlatSymbolic.jones P =
      fun n => ∑ᶠ z, PlatGlobalSource.jonesSource (RatFunc.X : RatFunc ℚ) P n z := by
    funext n
    rw [← PlatGlobalSource.jones_eq_source _ symbolic_qn_nonzero,
      PlatSymbolic.source_eq P hP]
  rw [he]
  exact coefficients_eq_source PlatHabiro.v _
    (fun n => PlatGlobalSource.jonesSource_finiteSupport _ symbolic_qn_nonzero P n) k

/-- Full C source with its inverse kernel supplied to the mixed compiler. -/
def compiledKnotSource (P : Engine.Plat) (k : ℕ) (z : Coordinates P) : RatFunc ℚ :=
  HabiroInverseRecipe.compiledSource PlatHabiro.v ![(k : ℤ), z.1] *
    PlatGlobalSource.jonesSource (RatFunc.X : RatFunc ℚ) P z.1.toNat z.2

theorem compiledKnotSource_eq (P : Engine.Plat) (k : ℕ) :
    compiledKnotSource P k = knotSource P k := by
  funext z
  simp only [compiledKnotSource, HabiroInverseRecipe.compiledSource_eq_weight,
    Matrix.cons_val_zero, Matrix.cons_val_one, knotSource, source]

theorem compiledKnotSource_finiteSupport (P : Engine.Plat) (k : ℕ) :
    Function.HasFiniteSupport (compiledKnotSource P k) := by
  rw [compiledKnotSource_eq]
  exact knotSource_finiteSupport P k

theorem habiro_eq_compiled_source (P : Engine.Plat)
    (hP : Engine.Plat.IsPlatKnot P) (k : ℕ) :
    HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k =
      ∑ᶠ z : Coordinates P, compiledKnotSource P k z := by
  rw [compiledKnotSource_eq]
  exact habiro_eq_source P hP k

/-- The same compiled kernel at A², matching the Jones factorial base.
The Habiro nodes use A⁻⁴, but inversion symmetry avoids a base mismatch. -/
def positiveCompiledKnotSource (P : Engine.Plat) (k : ℕ) (z : Coordinates P) : RatFunc ℚ :=
  MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2)
      (HabiroInverseRecipe.mixedData ((RatFunc.X : RatFunc ℚ)^2)) ![(k : ℤ),z.1] *
    PlatGlobalSource.jonesSource (RatFunc.X : RatFunc ℚ) P z.1.toNat z.2

theorem positiveCompiledKnotSource_eq (P : Engine.Plat) (k : ℕ) :
    positiveCompiledKnotSource P k = knotSource P k := by
  letI := symbolic_fourth_generic
  funext z
  have hv : PlatHabiro.v = ((RatFunc.X : RatFunc ℚ)^2)⁻¹ := by
    simp only [PlatHabiro.v, zpow_neg]
    rfl
  simp only [positiveCompiledKnotSource, HabiroInverseRecipe.mixedData_compiled_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, knotSource, source, hv,
    HabiroInverseRecipe.weight_inv]

theorem habiro_eq_positive_compiled_source (P : Engine.Plat)
    (hP : Engine.Plat.IsPlatKnot P) (k : ℕ) :
    HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k =
      ∑ᶠ z : Coordinates P, positiveCompiledKnotSource P k z := by
  rw [positiveCompiledKnotSource_eq]
  exact habiro_eq_source P hP k

end
end JonesRec.Holonomic.CyclotomicSource

#print axioms JonesRec.Holonomic.CyclotomicSource.source_finiteSupport
#print axioms JonesRec.Holonomic.CyclotomicSource.habiro_eq_source
#print axioms JonesRec.Holonomic.CyclotomicSource.coefficients_injective

#print axioms JonesRec.Holonomic.CyclotomicSource.habiro_eq_compiled_source

#print axioms JonesRec.Holonomic.CyclotomicSource.habiro_eq_positive_compiled_source
