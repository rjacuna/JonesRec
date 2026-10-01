import JonesRec.Holonomic.CyclotomicSourceRecipe
import JonesRec.Holonomic.MixedRecipeRecurrence
import JonesRec.Holonomic.LatticeResidue

/-! All-index q-holonomicity of the actual cyclotomic sequence of every plat
knot. The whole source recipe, all finite supports and the inverse transform
are constructed. No recurrence or guessed annihilation is a premise. -/
set_option maxHeartbeats 1200000

namespace JonesRec.Holonomic.CyclotomicHolonomicity
open JonesRec.Ore PolynomialOreAction CyclotomicSourceRecipe
noncomputable section

def low {r : ℕ} (ρ : Index r) : Index r := fun i => ρ i % 2
def high {r : ℕ} (ρ : Index r) : Index r := fun i => ρ i / 2

theorem binary_residue {r : ℕ} (ρ x : Index r) :
    AffineIndex.residuePoint 2 (low ρ) (AffineIndex.residuePoint 2 (high ρ) x) =
      AffineIndex.residuePoint 4 ρ x := by
  funext i
  simp only [AffineIndex.residuePoint,low,high]
  omega

def recipe4 (P : Engine.Plat) (ρ : Index (dimension P+1)) :=
  CyclotomicSourceRecipe.recipe P (low ρ) (high ρ)

theorem compiled4_eq (P : Engine.Plat) (ρ : Index (dimension P+1)) (n : ℤ)
    (k : Index (dimension P)) :
    MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) (recipe4 P ρ) (Fin.cons n k) =
      CyclotomicSourceRecipe.source P (ρ 0+4*n)
        (AffineIndex.residuePoint 4 (Fin.tail ρ) k) := by
  rw [recipe4, CyclotomicSourceRecipe.compiled_eq]
  rw [binary_residue]
  simp only [AffineIndex.residuePoint,Fin.cons_zero]
  rfl

def representative (P : Engine.Plat) (ρ : Fin 4) (σ : Fin (dimension P) → Fin 4) :
    Index (dimension P+1) := Fin.cons (ρ.val : ℤ) (fun i => (σ i).val)

def family (P : Engine.Plat) (ρ : Fin 4) (σ : Fin (dimension P) → Fin 4) :=
  recipe4 P (representative P ρ σ)

theorem family_bases_nonzero (P : Engine.Plat) (ρ : Fin 4)
    (σ : Fin (dimension P) → Fin 4) (i : Fin (dimension P+1)) :
    (family P ρ σ).bases i ≠ 0 := CyclotomicSourceRecipe.bases_nonzero P _ _ i

theorem residue_injective {r : ℕ} (ρ : Index r) :
    Function.Injective (AffineIndex.residuePoint 4 ρ) := by
  intro a b he
  funext i
  have h := congrFun he i
  simp only [AffineIndex.residuePoint] at h
  omega

theorem family_finiteSupport (P : Engine.Plat) (ρ : Fin 4)
    (σ : Fin (dimension P) → Fin 4) (n : ℕ) :
    Function.HasFiniteSupport (fun k : Index (dimension P) =>
      MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) (family P ρ σ) (Fin.cons (n:ℤ) k)) := by
  have hf := CyclotomicSourceRecipe.source_finiteSupport P (4*n+ρ.val)
  have hh := Function.HasFiniteSupport.fun_comp_of_injective
    (g := AffineIndex.residuePoint 4 (fun i => ((σ i).val : ℤ)))
    (residue_injective _) hf
  have he : (fun k : Index (dimension P) =>
      MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) (family P ρ σ) (Fin.cons (n:ℤ) k)) =
      fun k => CyclotomicSourceRecipe.source P ((4*n+ρ.val : ℕ) : ℤ)
        (AffineIndex.residuePoint 4 (fun i => ((σ i).val : ℤ)) k) := by
    funext k
    rw [family, compiled4_eq]
    simp only [representative,Fin.cons_zero,Fin.tail,Fin.cons_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    ring
  rw [he]
  exact hh

theorem family_sum (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) (ρ : Fin 4) (n : ℕ) :
    HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P (4*n+ρ.val) =
      ∑ σ : Fin (dimension P) → Fin 4, ∑ᶠ k : Index (dimension P),
        MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) (family P ρ σ) (Fin.cons (n:ℤ) k) := by
  classical
  rw [CyclotomicSourceRecipe.habiro_eq_source P hP,
    finsum_lattice_residues (dimension P) 4 _ (CyclotomicSourceRecipe.source_finiteSupport P _)]
  apply Finset.sum_congr rfl
  intro σ _
  apply finsum_congr
  intro k
  rw [family, compiled4_eq]
  simp only [representative,Fin.cons_zero,Fin.tail,Fin.cons_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

/-- The actual C sequence of any plat knot has a nonzero recurrence for
QF(k)=q^kF(k), with the repository parameter q=A⁻⁴. -/
theorem hasRecurrence (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) :
    HasRecurrence ((RatFunc.X : RatFunc ℚ)^(-4 : ℤ))
      (zpow_ne_zero _ RatFunc.X_ne_zero)
      (HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P) := by
  let v : RatFunc ℚ := (RatFunc.X : RatFunc ℚ)^2
  let q : RatFunc ℚ := (RatFunc.X : RatFunc ℚ)^(-4 : ℤ)
  letI := CyclotomicSource.symbolic_fourth_generic
  have hv : v ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hq : q ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  have hd : v-v⁻¹ ≠ 0 := HabiroKernel.quantum_unit_ne_zero v
  have hquantum : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0 :=
    HabiroKernel.qn_int_succ_ne_zero v
  have hbase : (v^8)⁻¹ = q^4 := by
    dsimp only [v,q]
    change (((RatFunc.X : RatFunc ℚ)^2)^8)⁻¹ = (((RatFunc.X : RatFunc ℚ)^4)⁻¹)^4
    rw [inv_pow, ← pow_mul, ← pow_mul]
  exact MixedRecipe.hasRecurrence_of_residue_recipes v q hv hq hd hquantum
    8 4 (by omega) (by omega) hbase (family P) (family_bases_nonzero P)
    (family_finiteSupport P) _ (family_sum P hP)

end
end JonesRec.Holonomic.CyclotomicHolonomicity

#print axioms JonesRec.Holonomic.CyclotomicHolonomicity.hasRecurrence
