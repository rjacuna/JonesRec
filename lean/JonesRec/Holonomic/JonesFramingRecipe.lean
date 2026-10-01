import JonesRec.Holonomic.MixedRecipe
import JonesRec.Holonomic.PlatGlobalSource
import JonesRec.Holonomic.RecoupleRecipe

/-! Exact framing and quantum-dimension normalization as a mixed recipe.
A doubled affine color has an even quadratic matrix, permitting the A phase
to be compiled at the factorial base A² without changing its value. -/
namespace JonesRec.Holonomic.JonesFramingRecipe
open JonesRec.QSeries FactorialRecipe
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def scaleAffine (c : ℤ) (a : AffineIndex r) : AffineIndex r :=
  ⟨c*a.constant,fun i => c*a.coeff i⟩

@[simp] theorem scaleAffine_eval (c : ℤ) (a : AffineIndex r) (x : Index r) :
    (scaleAffine c a).eval x = c*a.eval x := by
  simp only [scaleAffine, AffineIndex.eval, AffineIndex.linear, Finset.mul_sum,
    mul_add, mul_assoc]

def phase (w : ℤ) (a : AffineIndex r) : QuadraticIndex r :=
  QuadraticIndex.scale (-w) (QuadraticIndex.add (QuadraticIndex.affineProduct a a)
    (QuadraticIndex.scale 2 (QuadraticIndex.ofAffine a)))

theorem phase_eval (w : ℤ) (a : AffineIndex r) (x : Index r) :
    (phase w a).eval x = -(w*a.eval x*(a.eval x+2)) := by
  simp only [phase, QuadraticIndex.eval_scale, QuadraticIndex.eval_add_index,
    QuadraticIndex.eval_affineProduct, QuadraticIndex.eval_ofAffine]
  ring

theorem phase_even (w : ℤ) (a : AffineIndex r) (ha : ∀ i, 2 ∣ a.coeff i) :
    ∀ i j, 2 ∣ (phase w a).matrix i j := by
  intro i j
  simp only [phase, QuadraticIndex.scale, QuadraticIndex.add,
    QuadraticIndex.affineProduct, QuadraticIndex.ofAffine, mul_zero, add_zero]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (ha i) (a.coeff j)) (-w)

def factorialData (w : ℤ) (a : AffineIndex r) : FactorialRecipe.Data r :=
  ⟨scaleAffine (w+1) a,[a],[add a (constant 1)]⟩

def recipe (A : K) (w : ℤ) (a : AffineIndex r) : MixedRecipe.Data K r :=
  MixedRecipe.fromPhased A (factorialData w a) (phase w a)

theorem factorial_ratio (A : K)
    (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0) (n : ℕ) :
    factorialZ (A^2) (n : ℤ) * rf (A^2) ((n : ℤ)+1) =
      (Engine.qint A (n+1))⁻¹ := by
  have hn := PlatMixedFactors.qfac_ne_zero_all A hq n
  rw [show (n : ℤ)+1 = ((n+1 : ℕ) : ℤ) by omega]
  simp only [factorialZ, not_lt.mpr (Int.natCast_nonneg _), if_false,
    Int.toNat_natCast, PlatProperAtoms.rf_nat, qfac_succ, JonesRec.Table.engine_qint_eq']
  simp only [mul_inv_rev]
  rw [mul_left_comm, mul_inv_cancel₀ hn, mul_one]
  simp only [Nat.cast_add, Nat.cast_one]

/-- Exact normalization, with parity and every natural-index cast retained. -/
theorem compiled_framing (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (a : AffineIndex r) (ha : ∀ i, 2 ∣ a.coeff i)
    (x : Index r) (hx : 0 ≤ a.eval x) :
    MixedRecipe.compiled (A^2) (recipe A (Engine.Plat.platWrithe P) a) x =
      PlatGlobalSource.framing A P (a.eval x).toNat := by
  rw [recipe, MixedRecipe.fromPhased_value A hA _ _ (phase_even _ a ha), phase_eval]
  simp only [FactorialRecipe.value, factorialData, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, scaleAffine_eval, add_eval, constant_eval, mul_one]
  have he : a.eval x = ((a.eval x).toNat : ℤ) := (Int.toNat_of_nonneg hx).symm
  rw [he]
  simp only [Int.toNat_natCast]
  rw [mul_assoc _ (factorialZ (A^2) ((a.eval x).toNat : ℤ))
    (rf (A^2) (((a.eval x).toNat : ℤ)+1)), factorial_ratio A hq]
  unfold PlatGlobalSource.framing
  have hs : (-1 : K)^((Engine.Plat.platWrithe P+1)*((a.eval x).toNat : ℤ)) =
      if ((a.eval x).toNat : ℤ)*(Engine.Plat.platWrithe P+1) % 2 = 0 then 1 else -1 := by
    rw [mul_comm, neg_one_zpow_eq_ite]
    have hpar : Even (((a.eval x).toNat : ℤ)*(Engine.Plat.platWrithe P+1)) ↔
        ((a.eval x).toNat : ℤ)*(Engine.Plat.platWrithe P+1) % 2 = 0 := by
      rw [← Int.not_odd_iff_even, Int.not_odd_iff]
    simp only [hpar]
  rw [hs]
  split_ifs <;> simp [div_eq_mul_inv] <;> ring

/-- Nonzero compiler bases follow from A≠0, independently of the color. -/
theorem recipe_bases_nonzero (A : K) (hA : A ≠ 0) (w : ℤ)
    (a : AffineIndex r) (i : Fin r) : (recipe A w a).bases i ≠ 0 :=
  MixedRecipe.fromPhased_bases_nonzero A hA _ _ i

/-- Required evenness is automatic after doubling residue coordinates. -/
theorem compiled_residue_framing (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0) (P : Engine.Plat)
    (a : AffineIndex r) (ρ x : Index r)
    (hx : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    MixedRecipe.compiled (A^2)
      (recipe A (Engine.Plat.platWrithe P) (RecoupleRecipe.residue a ρ)) x =
      PlatGlobalSource.framing A P (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat := by
  simpa only [RecoupleRecipe.residue_eval] using
    compiled_framing A hA hq P (RecoupleRecipe.residue a ρ)
      (fun i => dvd_mul_right 2 (a.coeff i)) x
      (by simpa only [RecoupleRecipe.residue_eval] using hx)

/-- Attach the actual framing recipe to a compiled closure-source recipe.
The sole representation premise is an equality to the existing knot source;
it is not a recurrence or an annihilation premise. -/
theorem compiled_jonesSource (A : K) (hA : A ≠ 0)
    (hq : ∀ m : ℕ, qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) (a : AffineIndex r) (ha : ∀ i, 2 ∣ a.coeff i)
    (D : MixedRecipe.Data K r) (x : Index r) (z : PlatGlobalSource.Coordinates P)
    (hx : 0 ≤ a.eval x)
    (hsource : MixedRecipe.compiled (A^2) D x =
      PlatGlobalSource.source A P (a.eval x).toNat z) :
    MixedRecipe.compiled (A^2)
        (MixedRecipe.mul (recipe A (Engine.Plat.platWrithe P) a) D) x =
      PlatGlobalSource.jonesSource A P (a.eval x).toNat z := by
  rw [MixedRecipe.mul_compiled _ (pow_ne_zero _ hA),
    compiled_framing A hA hq P a ha x hx, hsource]
  rfl

end
end JonesRec.Holonomic.JonesFramingRecipe

#print axioms JonesRec.Holonomic.JonesFramingRecipe.compiled_framing
#print axioms JonesRec.Holonomic.JonesFramingRecipe.compiled_residue_framing

#print axioms JonesRec.Holonomic.JonesFramingRecipe.compiled_jonesSource
