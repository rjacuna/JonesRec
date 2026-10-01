import JonesRec.Ore.PlatSource
import JonesRec.Ore.HabiroSource

/-! The general plat source at a symbolic parameter. All color-dependent
genericity conditions are discharged using the existing q-integer theorem.
This identifies the source for a future holonomicity proof; it does not
assert that summation preserves holonomicity. -/
namespace JonesRec.Holonomic.PlatSymbolic
open JonesRec.Engine.Plat
open scoped Classical

theorem valid_letters (P : Engine.Plat) (hP : IsPlat P) :
    ∀ l ∈ P.word, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ 2 * P.b := by
  intro l hl
  have hb := hP.1
  have h := hP.2.1 l hl
  omega

theorem generic_all_colors (b n : ℕ) :
    EngineGenericP (RatFunc.X : RatFunc ℚ) b n := by
  intro k hk _
  exact Recon.Specialise.qint_X_ne k hk

/-- The coordinate used by the Habiro transform is generic as well. -/
theorem habiro_parameter_generic :
    Ore.QGeneric ((RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ)) := by
  constructor
  · exact zpow_ne_zero _ RatFunc.X_ne_zero
  · intro n hn he
    have h : ((RatFunc.X : RatFunc ℚ) ^ (4 * n))⁻¹ = 1 := by
      simpa only [zpow_neg, zpow_ofNat, inv_pow, ← pow_mul] using he
    exact Ore.QGeneric.pow_ne_one (q := (RatFunc.X : RatFunc ℚ))
      (4 * n) (by omega) (inv_eq_one.mp h)

noncomputable def jones (P : Engine.Plat) (n : ℕ) : RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (Recon.jonesPolyP P n)

/-- No genericity or independently supplied word-validity premise remains. -/
theorem source_eq (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ) :
    Ore.PlatSource.jonesSum (RatFunc.X : RatFunc ℚ) P n = jones P n := by
  exact Ore.PlatSource.source_eq_jones _ P hP (valid_letters P hP.1) n
    RatFunc.X_ne_zero (generic_all_colors P.b n)

/-- The exact inverse source at q=A^-4, with all symbolic genericity proved. -/
theorem habiro_source_eq (P : Engine.Plat) (hP : IsPlatKnot P) (k : ℕ) :
    Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k =
      ∑ i ∈ Finset.range (k + 1), jones P i /
        ∏ j ∈ (Finset.range (k + 1)).erase i,
          (Ore.HabiroInverse.node ((RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ)) i -
            Ore.HabiroInverse.node ((RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ)) j) := by
  letI := habiro_parameter_generic
  exact Ore.HabiroSource.fromPlat_eq _ _ P hP (valid_letters P hP.1) k
    RatFunc.X_ne_zero (fun i _ => generic_all_colors P.b i)

end JonesRec.Holonomic.PlatSymbolic

#print axioms JonesRec.Holonomic.PlatSymbolic.source_eq
#print axioms JonesRec.Holonomic.PlatSymbolic.habiro_source_eq
