import JonesRec.Holonomic.PlatSymbolic
import JonesRec.Holonomic.HabiroKernel

/-! The proper factorial inverse weights applied to the existing symbolic
plat invariant. This is a source identity, not a holonomicity assertion. -/
namespace JonesRec.Holonomic.PlatHabiro
open JonesRec.Ore JonesRec.Ore.HabiroInverse
open JonesRec.Holonomic
open scoped Classical
noncomputable section

def v : RatFunc ℚ := RatFunc.X ^ (-2 : ℤ)

theorem v_sq : v ^ 2 = (RatFunc.X : RatFunc ℚ) ^ (-4 : ℤ) := by
  change ((RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ)) ^ 2 = _
  rw [← zpow_natCast, ← zpow_mul]
  rfl

instance : QGeneric (v ^ 2) := by
  rw [v_sq]
  exact PlatSymbolic.habiro_parameter_generic

theorem coefficients_eq (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) (k : ℕ) :
    HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k =
      coefficients (node (v ^ 2)) (PlatSymbolic.jones P) k := by
  have he : PlatSource.jonesSum (RatFunc.X : RatFunc ℚ) P = PlatSymbolic.jones P :=
    funext (PlatSymbolic.source_eq P hP)
  simp only [HabiroSource.habiroFromPlat, HabiroSource.fromPlat, he, v_sq]

/-- The exact factorial-weight presentation for C of an arbitrary plat knot. -/
theorem proper_inverse_source (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) (k : ℕ) :
    HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k =
      ∑ i ∈ Finset.range (k + 1),
        HabiroKernel.inverseWeight v k i * PlatSymbolic.jones P i := by
  rw [coefficients_eq P hP]
  exact HabiroKernel.inverse_source_proper v (PlatSymbolic.jones P) k

/-- In the repository's zero-based color convention, the forward kernel is
evaluated at q^(n+1), and its product runs over nodes q^(j+1)+q^(-j-1). -/
theorem forward_source (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) (n : ℕ) :
    PlatSymbolic.jones P n = ∑ k ∈ Finset.range (n + 1),
      HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k *
        HabiroTerm.term (v ^ 2) ((v ^ 2) ^ (n + 1)) k := by
  simp_rw [coefficients_eq P hP]
  exact HabiroKernel.forward_inverse (v ^ 2) (PlatSymbolic.jones P) n

end
end JonesRec.Holonomic.PlatHabiro

#print axioms JonesRec.Holonomic.PlatHabiro.proper_inverse_source
