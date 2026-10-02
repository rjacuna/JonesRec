import JonesRec.Holonomic.DominantExponentGuard
import JonesRec.Ore.Germ

namespace JonesRec.Holonomic.DominantExponentGuardCheck
open DominantExponentGuard

/-- 2v⁴N² − v²N² + 3 has a unique leading term for every n≥0. -/
theorem example_regular {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    value v (v^n) [((4,2),2),((2,2),-1),((0,0),3)] ≠ 0 :=
  value_ne_zero v hv _ _ (by decide) n

theorem formal_example_regular (n : ℕ) :
    value (RatFunc.X : RatFunc ℚ) (RatFunc.X^n)
      [((4,2),2),((2,2),-1),((0,0),3)] ≠ 0 :=
  ratFunc_value_ne_zero _ _ (by decide) n

theorem collision_rejected : check ((2,1),1) [((2,0),-1)] = false := by decide

/-- QGeneric is insufficient: v−2 passes dominance but vanishes at generic v=2. -/
theorem two_is_qgeneric : Ore.QGeneric (2 : ℚ) := Ore.QGeneric.of_rat (by norm_num)
theorem algebraic_guard_passes : check ((1,0),1) [((0,0),-2)] = true := by decide
theorem algebraic_specialization_vanishes (n : ℕ) :
    value (2 : ℚ) (2^n) [((1,0),1),((0,0),-2)] = 0 := by norm_num [value]

end JonesRec.Holonomic.DominantExponentGuardCheck
