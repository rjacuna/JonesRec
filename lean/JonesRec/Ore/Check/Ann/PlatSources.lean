import JonesRec.Ore.PlatSource
namespace JonesRec.Ore.Check.PlatSources
open JonesRec.Engine JonesRec.Engine.Plat JonesRec.Ore.PlatSource
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def p52 : Engine.Plat := ⟨2, [2,2,-1,-1,2], [(1,2),(3,4)], [(1,2),(3,4)]⟩
def p811 : Engine.Plat := ⟨2, [2,2,-1,2,2,-1,-1,2], [(1,2),(3,4)], [(1,2),(3,4)]⟩

def p89 : Engine.Plat := ⟨2, [2,2,2,-1,2,-1,-1,2], [(1,2),(3,4)], [(1,2),(3,4)]⟩
def p813 : Engine.Plat := ⟨2, [2,2,-1,2,-1,2,2,2], [(1,2),(3,4)], [(1,2),(3,4)]⟩

theorem p52_knot : IsPlatKnot p52 := by decide
theorem p811_knot : IsPlatKnot p811 := by decide

theorem p89_knot : IsPlatKnot p89 := by decide
theorem p813_knot : IsPlatKnot p813 := by decide

theorem p89_source {K : Type*} [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0)
    (n : ℕ) (hq : EngineGenericP A 2 n) :
    jonesSum A p89 n = LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA)
      (JonesRec.Recon.jonesPolyP p89 n) :=
  source_eq_jones A p89 p89_knot (by decide) n hA hq

theorem p813_source {K : Type*} [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0)
    (n : ℕ) (hq : EngineGenericP A 2 n) :
    jonesSum A p813 n = LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA)
      (JonesRec.Recon.jonesPolyP p813 n) :=
  source_eq_jones A p813 p813_knot (by decide) n hA hq

theorem p52_source {K : Type*} [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0)
    (n : ℕ) (hq : EngineGenericP A 2 n) :
    jonesSum A p52 n = LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA)
      (JonesRec.Recon.jonesPolyP p52 n) :=
  source_eq_jones A p52 p52_knot (by decide) n hA hq

#print axioms p52_source
theorem p811_source {K : Type*} [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0)
    (n : ℕ) (hq : EngineGenericP A 2 n) :
    jonesSum A p811 n = LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA)
      (JonesRec.Recon.jonesPolyP p811 n) :=
  source_eq_jones A p811 p811_knot (by decide) n hA hq

#print axioms p811_source
#print axioms p89_source
#print axioms p813_source
end JonesRec.Ore.Check.PlatSources
