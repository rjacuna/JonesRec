import JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Quotient
import JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Residue
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Native.PolyMod
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
def piInteger : List ℤ := [1, 8192]
def powerInteger : List ℤ := [1]
def pp : List ℕ := [1, 8192]
def pm : List ℕ := [0, 0]
def lp : List ℕ := [721157322214969324262121677393304020974337227200956678943664861290934329406628026150737190441528445506642035572946783373395634125]
def lm : List ℕ := [0]
def sourceScale : ℤ := 1
def residueAScale : ℤ := 1516130949512411069481425281701662651618052751090524034315480505884815383482789928057498446121725076123523174508917063677901933636830873429144811792032403456254350562520361235888930942999607856274670897650113739014543795755679744
def residueLScale : ℤ := 1231312693637327475383720003129487931408741852202045208373384168882678805359287831606695820465153613775207124697088
def residuePScale : ℤ := 1231312693637327475383720003129487931408741852202045208373384168882678805359287831606695820465153613775207124697088
def dp : ℚ := 8192
def da : ℚ := 1
def dl : ℚ := 1231312693637327475383720003129487931408741852202045208373384168882678805359287831606695820465153613775207124697088
def dr : ℚ := 150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994043838464
abbrev orbitIndex : Fin JonesRec.Ore.Check.K811N.orbsA.length := ⟨0, by decide +kernel⟩
noncomputable def P : ℚ[X] := (polyOfList piInteger).map (Int.castRingHom ℚ)
noncomputable def A : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)
noncomputable def L : ℚ[X] := (signedNatPoly lp lm).map (Int.castRingHom ℚ)
noncomputable def R : ℚ[X] := (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)
noncomputable def F : ℚ[X] := ((polyOfList (JonesRec.Ore.Check.K811.A2 13)).comp (C (2 ^ 3 : ℤ) * X)).map (Int.castRingHom ℚ)
noncomputable def divisor : ℚ[X] := ptPoly (2 : ℚ) (canOf JonesRec.Ore.Check.K811N.orbsA orbitIndex) (aOf JonesRec.Ore.Check.K811N.orbsA orbitIndex)
noncomputable def smallResidue : ℚ[X] := C (dl⁻¹) * L
theorem point_numerator : signedNatPoly pp pm = polyOfList piInteger := by
  have h : ∀ i : Fin 2, (pp.getD i.val 0 : ℤ) - (pm.getD i.val 0 : ℤ) = piInteger.getD i.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source03Column13.Data.point_numerator
