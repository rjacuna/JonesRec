import JonesRec.Ore.Check.K811.LeadingA0Source04Column12.Quotient
import JonesRec.Ore.Check.K811.LeadingA0Source04Column12.Residue
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Native.PolyMod
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source04Column12.Data
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
def piInteger : List ℤ := [1, 8192]
def powerInteger : List ℤ := [1]
def pp : List ℕ := [1, 8192]
def pm : List ℕ := [0, 0]
def lp : List ℕ := [0]
def lm : List ℕ := [3696199121108393264188768528962868225334086169426726383832513827888278534805893170136419361730929296550765773888492335875]
def sourceScale : ℤ := 1
def residueAScale : ℤ := 259344723055062059907025491480697571938277889515152306249728583105665800713306759149981690559193987143012367913206299323899696942213235956742929677132122730441323862712594345230336
def residueLScale : ℤ := 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344
def residuePScale : ℤ := 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344
def dp : ℚ := 8192
def da : ℚ := 1
def dl : ℚ := 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344
def dr : ℚ := 62165404551223330269422781018352605012557018849668464680057997111644937126566671941632
abbrev orbitIndex : Fin JonesRec.Ore.Check.K811N.orbsA.length := ⟨0, by decide +kernel⟩
noncomputable def P : ℚ[X] := (polyOfList piInteger).map (Int.castRingHom ℚ)
noncomputable def A : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)
noncomputable def L : ℚ[X] := (signedNatPoly lp lm).map (Int.castRingHom ℚ)
noncomputable def R : ℚ[X] := (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)
noncomputable def F : ℚ[X] := ((polyOfList (JonesRec.Ore.Check.K811.A2 12)).comp (C (2 ^ 4 : ℤ) * X)).map (Int.castRingHom ℚ)
noncomputable def divisor : ℚ[X] := ptPoly (2 : ℚ) (canOf JonesRec.Ore.Check.K811N.orbsA orbitIndex) (aOf JonesRec.Ore.Check.K811N.orbsA orbitIndex)
noncomputable def smallResidue : ℚ[X] := C (dl⁻¹) * L
theorem point_numerator : signedNatPoly pp pm = polyOfList piInteger := by
  have h : ∀ i : Fin 2, (pp.getD i.val 0 : ℤ) - (pm.getD i.val 0 : ℤ) = piInteger.getD i.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.LeadingA0Source04Column12.Data
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source04Column12.Data.point_numerator
