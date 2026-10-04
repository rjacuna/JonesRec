import JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Quotient
import JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Residue
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Native.PolyMod
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Data
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
def piInteger : List ℤ := [1, 8192]
def powerInteger : List ℤ := [1, 8192]
def pp : List ℕ := [1, 8192]
def pm : List ℕ := [0, 0]
def lp : List ℕ := [118459965733910133784985396761312665613404426881883441704264241211138265375018257560016415172057170005698345027841875]
def lm : List ℕ := [0]
def sourceScale : ℤ := 8192
def residueAScale : ℤ := 64836180763765514976756372870174392984569472378788076562432145776416450178326689787495422639798496785753091978301574830974924235553308989185732419283030682610330965678148586307584
def residueLScale : ℤ := 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924672
def residuePScale : ℤ := 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924672
def dp : ℚ := 8192
def da : ℚ := 1
def dl : ℚ := 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924672
def dr : ℚ := 31082702275611665134711390509176302506278509424834232340028998555822468563283335970816
abbrev orbitIndex : Fin JonesRec.Ore.Check.K811N.orbsA.length := ⟨0, by decide +kernel⟩
noncomputable def P : ℚ[X] := (polyOfList piInteger).map (Int.castRingHom ℚ)
noncomputable def A : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)
noncomputable def L : ℚ[X] := (signedNatPoly lp lm).map (Int.castRingHom ℚ)
noncomputable def R : ℚ[X] := (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)
noncomputable def F : ℚ[X] := ((polyOfList (JonesRec.Ore.Check.K811.A2 2)).comp (C (2 ^ 4 : ℤ) * X)).map (Int.castRingHom ℚ)
noncomputable def divisor : ℚ[X] := ptPoly (2 : ℚ) (canOf JonesRec.Ore.Check.K811N.orbsA orbitIndex) (aOf JonesRec.Ore.Check.K811N.orbsA orbitIndex)
noncomputable def smallResidue : ℚ[X] := C (dl⁻¹) * L
theorem point_numerator : signedNatPoly pp pm = polyOfList piInteger := by
  have h : ∀ i : Fin 2, (pp.getD i.val 0 : ℤ) - (pm.getD i.val 0 : ℤ) = piInteger.getD i.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Data
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source04Column02.Data.point_numerator
