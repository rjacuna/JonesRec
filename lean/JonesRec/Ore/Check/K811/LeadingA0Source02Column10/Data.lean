import JonesRec.Ore.Check.K811.LeadingA0Source02Column10.Quotient
import JonesRec.Ore.Check.K811.LeadingA0Source02Column10.Residue
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Native.PolyMod
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source02Column10.Data
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
def piInteger : List ℤ := [1, 8192]
def powerInteger : List ℤ := [1, 8192]
def pp : List ℕ := [1, 8192]
def pm : List ℕ := [0, 0]
def lp : List ℕ := [39703334721349183914077748202675980443403040799264529547025429861584222104597845180158606157138165037858046619510981660656214855532771507051071259480057393600825]
def lm : List ℕ := [0]
def sourceScale : ℤ := 8192
def residueAScale : ℤ := 580865979874134008905493163339804906301273516273200960568660882545289319203282958416081372850061074449140126480544130097833822361540978792105793195743122900696472984549789013258861878841522553464937185852481030158620214338624171909436366773573694563676580119318024965946783339380736
def residueLScale : ℤ := 762145642166990290864647761179972242614403843424065222377723867096038022172794340849684107193235344521442121855812163792833978437326241529856
def residuePScale : ℤ := 762145642166990290864647761179972242614403843424065222377723867096038022172794340849684107193235344521442121855812163792833978437326241529856
def dp : ℚ := 8192
def da : ℚ := 1
def dl : ℚ := 762145642166990290864647761179972242614403843424065222377723867096038022172794340849684107193235344521442121855812163792833978437326241529856
def dr : ℚ := 93035356709837681990313447409664580397266094167976711716030745495121828878514934185752454491361736391777602765602070775492429008462675968
abbrev orbitIndex : Fin JonesRec.Ore.Check.K811N.orbsA.length := ⟨0, by decide +kernel⟩
noncomputable def P : ℚ[X] := (polyOfList piInteger).map (Int.castRingHom ℚ)
noncomputable def A : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)
noncomputable def L : ℚ[X] := (signedNatPoly lp lm).map (Int.castRingHom ℚ)
noncomputable def R : ℚ[X] := (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)
noncomputable def F : ℚ[X] := ((polyOfList (JonesRec.Ore.Check.K811.A2 10)).comp (C (2 ^ 2 : ℤ) * X)).map (Int.castRingHom ℚ)
noncomputable def divisor : ℚ[X] := ptPoly (2 : ℚ) (canOf JonesRec.Ore.Check.K811N.orbsA orbitIndex) (aOf JonesRec.Ore.Check.K811N.orbsA orbitIndex)
noncomputable def smallResidue : ℚ[X] := C (dl⁻¹) * L
theorem point_numerator : signedNatPoly pp pm = polyOfList piInteger := by
  have h : ∀ i : Fin 2, (pp.getD i.val 0 : ℤ) - (pm.getD i.val 0 : ℤ) = piInteger.getD i.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.LeadingA0Source02Column10.Data
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source02Column10.Data.point_numerator
