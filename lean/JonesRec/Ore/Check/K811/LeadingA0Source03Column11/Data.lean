import JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Quotient
import JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Residue
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Native.PolyMod
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Data
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
def piInteger : List ℤ := [1, 8192]
def powerInteger : List ℤ := [1]
def pp : List ℕ := [1, 8192]
def pm : List ℕ := [0, 0]
def lp : List ℕ := [6837680066279642161256408294196396996380086380252584873556246600537914795045977451909336670895468132988233437318183735132735811146795580753125]
def lm : List ℕ := [0]
def sourceScale : ℤ := 1
def residueAScale : ℤ := 397444631628981487398138749046400654145762820381874332451597321734669043887712482900704872660133498355324859058465554740779924491293392484209737542410542371636340473861337575820867913121689201875267327793591416000228568794576910811136
def residueLScale : ℤ := 630432099142311667396464641602297820881275828327447146687172694467931548343955369782628260078158650252906047844909056
def residuePScale : ℤ := 630432099142311667396464641602297820881275828327447146687172694467931548343955369782628260078158650252906047844909056
def dp : ℚ := 8192
def da : ℚ := 1
def dl : ℚ := 630432099142311667396464641602297820881275828327447146687172694467931548343955369782628260078158650252906047844909056
def dr : ℚ := 76957043352332967211482500195592995713046365762627825523336510555167425334955489475418488779072100860950445293568
abbrev orbitIndex : Fin JonesRec.Ore.Check.K811N.orbsA.length := ⟨0, by decide +kernel⟩
noncomputable def P : ℚ[X] := (polyOfList piInteger).map (Int.castRingHom ℚ)
noncomputable def A : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)
noncomputable def L : ℚ[X] := (signedNatPoly lp lm).map (Int.castRingHom ℚ)
noncomputable def R : ℚ[X] := (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)
noncomputable def F : ℚ[X] := ((polyOfList (JonesRec.Ore.Check.K811.A2 11)).comp (C (2 ^ 3 : ℤ) * X)).map (Int.castRingHom ℚ)
noncomputable def divisor : ℚ[X] := ptPoly (2 : ℚ) (canOf JonesRec.Ore.Check.K811N.orbsA orbitIndex) (aOf JonesRec.Ore.Check.K811N.orbsA orbitIndex)
noncomputable def smallResidue : ℚ[X] := C (dl⁻¹) * L
theorem point_numerator : signedNatPoly pp pm = polyOfList piInteger := by
  have h : ∀ i : Fin 2, (pp.getD i.val 0 : ℤ) - (pm.getD i.val 0 : ℤ) = piInteger.getD i.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Data
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source03Column11.Data.point_numerator
