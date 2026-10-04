import JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Quotient
import JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Residue
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Native.PolyMod
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
def piInteger : List ℤ := [1, 8192]
def powerInteger : List ℤ := [1]
def pp : List ℕ := [1, 8192]
def pm : List ℕ := [0, 0]
def lp : List ℕ := [0]
def lm : List ℕ := [176106985940793594356323190114830978716764128205319566123584764280845564590575863024474212514956086997383093713604809195211664823417190125]
def sourceScale : ℤ := 1
def residueAScale : ℤ := 24840289476811342962383671815400040884110176273867145778224832608416815242982030181294054541258343647207803691154097171298745280705837030263108596400658898227271279616333598488804244570105575117204207987099463500014285549661056925696
def residueLScale : ℤ := 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264
def residuePScale : ℤ := 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264
def dp : ℚ := 8192
def da : ℚ := 1
def dl : ℚ := 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227264
def dr : ℚ := 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323392
abbrev orbitIndex : Fin JonesRec.Ore.Check.K811N.orbsA.length := ⟨0, by decide +kernel⟩
noncomputable def P : ℚ[X] := (polyOfList piInteger).map (Int.castRingHom ℚ)
noncomputable def A : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)
noncomputable def L : ℚ[X] := (signedNatPoly lp lm).map (Int.castRingHom ℚ)
noncomputable def R : ℚ[X] := (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)
noncomputable def F : ℚ[X] := ((polyOfList (JonesRec.Ore.Check.K811.A2 12)).comp (C (2 ^ 3 : ℤ) * X)).map (Int.castRingHom ℚ)
noncomputable def divisor : ℚ[X] := ptPoly (2 : ℚ) (canOf JonesRec.Ore.Check.K811N.orbsA orbitIndex) (aOf JonesRec.Ore.Check.K811N.orbsA orbitIndex)
noncomputable def smallResidue : ℚ[X] := C (dl⁻¹) * L
theorem point_numerator : signedNatPoly pp pm = polyOfList piInteger := by
  have h : ∀ i : Fin 2, (pp.getD i.val 0 : ℤ) - (pm.getD i.val 0 : ℤ) = piInteger.getD i.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source03Column12.Data.point_numerator
