import JonesRec.Ore.Check.K811.LeadingA0Source01Column08.Quotient
import JonesRec.Ore.Check.K811.LeadingA0Source01Column08.Residue
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.RData
import JonesRec.Ore.Check.K811N.Orbits
import JonesRec.Ore.Native.PolyMod
import JonesRec.Ore.Sys.SignedSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source01Column08.Data
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
def piInteger : List ℤ := [1, 8192]
def powerInteger : List ℤ := [1, 8192]
def pp : List ℕ := [1, 8192]
def pm : List ℕ := [0, 0]
def lp : List ℕ := [102246152318812280758423449576237272165288505935701611468940805313713762090909410388286154617994139079165344054080518015830238889871698871175375503602205773966278727869977870056358021474366978385]
def lm : List ℕ := [0]
def sourceScale : ℤ := 8192
def residueAScale : ℤ := 68873917825543002472269510784210541934319698981794759686932947265602962764966982477589938148944184693145483676127846351154339709163266644099966439530914869378638013886623963523538719586080220495625868257676226104925382741072962276839570295064151866338940735102957735914858314351130805523188963089910591498223946850985085451568910064821275657743654044564145045504
def residueLScale : ℤ := 8299031137761985917024815727382322302024892464484873799991314659381305622825816292799414097894207588576395773222601578364790302150823550615773749668227927374122363606803019047370752
def residuePScale : ℤ := 8299031137761985917024815727382322302024892464484873799991314659381305622825816292799414097894207588576395773222601578364790302150823550615773749668227927374122363606803019047370752
def dp : ℚ := 8192
def da : ℚ := 1
def dl : ℚ := 8299031137761985917024815727382322302024892464484873799991314659381305622825816292799414097894207588576395773222601578364790302150823550615773749668227927374122363606803019047370752
def dr : ℚ := 1013065324433836171511818326096474890383898005918563696288002277756507034036354527929615978746851512277392062160962106733983191180520452956027069051297354415786421338721071661056
abbrev orbitIndex : Fin JonesRec.Ore.Check.K811N.orbsA.length := ⟨0, by decide +kernel⟩
noncomputable def P : ℚ[X] := (polyOfList piInteger).map (Int.castRingHom ℚ)
noncomputable def A : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)
noncomputable def L : ℚ[X] := (signedNatPoly lp lm).map (Int.castRingHom ℚ)
noncomputable def R : ℚ[X] := (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)
noncomputable def F : ℚ[X] := ((polyOfList (JonesRec.Ore.Check.K811.A2 8)).comp (C (2 ^ 1 : ℤ) * X)).map (Int.castRingHom ℚ)
noncomputable def divisor : ℚ[X] := ptPoly (2 : ℚ) (canOf JonesRec.Ore.Check.K811N.orbsA orbitIndex) (aOf JonesRec.Ore.Check.K811N.orbsA orbitIndex)
noncomputable def smallResidue : ℚ[X] := C (dl⁻¹) * L
theorem point_numerator : signedNatPoly pp pm = polyOfList piInteger := by
  have h : ∀ i : Fin 2, (pp.getD i.val 0 : ℤ) - (pm.getD i.val 0 : ℤ) = piInteger.getD i.val 0 := by decide +kernel
  apply signedNatPoly_eq_source
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.LeadingA0Source01Column08.Data
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source01Column08.Data.point_numerator
