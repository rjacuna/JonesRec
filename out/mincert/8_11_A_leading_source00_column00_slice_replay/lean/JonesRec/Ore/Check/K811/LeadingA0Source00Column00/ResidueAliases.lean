import JonesRec.Ore.Check.K811.LeadingA0Source00Column00.Quotient
import JonesRec.Ore.Check.K811.LeadingA0Source00Column00.Residue
import JonesRec.Ore.Sys.SignedScaledSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueAliases
open Polynomial JonesRec.Ore.Native
def lp : List ℕ := [37938452430652929167016041109868529930096388847991345186150517550856563116062450531616592136879403124387239396264210901530495584893276834196838727575]
def lm : List ℕ := [0]
def quotient_aliasScalar : ℤ := 121689679549848296476284539719833956128172746808983983951831652023347365468864269429292576963439508278182027446718540810569381644337220853815156314657613612239712834757924740882197032736054344801343165356558510233936904806426545855737390911634598080775602523511373106777607060088046178460822014203870855117130108554646318067801134685013852825258691387386426550771312213642678910868232892059330844780618615710006156570567711150890287104
theorem quotient_alias : signedNatPoly Residue.ap Residue.am =
    C quotient_aliasScalar * signedNatPoly Quotient.fp Quotient.fm := by
  have h : ∀ i : Fin 137, (Residue.ap.getD i.val 0 : ℤ) - (Residue.am.getD i.val 0 : ℤ) =
      quotient_aliasScalar * ((Quotient.fp.getD i.val 0 : ℤ) - (Quotient.fm.getD i.val 0 : ℤ)) := by decide +kernel
  apply signedNatPoly_eq_scaled_signed
  intro i hi
  exact h ⟨i, by change i < 137 at hi; exact hi⟩
def residue_aliasScalar : ℤ := 11031304526203974597457456414861827591216226218170224705794538792432397774848431640257320003887617175667569787102671861633294128382337464639166223001902133228245297232354359845986844033174623155170927185464197384241152
theorem residue_alias : signedNatPoly Residue.cp Residue.cm =
    C residue_aliasScalar * signedNatPoly lp lm := by
  have h : ∀ i : Fin 1, (Residue.cp.getD i.val 0 : ℤ) - (Residue.cm.getD i.val 0 : ℤ) =
      residue_aliasScalar * ((lp.getD i.val 0 : ℤ) - (lm.getD i.val 0 : ℤ)) := by decide +kernel
  apply signedNatPoly_eq_scaled_signed
  intro i hi
  exact h ⟨i, by change i < 1 at hi; exact hi⟩
def point_aliasScalar : ℤ := 11031304526203974597457456414861827591216226218170224705794538792432397774848431640257320003887617175667569787102671861633294128382337464639166223001902133228245297232354359845986844033174623155170927185464197384241152
theorem point_alias : signedNatPoly Residue.ep Residue.em =
    C point_aliasScalar * signedNatPoly Quotient.ep Quotient.em := by
  have h : ∀ i : Fin 2, (Residue.ep.getD i.val 0 : ℤ) - (Residue.em.getD i.val 0 : ℤ) =
      point_aliasScalar * ((Quotient.ep.getD i.val 0 : ℤ) - (Quotient.em.getD i.val 0 : ℤ)) := by decide +kernel
  apply signedNatPoly_eq_scaled_signed
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueAliases
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueAliases.quotient_alias
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueAliases.residue_alias
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueAliases.point_alias
