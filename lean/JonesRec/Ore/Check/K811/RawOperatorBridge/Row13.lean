import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row13
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R13
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part00
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part01
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part02
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part03
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part04
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part05
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part06
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part07
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part08
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part09


namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row13
open JonesRec.Recon.LaurentOperatorRowBridge JonesRec.Recon.LaurentOperatorPayload
open JonesRec.Ore.ListPoly Polynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exact_terms : denseRowTerms row13 =
    shiftTerms 140 (rawTerms 957 144 Ann.A811StoredOperatorRows.R13.groups) := by
  change denseTerms 6 (((row13.2.drop 0).take 12) ++ ((row13.2.drop 12).take 12) ++ ((row13.2.drop 24).take 12) ++ ((row13.2.drop 36).take 12) ++ ((row13.2.drop 48).take 12) ++ ((row13.2.drop 60).take 12) ++ ((row13.2.drop 72).take 12) ++ ((row13.2.drop 84).take 12) ++ ((row13.2.drop 96).take 12) ++ ((row13.2.drop 108).take 1) ++ []) =
    shiftTerms 140 (rawTerms 957 144 (((Ann.A811StoredOperatorRows.R13.groups.drop 0).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 12).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 24).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 36).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 48).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 60).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 72).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 84).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 96).take 12) ++ ((Ann.A811StoredOperatorRows.R13.groups.drop 108).take 1) ++ []))
  simp only [denseTerms_append,rawTerms_append,shiftTerms_append]
  change (denseTerms 6 ((row13.2.drop 0).take 12)) ++ (denseTerms 18 ((row13.2.drop 12).take 12)) ++ (denseTerms 30 ((row13.2.drop 24).take 12)) ++ (denseTerms 42 ((row13.2.drop 36).take 12)) ++ (denseTerms 54 ((row13.2.drop 48).take 12)) ++ (denseTerms 66 ((row13.2.drop 60).take 12)) ++ (denseTerms 78 ((row13.2.drop 72).take 12)) ++ (denseTerms 90 ((row13.2.drop 84).take 12)) ++ (denseTerms 102 ((row13.2.drop 96).take 12)) ++ (denseTerms 114 ((row13.2.drop 108).take 1)) ++ [] = (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 0).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 12).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 24).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 36).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 48).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 60).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 72).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 84).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 96).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 108).take 1))) ++ []
  rw [JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part00.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part01.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part02.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part03.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part04.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part05.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part06.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part07.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part08.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part09.exact_terms]

theorem coefficient_identity {K : Type*} [Field K] (q Q : K)
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    (rowZ row13).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q =
      q^(140 : ℤ) * originalValue q Q 957 144 Ann.A811StoredOperatorRows.R13.groups :=
  eval_eq_of_terms_eq q Q hq hQ _ _ _ _ _ exact_terms

end JonesRec.Ore.Check.K811.RawOperatorBridge.Row13
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row13.exact_terms
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row13.coefficient_identity
