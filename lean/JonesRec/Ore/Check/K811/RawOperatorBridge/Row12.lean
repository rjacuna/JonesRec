import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row12
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R12
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part00
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part01
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part02
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part03
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part04
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part05
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part06
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part07
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part08
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part09


namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row12
open JonesRec.Recon.LaurentOperatorRowBridge JonesRec.Recon.LaurentOperatorPayload
open JonesRec.Ore.ListPoly Polynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exact_terms : denseRowTerms row12 =
    shiftTerms 140 (rawTerms 957 144 Ann.A811StoredOperatorRows.R12.groups) := by
  change denseTerms 4 (((row12.2.drop 0).take 12) ++ ((row12.2.drop 12).take 12) ++ ((row12.2.drop 24).take 12) ++ ((row12.2.drop 36).take 12) ++ ((row12.2.drop 48).take 12) ++ ((row12.2.drop 60).take 12) ++ ((row12.2.drop 72).take 12) ++ ((row12.2.drop 84).take 12) ++ ((row12.2.drop 96).take 12) ++ ((row12.2.drop 108).take 9) ++ []) =
    shiftTerms 140 (rawTerms 957 144 (((Ann.A811StoredOperatorRows.R12.groups.drop 0).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 12).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 24).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 36).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 48).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 60).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 72).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 84).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 96).take 12) ++ ((Ann.A811StoredOperatorRows.R12.groups.drop 108).take 9) ++ []))
  simp only [denseTerms_append,rawTerms_append,shiftTerms_append]
  change (denseTerms 4 ((row12.2.drop 0).take 12)) ++ (denseTerms 16 ((row12.2.drop 12).take 12)) ++ (denseTerms 28 ((row12.2.drop 24).take 12)) ++ (denseTerms 40 ((row12.2.drop 36).take 12)) ++ (denseTerms 52 ((row12.2.drop 48).take 12)) ++ (denseTerms 64 ((row12.2.drop 60).take 12)) ++ (denseTerms 76 ((row12.2.drop 72).take 12)) ++ (denseTerms 88 ((row12.2.drop 84).take 12)) ++ (denseTerms 100 ((row12.2.drop 96).take 12)) ++ (denseTerms 112 ((row12.2.drop 108).take 9)) ++ [] = (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 0).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 12).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 24).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 36).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 48).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 60).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 72).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 84).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 96).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R12.groups.drop 108).take 9))) ++ []
  rw [JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part00.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part01.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part02.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part03.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part04.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part05.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part06.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part07.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part08.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row12Chunks.Part09.exact_terms]

theorem coefficient_identity {K : Type*} [Field K] (q Q : K)
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    (rowZ row12).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q =
      q^(140 : ℤ) * originalValue q Q 957 144 Ann.A811StoredOperatorRows.R12.groups :=
  eval_eq_of_terms_eq q Q hq hQ _ _ _ _ _ exact_terms

end JonesRec.Ore.Check.K811.RawOperatorBridge.Row12
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row12.exact_terms
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row12.coefficient_identity
