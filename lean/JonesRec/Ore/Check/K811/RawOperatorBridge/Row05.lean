import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row05
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R5
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part00
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part01
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part02
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part03
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part04
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part05
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part06
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part07
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part08
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part09
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part10
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part11


namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row05
open JonesRec.Recon.LaurentOperatorRowBridge JonesRec.Recon.LaurentOperatorPayload
open JonesRec.Ore.ListPoly Polynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exact_terms : denseRowTerms row05 =
    shiftTerms 140 (rawTerms 957 144 Ann.A811StoredOperatorRows.R5.groups) := by
  change denseTerms 6 (((row05.2.drop 0).take 12) ++ ((row05.2.drop 12).take 12) ++ ((row05.2.drop 24).take 12) ++ ((row05.2.drop 36).take 12) ++ ((row05.2.drop 48).take 12) ++ ((row05.2.drop 60).take 12) ++ ((row05.2.drop 72).take 12) ++ ((row05.2.drop 84).take 12) ++ ((row05.2.drop 96).take 12) ++ ((row05.2.drop 108).take 12) ++ ((row05.2.drop 120).take 12) ++ ((row05.2.drop 132).take 7) ++ []) =
    shiftTerms 140 (rawTerms 957 144 (((Ann.A811StoredOperatorRows.R5.groups.drop 0).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 12).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 24).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 36).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 48).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 60).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 72).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 84).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 96).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 108).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 120).take 12) ++ ((Ann.A811StoredOperatorRows.R5.groups.drop 132).take 7) ++ []))
  simp only [denseTerms_append,rawTerms_append,shiftTerms_append]
  change (denseTerms 6 ((row05.2.drop 0).take 12)) ++ (denseTerms 18 ((row05.2.drop 12).take 12)) ++ (denseTerms 30 ((row05.2.drop 24).take 12)) ++ (denseTerms 42 ((row05.2.drop 36).take 12)) ++ (denseTerms 54 ((row05.2.drop 48).take 12)) ++ (denseTerms 66 ((row05.2.drop 60).take 12)) ++ (denseTerms 78 ((row05.2.drop 72).take 12)) ++ (denseTerms 90 ((row05.2.drop 84).take 12)) ++ (denseTerms 102 ((row05.2.drop 96).take 12)) ++ (denseTerms 114 ((row05.2.drop 108).take 12)) ++ (denseTerms 126 ((row05.2.drop 120).take 12)) ++ (denseTerms 138 ((row05.2.drop 132).take 7)) ++ [] = (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 0).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 12).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 24).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 36).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 48).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 60).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 72).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 84).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 96).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 108).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 120).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 132).take 7))) ++ []
  rw [JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part00.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part01.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part02.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part03.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part04.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part05.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part06.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part07.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part08.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part09.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part10.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part11.exact_terms]

theorem coefficient_identity {K : Type*} [Field K] (q Q : K)
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    (rowZ row05).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q =
      q^(140 : ℤ) * originalValue q Q 957 144 Ann.A811StoredOperatorRows.R5.groups :=
  eval_eq_of_terms_eq q Q hq hQ _ _ _ _ _ exact_terms

end JonesRec.Ore.Check.K811.RawOperatorBridge.Row05
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row05.exact_terms
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row05.coefficient_identity
