import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row09
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R9
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part00
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part01
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part02
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part03
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part04
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part05
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part06
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part07
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part08
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part09
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part10
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part11


namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row09
open JonesRec.Recon.LaurentOperatorRowBridge JonesRec.Recon.LaurentOperatorPayload
open JonesRec.Ore.ListPoly Polynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exact_terms : denseRowTerms row09 =
    shiftTerms 140 (rawTerms 957 144 Ann.A811StoredOperatorRows.R9.groups) := by
  change denseTerms 0 (((row09.2.drop 0).take 12) ++ ((row09.2.drop 12).take 12) ++ ((row09.2.drop 24).take 12) ++ ((row09.2.drop 36).take 12) ++ ((row09.2.drop 48).take 12) ++ ((row09.2.drop 60).take 12) ++ ((row09.2.drop 72).take 12) ++ ((row09.2.drop 84).take 12) ++ ((row09.2.drop 96).take 12) ++ ((row09.2.drop 108).take 12) ++ ((row09.2.drop 120).take 12) ++ ((row09.2.drop 132).take 4) ++ []) =
    shiftTerms 140 (rawTerms 957 144 (((Ann.A811StoredOperatorRows.R9.groups.drop 0).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 12).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 24).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 36).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 48).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 60).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 72).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 84).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 96).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 108).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 120).take 12) ++ ((Ann.A811StoredOperatorRows.R9.groups.drop 132).take 4) ++ []))
  simp only [denseTerms_append,rawTerms_append,shiftTerms_append]
  change (denseTerms 0 ((row09.2.drop 0).take 12)) ++ (denseTerms 12 ((row09.2.drop 12).take 12)) ++ (denseTerms 24 ((row09.2.drop 24).take 12)) ++ (denseTerms 36 ((row09.2.drop 36).take 12)) ++ (denseTerms 48 ((row09.2.drop 48).take 12)) ++ (denseTerms 60 ((row09.2.drop 60).take 12)) ++ (denseTerms 72 ((row09.2.drop 72).take 12)) ++ (denseTerms 84 ((row09.2.drop 84).take 12)) ++ (denseTerms 96 ((row09.2.drop 96).take 12)) ++ (denseTerms 108 ((row09.2.drop 108).take 12)) ++ (denseTerms 120 ((row09.2.drop 120).take 12)) ++ (denseTerms 132 ((row09.2.drop 132).take 4)) ++ [] = (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 0).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 12).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 24).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 36).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 48).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 60).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 72).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 84).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 96).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 108).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 120).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R9.groups.drop 132).take 4))) ++ []
  rw [JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part00.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part01.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part02.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part03.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part04.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part05.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part06.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part07.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part08.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part09.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part10.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row09Chunks.Part11.exact_terms]

theorem coefficient_identity {K : Type*} [Field K] (q Q : K)
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    (rowZ row09).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q =
      q^(140 : ℤ) * originalValue q Q 957 144 Ann.A811StoredOperatorRows.R9.groups :=
  eval_eq_of_terms_eq q Q hq hQ _ _ _ _ _ exact_terms

end JonesRec.Ore.Check.K811.RawOperatorBridge.Row09
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row09.exact_terms
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row09.coefficient_identity
