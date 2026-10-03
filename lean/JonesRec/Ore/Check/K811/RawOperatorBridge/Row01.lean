import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row01
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R1
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part00
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part01
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part02
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part03
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part04
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part05
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part06
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part07
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part08
import JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part09


namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row01
open JonesRec.Recon.LaurentOperatorRowBridge JonesRec.Recon.LaurentOperatorPayload
open JonesRec.Ore.ListPoly Polynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exact_terms : denseRowTerms row01 =
    shiftTerms 140 (rawTerms 957 144 Ann.A811StoredOperatorRows.R1.groups) := by
  change denseTerms 24 (((row01.2.drop 0).take 12) ++ ((row01.2.drop 12).take 12) ++ ((row01.2.drop 24).take 12) ++ ((row01.2.drop 36).take 12) ++ ((row01.2.drop 48).take 12) ++ ((row01.2.drop 60).take 12) ++ ((row01.2.drop 72).take 12) ++ ((row01.2.drop 84).take 12) ++ ((row01.2.drop 96).take 12) ++ ((row01.2.drop 108).take 9) ++ []) =
    shiftTerms 140 (rawTerms 957 144 (((Ann.A811StoredOperatorRows.R1.groups.drop 0).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 12).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 24).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 36).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 48).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 60).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 72).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 84).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 96).take 12) ++ ((Ann.A811StoredOperatorRows.R1.groups.drop 108).take 9) ++ []))
  simp only [denseTerms_append,rawTerms_append,shiftTerms_append]
  change (denseTerms 24 ((row01.2.drop 0).take 12)) ++ (denseTerms 36 ((row01.2.drop 12).take 12)) ++ (denseTerms 48 ((row01.2.drop 24).take 12)) ++ (denseTerms 60 ((row01.2.drop 36).take 12)) ++ (denseTerms 72 ((row01.2.drop 48).take 12)) ++ (denseTerms 84 ((row01.2.drop 60).take 12)) ++ (denseTerms 96 ((row01.2.drop 72).take 12)) ++ (denseTerms 108 ((row01.2.drop 84).take 12)) ++ (denseTerms 120 ((row01.2.drop 96).take 12)) ++ (denseTerms 132 ((row01.2.drop 108).take 9)) ++ [] = (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 0).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 12).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 24).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 36).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 48).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 60).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 72).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 84).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 96).take 12))) ++ (shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 108).take 9))) ++ []
  rw [JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part00.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part01.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part02.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part03.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part04.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part05.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part06.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part07.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part08.exact_terms, JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part09.exact_terms]

theorem coefficient_identity {K : Type*} [Field K] (q Q : K)
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    (rowZ row01).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q =
      q^(140 : ℤ) * originalValue q Q 957 144 Ann.A811StoredOperatorRows.R1.groups :=
  eval_eq_of_terms_eq q Q hq hQ _ _ _ _ _ exact_terms

end JonesRec.Ore.Check.K811.RawOperatorBridge.Row01
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row01.exact_terms
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row01.coefficient_identity
