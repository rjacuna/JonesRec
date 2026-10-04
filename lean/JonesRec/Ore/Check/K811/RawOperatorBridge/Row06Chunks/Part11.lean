import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row06
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R6
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row06Chunks.Part11
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 135 ((row06.2.drop 132).take 10) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R6.groups.drop 132).take 10)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row06Chunks.Part11
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row06Chunks.Part11.exact_terms
