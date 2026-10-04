import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row06
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R6
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row06Chunks.Part04
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 51 ((row06.2.drop 48).take 12) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R6.groups.drop 48).take 12)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row06Chunks.Part04
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row06Chunks.Part04.exact_terms
