import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row13
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R13
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part03
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 42 ((row13.2.drop 36).take 12) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R13.groups.drop 36).take 12)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part03
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row13Chunks.Part03.exact_terms
