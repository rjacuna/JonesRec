import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row02
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R2
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row02Chunks.Part10
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 138 ((row02.2.drop 120).take 5) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R2.groups.drop 120).take 5)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row02Chunks.Part10
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row02Chunks.Part10.exact_terms
