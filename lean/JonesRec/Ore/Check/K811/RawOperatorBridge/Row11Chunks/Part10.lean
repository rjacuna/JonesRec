import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row11
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R11
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row11Chunks.Part10
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 122 ((row11.2.drop 120).take 5) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R11.groups.drop 120).take 5)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row11Chunks.Part10
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row11Chunks.Part10.exact_terms
