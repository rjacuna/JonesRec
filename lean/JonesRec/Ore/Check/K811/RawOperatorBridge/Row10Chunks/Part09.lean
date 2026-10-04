import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row10
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R10
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row10Chunks.Part09
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 108 ((row10.2.drop 108).take 12) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R10.groups.drop 108).take 12)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row10Chunks.Part09
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row10Chunks.Part09.exact_terms
