import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row10
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R10
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row10Chunks.Part08
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 96 ((row10.2.drop 96).take 12) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R10.groups.drop 96).take 12)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row10Chunks.Part08
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row10Chunks.Part08.exact_terms
