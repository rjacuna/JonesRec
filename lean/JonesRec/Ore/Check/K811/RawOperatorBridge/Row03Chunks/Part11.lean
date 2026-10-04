import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row03
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R3
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row03Chunks.Part11
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 144 ((row03.2.drop 132).take 1) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R3.groups.drop 132).take 1)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row03Chunks.Part11
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row03Chunks.Part11.exact_terms
