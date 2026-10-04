import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row05
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R5
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part06
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 78 ((row05.2.drop 72).take 12) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R5.groups.drop 72).take 12)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part06
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row05Chunks.Part06.exact_terms
