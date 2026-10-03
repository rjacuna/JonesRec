import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row01
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R1
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part07
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 108 ((row01.2.drop 84).take 12) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R1.groups.drop 84).take 12)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part07
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row01Chunks.Part07.exact_terms
