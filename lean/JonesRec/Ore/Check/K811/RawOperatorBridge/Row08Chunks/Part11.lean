import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row08
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R8
namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row08Chunks.Part11
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms 132 ((row08.2.drop 132).take 7) =
    shiftTerms 140 (rawTerms 957 144 ((Ann.A811StoredOperatorRows.R8.groups.drop 132).take 7)) := by decide +kernel
end JonesRec.Ore.Check.K811.RawOperatorBridge.Row08Chunks.Part11
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row08Chunks.Part11.exact_terms
