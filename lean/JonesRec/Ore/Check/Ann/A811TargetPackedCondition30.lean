import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L0
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L1
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L2
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B45
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L52
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L53
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L54
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B105
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L110
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L111
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B156
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L159
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L160
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B192
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L198
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L199
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B227
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L232
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L233
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B262
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L268
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L269
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B297
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L302
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L303
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B332
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L336
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L337
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B367
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L370
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L371
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B402
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L405
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L406
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B437
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L439
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L440
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B464
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L473
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L474
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B499
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L507
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L508
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B534
import JonesRec.Recon.SuppliedPolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Scalar target condition 30, using the exact signed coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
This certifies one cleared symbolic scalar condition, not source-reduction
provenance, denominator regularity, full-state matching or Jones AnnAll. -/
namespace JonesRec.Ore.Check.Ann.A811TargetPackedCondition30
open Recon.PolynomialCircuit Recon.SuppliedPolynomialCircuit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def unsignedPolynomials : Fin 92 → Polynomial ℕ := ![A811TargetLeaves.L0.polynomialPositive,A811TargetLeaves.L0.polynomialNegative,A811TargetLeaves.L1.polynomialPositive,A811TargetLeaves.L1.polynomialNegative,A811TargetLeaves.L2.polynomialPositive,A811TargetLeaves.L2.polynomialNegative,A811TargetLeaves.L48.polynomialPositive,A811TargetLeaves.L48.polynomialNegative,A811TargetLeaves.L49.polynomialPositive,A811TargetLeaves.L49.polynomialNegative,A811TargetLeaves.L52.polynomialPositive,A811TargetLeaves.L52.polynomialNegative,A811TargetLeaves.L53.polynomialPositive,A811TargetLeaves.L53.polynomialNegative,A811TargetLeaves.L54.polynomialPositive,A811TargetLeaves.L54.polynomialNegative,A811TargetLeaves.L108.polynomialPositive,A811TargetLeaves.L108.polynomialNegative,A811TargetLeaves.L110.polynomialPositive,A811TargetLeaves.L110.polynomialNegative,A811TargetLeaves.L111.polynomialPositive,A811TargetLeaves.L111.polynomialNegative,A811TargetLeaves.L156.polynomialPositive,A811TargetLeaves.L156.polynomialNegative,A811TargetLeaves.L157.polynomialPositive,A811TargetLeaves.L157.polynomialNegative,A811TargetLeaves.L159.polynomialPositive,A811TargetLeaves.L159.polynomialNegative,A811TargetLeaves.L160.polynomialPositive,A811TargetLeaves.L160.polynomialNegative,A811TargetLeaves.L195.polynomialPositive,A811TargetLeaves.L195.polynomialNegative,A811TargetLeaves.L198.polynomialPositive,A811TargetLeaves.L198.polynomialNegative,A811TargetLeaves.L199.polynomialPositive,A811TargetLeaves.L199.polynomialNegative,A811TargetLeaves.L230.polynomialPositive,A811TargetLeaves.L230.polynomialNegative,A811TargetLeaves.L232.polynomialPositive,A811TargetLeaves.L232.polynomialNegative,A811TargetLeaves.L233.polynomialPositive,A811TargetLeaves.L233.polynomialNegative,A811TargetLeaves.L266.polynomialPositive,A811TargetLeaves.L266.polynomialNegative,A811TargetLeaves.L268.polynomialPositive,A811TargetLeaves.L268.polynomialNegative,A811TargetLeaves.L269.polynomialPositive,A811TargetLeaves.L269.polynomialNegative,A811TargetLeaves.L300.polynomialPositive,A811TargetLeaves.L300.polynomialNegative,A811TargetLeaves.L302.polynomialPositive,A811TargetLeaves.L302.polynomialNegative,A811TargetLeaves.L303.polynomialPositive,A811TargetLeaves.L303.polynomialNegative,A811TargetLeaves.L334.polynomialPositive,A811TargetLeaves.L334.polynomialNegative,A811TargetLeaves.L336.polynomialPositive,A811TargetLeaves.L336.polynomialNegative,A811TargetLeaves.L337.polynomialPositive,A811TargetLeaves.L337.polynomialNegative,A811TargetLeaves.L368.polynomialPositive,A811TargetLeaves.L368.polynomialNegative,A811TargetLeaves.L370.polynomialPositive,A811TargetLeaves.L370.polynomialNegative,A811TargetLeaves.L371.polynomialPositive,A811TargetLeaves.L371.polynomialNegative,A811TargetLeaves.L403.polynomialPositive,A811TargetLeaves.L403.polynomialNegative,A811TargetLeaves.L405.polynomialPositive,A811TargetLeaves.L405.polynomialNegative,A811TargetLeaves.L406.polynomialPositive,A811TargetLeaves.L406.polynomialNegative,A811TargetLeaves.L437.polynomialPositive,A811TargetLeaves.L437.polynomialNegative,A811TargetLeaves.L439.polynomialPositive,A811TargetLeaves.L439.polynomialNegative,A811TargetLeaves.L440.polynomialPositive,A811TargetLeaves.L440.polynomialNegative,A811TargetLeaves.L471.polynomialPositive,A811TargetLeaves.L471.polynomialNegative,A811TargetLeaves.L473.polynomialPositive,A811TargetLeaves.L473.polynomialNegative,A811TargetLeaves.L474.polynomialPositive,A811TargetLeaves.L474.polynomialNegative,A811TargetLeaves.L505.polynomialPositive,A811TargetLeaves.L505.polynomialNegative,A811TargetLeaves.L507.polynomialPositive,A811TargetLeaves.L507.polynomialNegative,A811TargetLeaves.L508.polynomialPositive,A811TargetLeaves.L508.polynomialNegative,A811TargetLeaves.L539.polynomialPositive,A811TargetLeaves.L539.polynomialNegative]
noncomputable def packedValues : Fin 92 → ℕ := ![A811TargetPackedLeaves.L0.packedPositive,A811TargetPackedLeaves.L0.packedNegative,A811TargetPackedLeaves.L1.packedPositive,A811TargetPackedLeaves.L1.packedNegative,A811TargetPackedLeaves.L2.packedPositive,A811TargetPackedLeaves.L2.packedNegative,A811TargetPackedLeaves.L48.packedPositive,A811TargetPackedLeaves.L48.packedNegative,A811TargetPackedLeaves.L49.packedPositive,A811TargetPackedLeaves.L49.packedNegative,A811TargetPackedLeaves.L52.packedPositive,A811TargetPackedLeaves.L52.packedNegative,A811TargetPackedLeaves.L53.packedPositive,A811TargetPackedLeaves.L53.packedNegative,A811TargetPackedLeaves.L54.packedPositive,A811TargetPackedLeaves.L54.packedNegative,A811TargetPackedLeaves.L108.packedPositive,A811TargetPackedLeaves.L108.packedNegative,A811TargetPackedLeaves.L110.packedPositive,A811TargetPackedLeaves.L110.packedNegative,A811TargetPackedLeaves.L111.packedPositive,A811TargetPackedLeaves.L111.packedNegative,A811TargetPackedLeaves.L156.packedPositive,A811TargetPackedLeaves.L156.packedNegative,A811TargetPackedLeaves.L157.packedPositive,A811TargetPackedLeaves.L157.packedNegative,A811TargetPackedLeaves.L159.packedPositive,A811TargetPackedLeaves.L159.packedNegative,A811TargetPackedLeaves.L160.packedPositive,A811TargetPackedLeaves.L160.packedNegative,A811TargetPackedLeaves.L195.packedPositive,A811TargetPackedLeaves.L195.packedNegative,A811TargetPackedLeaves.L198.packedPositive,A811TargetPackedLeaves.L198.packedNegative,A811TargetPackedLeaves.L199.packedPositive,A811TargetPackedLeaves.L199.packedNegative,A811TargetPackedLeaves.L230.packedPositive,A811TargetPackedLeaves.L230.packedNegative,A811TargetPackedLeaves.L232.packedPositive,A811TargetPackedLeaves.L232.packedNegative,A811TargetPackedLeaves.L233.packedPositive,A811TargetPackedLeaves.L233.packedNegative,A811TargetPackedLeaves.L266.packedPositive,A811TargetPackedLeaves.L266.packedNegative,A811TargetPackedLeaves.L268.packedPositive,A811TargetPackedLeaves.L268.packedNegative,A811TargetPackedLeaves.L269.packedPositive,A811TargetPackedLeaves.L269.packedNegative,A811TargetPackedLeaves.L300.packedPositive,A811TargetPackedLeaves.L300.packedNegative,A811TargetPackedLeaves.L302.packedPositive,A811TargetPackedLeaves.L302.packedNegative,A811TargetPackedLeaves.L303.packedPositive,A811TargetPackedLeaves.L303.packedNegative,A811TargetPackedLeaves.L334.packedPositive,A811TargetPackedLeaves.L334.packedNegative,A811TargetPackedLeaves.L336.packedPositive,A811TargetPackedLeaves.L336.packedNegative,A811TargetPackedLeaves.L337.packedPositive,A811TargetPackedLeaves.L337.packedNegative,A811TargetPackedLeaves.L368.packedPositive,A811TargetPackedLeaves.L368.packedNegative,A811TargetPackedLeaves.L370.packedPositive,A811TargetPackedLeaves.L370.packedNegative,A811TargetPackedLeaves.L371.packedPositive,A811TargetPackedLeaves.L371.packedNegative,A811TargetPackedLeaves.L403.packedPositive,A811TargetPackedLeaves.L403.packedNegative,A811TargetPackedLeaves.L405.packedPositive,A811TargetPackedLeaves.L405.packedNegative,A811TargetPackedLeaves.L406.packedPositive,A811TargetPackedLeaves.L406.packedNegative,A811TargetPackedLeaves.L437.packedPositive,A811TargetPackedLeaves.L437.packedNegative,A811TargetPackedLeaves.L439.packedPositive,A811TargetPackedLeaves.L439.packedNegative,A811TargetPackedLeaves.L440.packedPositive,A811TargetPackedLeaves.L440.packedNegative,A811TargetPackedLeaves.L471.packedPositive,A811TargetPackedLeaves.L471.packedNegative,A811TargetPackedLeaves.L473.packedPositive,A811TargetPackedLeaves.L473.packedNegative,A811TargetPackedLeaves.L474.packedPositive,A811TargetPackedLeaves.L474.packedNegative,A811TargetPackedLeaves.L505.packedPositive,A811TargetPackedLeaves.L505.packedNegative,A811TargetPackedLeaves.L507.packedPositive,A811TargetPackedLeaves.L507.packedNegative,A811TargetPackedLeaves.L508.packedPositive,A811TargetPackedLeaves.L508.packedNegative,A811TargetPackedLeaves.L539.packedPositive,A811TargetPackedLeaves.L539.packedNegative]
def masses : Fin 92 → ℕ := ![2210378005665743781884,2210378005665743781884,1,0,4096,4096,3,3,2,2,249745844524560627065660,249745844524560627065660,1,1,2048,2048,2,2,9293064011396412503717526,9293064011396412503717526,2048,2048,182,182,2,2,171241555570843447790952179,171241555570843447790952179,2048,2048,3786,3786,1491428906064758973886230580,1491428906064758973886230580,2048,2048,101705,101705,5331060356139515994973786715,5331060356139515994973786715,2048,2048,3546032,3546032,5845633078544389022159308612,5845633078544389022159308612,2048,2048,143363860,143363860,5845633078544389022159308612,5845633078544389022159308612,2048,2048,6286953268,6286953268,5331060356139515994973786715,5331060356139515994973786715,2048,2048,290073445978,290073445978,1491428906064758973886230580,1491428906064758973886230580,2048,2048,13895723537216,13895723537216,171241555570843447790952179,171241555570843447790952179,2048,2048,684546809910314,684546809910314,9293064011396412503717526,9293064011396412503717526,2048,2048,34457703134921596,34457703134921596,249745844524560627065660,249745844524560627065660,2048,2048,1764275550176863336,1764275550176863336,2210378005665743781884,2210378005665743781884,2048,2048,91595416929829727443,91595416929829727443]
def signedGroups : Fin 46 → List (ℕ × List (ℕ × ℤ)) := ![A811TargetLeaves.L0.groups,A811TargetLeaves.L1.groups,A811TargetLeaves.L2.groups,A811TargetLeaves.L48.groups,A811TargetLeaves.L49.groups,A811TargetLeaves.L52.groups,A811TargetLeaves.L53.groups,A811TargetLeaves.L54.groups,A811TargetLeaves.L108.groups,A811TargetLeaves.L110.groups,A811TargetLeaves.L111.groups,A811TargetLeaves.L156.groups,A811TargetLeaves.L157.groups,A811TargetLeaves.L159.groups,A811TargetLeaves.L160.groups,A811TargetLeaves.L195.groups,A811TargetLeaves.L198.groups,A811TargetLeaves.L199.groups,A811TargetLeaves.L230.groups,A811TargetLeaves.L232.groups,A811TargetLeaves.L233.groups,A811TargetLeaves.L266.groups,A811TargetLeaves.L268.groups,A811TargetLeaves.L269.groups,A811TargetLeaves.L300.groups,A811TargetLeaves.L302.groups,A811TargetLeaves.L303.groups,A811TargetLeaves.L334.groups,A811TargetLeaves.L336.groups,A811TargetLeaves.L337.groups,A811TargetLeaves.L368.groups,A811TargetLeaves.L370.groups,A811TargetLeaves.L371.groups,A811TargetLeaves.L403.groups,A811TargetLeaves.L405.groups,A811TargetLeaves.L406.groups,A811TargetLeaves.L437.groups,A811TargetLeaves.L439.groups,A811TargetLeaves.L440.groups,A811TargetLeaves.L471.groups,A811TargetLeaves.L473.groups,A811TargetLeaves.L474.groups,A811TargetLeaves.L505.groups,A811TargetLeaves.L507.groups,A811TargetLeaves.L508.groups,A811TargetLeaves.L539.groups]
def degreeBoxes : Fin 46 → Fin 2 → ℕ := ![![926,108],![0,0],![373,66],![4,2],![5,5],![944,116],![1,1],![360,58],![6,7],![968,124],![339,50],![21,10],![6,7],![1000,132],![310,42],![46,18],![1020,135],![280,36],![79,26],![1041,138],![245,30],![120,34],![1064,141],![205,24],![169,42],![1068,141],![181,21],![226,50],![1048,138],![155,18],![291,58],![1024,135],![126,15],![364,66],![996,132],![94,12],![445,74],![910,124],![92,12],![534,82],![814,116],![91,12],![631,90],![710,108],![90,12],![736,98]]
def expandedCircuit : Expr 92 := (.add (.add (.add (.mul (.mul (.add (.var 0) (.mul (.int (-1)) (.var 1))) (.add (.var 2) (.mul (.int (-1)) (.var 3)))) (.mul (.add (.var 4) (.mul (.int (-1)) (.var 5))) (.mul (.add (.var 6) (.mul (.int (-1)) (.var 7))) (.add (.var 8) (.mul (.int (-1)) (.var 9)))))) (.add (.mul (.mul (.add (.var 10) (.mul (.int (-1)) (.var 11))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 14) (.mul (.int (-1)) (.var 15))) (.mul (.add (.var 6) (.mul (.int (-1)) (.var 7))) (.add (.var 16) (.mul (.int (-1)) (.var 17)))))) (.mul (.mul (.add (.var 18) (.mul (.int (-1)) (.var 19))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 20) (.mul (.int (-1)) (.var 21))) (.mul (.add (.var 22) (.mul (.int (-1)) (.var 23))) (.add (.var 24) (.mul (.int (-1)) (.var 25)))))))) (.add (.add (.mul (.mul (.add (.var 26) (.mul (.int (-1)) (.var 27))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 28) (.mul (.int (-1)) (.var 29))) (.mul (.add (.var 30) (.mul (.int (-1)) (.var 31))) (.add (.var 24) (.mul (.int (-1)) (.var 25)))))) (.mul (.mul (.add (.var 32) (.mul (.int (-1)) (.var 33))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 34) (.mul (.int (-1)) (.var 35))) (.mul (.add (.var 36) (.mul (.int (-1)) (.var 37))) (.add (.var 16) (.mul (.int (-1)) (.var 17))))))) (.add (.mul (.mul (.add (.var 38) (.mul (.int (-1)) (.var 39))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 40) (.mul (.int (-1)) (.var 41))) (.mul (.add (.var 42) (.mul (.int (-1)) (.var 43))) (.add (.var 24) (.mul (.int (-1)) (.var 25)))))) (.mul (.mul (.add (.var 44) (.mul (.int (-1)) (.var 45))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 46) (.mul (.int (-1)) (.var 47))) (.mul (.add (.var 48) (.mul (.int (-1)) (.var 49))) (.add (.var 24) (.mul (.int (-1)) (.var 25))))))))) (.add (.add (.mul (.mul (.add (.var 50) (.mul (.int (-1)) (.var 51))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 52) (.mul (.int (-1)) (.var 53))) (.mul (.add (.var 54) (.mul (.int (-1)) (.var 55))) (.add (.var 16) (.mul (.int (-1)) (.var 17)))))) (.add (.mul (.mul (.add (.var 56) (.mul (.int (-1)) (.var 57))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 58) (.mul (.int (-1)) (.var 59))) (.mul (.add (.var 60) (.mul (.int (-1)) (.var 61))) (.add (.var 24) (.mul (.int (-1)) (.var 25)))))) (.mul (.mul (.add (.var 62) (.mul (.int (-1)) (.var 63))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 64) (.mul (.int (-1)) (.var 65))) (.mul (.add (.var 66) (.mul (.int (-1)) (.var 67))) (.add (.var 16) (.mul (.int (-1)) (.var 17)))))))) (.add (.add (.mul (.mul (.add (.var 68) (.mul (.int (-1)) (.var 69))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 70) (.mul (.int (-1)) (.var 71))) (.mul (.add (.var 72) (.mul (.int (-1)) (.var 73))) (.add (.var 24) (.mul (.int (-1)) (.var 25)))))) (.mul (.mul (.add (.var 74) (.mul (.int (-1)) (.var 75))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 76) (.mul (.int (-1)) (.var 77))) (.mul (.add (.var 78) (.mul (.int (-1)) (.var 79))) (.add (.var 24) (.mul (.int (-1)) (.var 25))))))) (.add (.mul (.mul (.add (.var 80) (.mul (.int (-1)) (.var 81))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 82) (.mul (.int (-1)) (.var 83))) (.mul (.add (.var 84) (.mul (.int (-1)) (.var 85))) (.add (.var 16) (.mul (.int (-1)) (.var 17)))))) (.mul (.mul (.add (.var 86) (.mul (.int (-1)) (.var 87))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 88) (.mul (.int (-1)) (.var 89))) (.mul (.add (.var 90) (.mul (.int (-1)) (.var 91))) (.add (.var 16) (.mul (.int (-1)) (.var 17))))))))))
def signedCircuit : Expr 46 := (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.add (.mul (.mul (.var 5) (.var 6)) (.mul (.var 7) (.mul (.var 3) (.var 8)))) (.mul (.mul (.var 9) (.var 6)) (.mul (.var 10) (.mul (.var 11) (.var 12)))))) (.add (.add (.mul (.mul (.var 13) (.var 6)) (.mul (.var 14) (.mul (.var 15) (.var 12)))) (.mul (.mul (.var 16) (.var 6)) (.mul (.var 17) (.mul (.var 18) (.var 8))))) (.add (.mul (.mul (.var 19) (.var 6)) (.mul (.var 20) (.mul (.var 21) (.var 12)))) (.mul (.mul (.var 22) (.var 6)) (.mul (.var 23) (.mul (.var 24) (.var 12))))))) (.add (.add (.mul (.mul (.var 25) (.var 6)) (.mul (.var 26) (.mul (.var 27) (.var 8)))) (.add (.mul (.mul (.var 28) (.var 6)) (.mul (.var 29) (.mul (.var 30) (.var 12)))) (.mul (.mul (.var 31) (.var 6)) (.mul (.var 32) (.mul (.var 33) (.var 8)))))) (.add (.add (.mul (.mul (.var 34) (.var 6)) (.mul (.var 35) (.mul (.var 36) (.var 12)))) (.mul (.mul (.var 37) (.var 6)) (.mul (.var 38) (.mul (.var 39) (.var 12))))) (.add (.mul (.mul (.var 40) (.var 6)) (.mul (.var 41) (.mul (.var 42) (.var 8)))) (.mul (.mul (.var 43) (.var 6)) (.mul (.var 44) (.mul (.var 45) (.var 8))))))))

theorem packed_bindings : ∀ j, packedValues j = (unsignedPolynomials j).eval (2^166) := by
  intro j
  fin_cases j
  · exact A811TargetPackedLeaves.L0.packedPositive_binding
  · exact A811TargetPackedLeaves.L0.packedNegative_binding
  · exact A811TargetPackedLeaves.L1.packedPositive_binding
  · exact A811TargetPackedLeaves.L1.packedNegative_binding
  · exact A811TargetPackedLeaves.L2.packedPositive_binding
  · exact A811TargetPackedLeaves.L2.packedNegative_binding
  · exact A811TargetPackedLeaves.L48.packedPositive_binding
  · exact A811TargetPackedLeaves.L48.packedNegative_binding
  · exact A811TargetPackedLeaves.L49.packedPositive_binding
  · exact A811TargetPackedLeaves.L49.packedNegative_binding
  · exact A811TargetPackedLeaves.L52.packedPositive_binding
  · exact A811TargetPackedLeaves.L52.packedNegative_binding
  · exact A811TargetPackedLeaves.L53.packedPositive_binding
  · exact A811TargetPackedLeaves.L53.packedNegative_binding
  · exact A811TargetPackedLeaves.L54.packedPositive_binding
  · exact A811TargetPackedLeaves.L54.packedNegative_binding
  · exact A811TargetPackedLeaves.L108.packedPositive_binding
  · exact A811TargetPackedLeaves.L108.packedNegative_binding
  · exact A811TargetPackedLeaves.L110.packedPositive_binding
  · exact A811TargetPackedLeaves.L110.packedNegative_binding
  · exact A811TargetPackedLeaves.L111.packedPositive_binding
  · exact A811TargetPackedLeaves.L111.packedNegative_binding
  · exact A811TargetPackedLeaves.L156.packedPositive_binding
  · exact A811TargetPackedLeaves.L156.packedNegative_binding
  · exact A811TargetPackedLeaves.L157.packedPositive_binding
  · exact A811TargetPackedLeaves.L157.packedNegative_binding
  · exact A811TargetPackedLeaves.L159.packedPositive_binding
  · exact A811TargetPackedLeaves.L159.packedNegative_binding
  · exact A811TargetPackedLeaves.L160.packedPositive_binding
  · exact A811TargetPackedLeaves.L160.packedNegative_binding
  · exact A811TargetPackedLeaves.L195.packedPositive_binding
  · exact A811TargetPackedLeaves.L195.packedNegative_binding
  · exact A811TargetPackedLeaves.L198.packedPositive_binding
  · exact A811TargetPackedLeaves.L198.packedNegative_binding
  · exact A811TargetPackedLeaves.L199.packedPositive_binding
  · exact A811TargetPackedLeaves.L199.packedNegative_binding
  · exact A811TargetPackedLeaves.L230.packedPositive_binding
  · exact A811TargetPackedLeaves.L230.packedNegative_binding
  · exact A811TargetPackedLeaves.L232.packedPositive_binding
  · exact A811TargetPackedLeaves.L232.packedNegative_binding
  · exact A811TargetPackedLeaves.L233.packedPositive_binding
  · exact A811TargetPackedLeaves.L233.packedNegative_binding
  · exact A811TargetPackedLeaves.L266.packedPositive_binding
  · exact A811TargetPackedLeaves.L266.packedNegative_binding
  · exact A811TargetPackedLeaves.L268.packedPositive_binding
  · exact A811TargetPackedLeaves.L268.packedNegative_binding
  · exact A811TargetPackedLeaves.L269.packedPositive_binding
  · exact A811TargetPackedLeaves.L269.packedNegative_binding
  · exact A811TargetPackedLeaves.L300.packedPositive_binding
  · exact A811TargetPackedLeaves.L300.packedNegative_binding
  · exact A811TargetPackedLeaves.L302.packedPositive_binding
  · exact A811TargetPackedLeaves.L302.packedNegative_binding
  · exact A811TargetPackedLeaves.L303.packedPositive_binding
  · exact A811TargetPackedLeaves.L303.packedNegative_binding
  · exact A811TargetPackedLeaves.L334.packedPositive_binding
  · exact A811TargetPackedLeaves.L334.packedNegative_binding
  · exact A811TargetPackedLeaves.L336.packedPositive_binding
  · exact A811TargetPackedLeaves.L336.packedNegative_binding
  · exact A811TargetPackedLeaves.L337.packedPositive_binding
  · exact A811TargetPackedLeaves.L337.packedNegative_binding
  · exact A811TargetPackedLeaves.L368.packedPositive_binding
  · exact A811TargetPackedLeaves.L368.packedNegative_binding
  · exact A811TargetPackedLeaves.L370.packedPositive_binding
  · exact A811TargetPackedLeaves.L370.packedNegative_binding
  · exact A811TargetPackedLeaves.L371.packedPositive_binding
  · exact A811TargetPackedLeaves.L371.packedNegative_binding
  · exact A811TargetPackedLeaves.L403.packedPositive_binding
  · exact A811TargetPackedLeaves.L403.packedNegative_binding
  · exact A811TargetPackedLeaves.L405.packedPositive_binding
  · exact A811TargetPackedLeaves.L405.packedNegative_binding
  · exact A811TargetPackedLeaves.L406.packedPositive_binding
  · exact A811TargetPackedLeaves.L406.packedNegative_binding
  · exact A811TargetPackedLeaves.L437.packedPositive_binding
  · exact A811TargetPackedLeaves.L437.packedNegative_binding
  · exact A811TargetPackedLeaves.L439.packedPositive_binding
  · exact A811TargetPackedLeaves.L439.packedNegative_binding
  · exact A811TargetPackedLeaves.L440.packedPositive_binding
  · exact A811TargetPackedLeaves.L440.packedNegative_binding
  · exact A811TargetPackedLeaves.L471.packedPositive_binding
  · exact A811TargetPackedLeaves.L471.packedNegative_binding
  · exact A811TargetPackedLeaves.L473.packedPositive_binding
  · exact A811TargetPackedLeaves.L473.packedNegative_binding
  · exact A811TargetPackedLeaves.L474.packedPositive_binding
  · exact A811TargetPackedLeaves.L474.packedNegative_binding
  · exact A811TargetPackedLeaves.L505.packedPositive_binding
  · exact A811TargetPackedLeaves.L505.packedNegative_binding
  · exact A811TargetPackedLeaves.L507.packedPositive_binding
  · exact A811TargetPackedLeaves.L507.packedNegative_binding
  · exact A811TargetPackedLeaves.L508.packedPositive_binding
  · exact A811TargetPackedLeaves.L508.packedNegative_binding
  · exact A811TargetPackedLeaves.L539.packedPositive_binding
  · exact A811TargetPackedLeaves.L539.packedNegative_binding

theorem mass_bindings : ∀ j, (unsignedPolynomials j).eval 1 = masses j := by
  intro j
  fin_cases j
  · exact A811TargetLeaves.L0.massPositive
  · exact A811TargetLeaves.L0.massNegative
  · exact A811TargetLeaves.L1.massPositive
  · exact A811TargetLeaves.L1.massNegative
  · exact A811TargetLeaves.L2.massPositive
  · exact A811TargetLeaves.L2.massNegative
  · exact A811TargetLeaves.L48.massPositive
  · exact A811TargetLeaves.L48.massNegative
  · exact A811TargetLeaves.L49.massPositive
  · exact A811TargetLeaves.L49.massNegative
  · exact A811TargetLeaves.L52.massPositive
  · exact A811TargetLeaves.L52.massNegative
  · exact A811TargetLeaves.L53.massPositive
  · exact A811TargetLeaves.L53.massNegative
  · exact A811TargetLeaves.L54.massPositive
  · exact A811TargetLeaves.L54.massNegative
  · exact A811TargetLeaves.L108.massPositive
  · exact A811TargetLeaves.L108.massNegative
  · exact A811TargetLeaves.L110.massPositive
  · exact A811TargetLeaves.L110.massNegative
  · exact A811TargetLeaves.L111.massPositive
  · exact A811TargetLeaves.L111.massNegative
  · exact A811TargetLeaves.L156.massPositive
  · exact A811TargetLeaves.L156.massNegative
  · exact A811TargetLeaves.L157.massPositive
  · exact A811TargetLeaves.L157.massNegative
  · exact A811TargetLeaves.L159.massPositive
  · exact A811TargetLeaves.L159.massNegative
  · exact A811TargetLeaves.L160.massPositive
  · exact A811TargetLeaves.L160.massNegative
  · exact A811TargetLeaves.L195.massPositive
  · exact A811TargetLeaves.L195.massNegative
  · exact A811TargetLeaves.L198.massPositive
  · exact A811TargetLeaves.L198.massNegative
  · exact A811TargetLeaves.L199.massPositive
  · exact A811TargetLeaves.L199.massNegative
  · exact A811TargetLeaves.L230.massPositive
  · exact A811TargetLeaves.L230.massNegative
  · exact A811TargetLeaves.L232.massPositive
  · exact A811TargetLeaves.L232.massNegative
  · exact A811TargetLeaves.L233.massPositive
  · exact A811TargetLeaves.L233.massNegative
  · exact A811TargetLeaves.L266.massPositive
  · exact A811TargetLeaves.L266.massNegative
  · exact A811TargetLeaves.L268.massPositive
  · exact A811TargetLeaves.L268.massNegative
  · exact A811TargetLeaves.L269.massPositive
  · exact A811TargetLeaves.L269.massNegative
  · exact A811TargetLeaves.L300.massPositive
  · exact A811TargetLeaves.L300.massNegative
  · exact A811TargetLeaves.L302.massPositive
  · exact A811TargetLeaves.L302.massNegative
  · exact A811TargetLeaves.L303.massPositive
  · exact A811TargetLeaves.L303.massNegative
  · exact A811TargetLeaves.L334.massPositive
  · exact A811TargetLeaves.L334.massNegative
  · exact A811TargetLeaves.L336.massPositive
  · exact A811TargetLeaves.L336.massNegative
  · exact A811TargetLeaves.L337.massPositive
  · exact A811TargetLeaves.L337.massNegative
  · exact A811TargetLeaves.L368.massPositive
  · exact A811TargetLeaves.L368.massNegative
  · exact A811TargetLeaves.L370.massPositive
  · exact A811TargetLeaves.L370.massNegative
  · exact A811TargetLeaves.L371.massPositive
  · exact A811TargetLeaves.L371.massNegative
  · exact A811TargetLeaves.L403.massPositive
  · exact A811TargetLeaves.L403.massNegative
  · exact A811TargetLeaves.L405.massPositive
  · exact A811TargetLeaves.L405.massNegative
  · exact A811TargetLeaves.L406.massPositive
  · exact A811TargetLeaves.L406.massNegative
  · exact A811TargetLeaves.L437.massPositive
  · exact A811TargetLeaves.L437.massNegative
  · exact A811TargetLeaves.L439.massPositive
  · exact A811TargetLeaves.L439.massNegative
  · exact A811TargetLeaves.L440.massPositive
  · exact A811TargetLeaves.L440.massNegative
  · exact A811TargetLeaves.L471.massPositive
  · exact A811TargetLeaves.L471.massNegative
  · exact A811TargetLeaves.L473.massPositive
  · exact A811TargetLeaves.L473.massNegative
  · exact A811TargetLeaves.L474.massPositive
  · exact A811TargetLeaves.L474.massNegative
  · exact A811TargetLeaves.L505.massPositive
  · exact A811TargetLeaves.L505.massNegative
  · exact A811TargetLeaves.L507.massPositive
  · exact A811TargetLeaves.L507.massNegative
  · exact A811TargetLeaves.L508.massPositive
  · exact A811TargetLeaves.L508.massNegative
  · exact A811TargetLeaves.L539.massPositive
  · exact A811TargetLeaves.L539.massNegative

theorem coefficient_budget : bound (fun j => (unsignedPolynomials j).eval 1) expandedCircuit ≤ 144550130469610667995312966968848201389152403456 := by
  rw [funext mass_bindings]
  decide

theorem packed_check : digitsCheck (2^166) (2^166) 0
    (fastParts packedValues expandedCircuit).1 (fastParts packedValues expandedCircuit).2 = true := by decide

theorem expanded_polynomial_zero :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit = 0 :=
  zero_of_supplied_checks unsignedPolynomials expandedCircuit (2^166) 144550130469610667995312966968848201389152403456
    packedValues packed_bindings coefficient_budget (by decide) [2^166]
    (by simp) (by decide) 0 (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact packed_check)

theorem signed_binding :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit =
      eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1548 (signedGroups j)) signedCircuit := by
  change ((((((A811TargetLeaves.L0.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L0.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L1.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L1.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L2.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L2.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L48.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L48.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L49.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L49.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811TargetLeaves.L52.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L52.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L54.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L54.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L48.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L48.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L108.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L108.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L110.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L110.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L111.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L111.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L156.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L156.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L157.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L157.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811TargetLeaves.L159.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L159.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L160.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L160.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L195.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L195.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L157.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L157.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L198.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L198.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L199.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L199.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L230.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L230.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L108.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L108.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811TargetLeaves.L232.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L232.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L233.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L233.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L266.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L266.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L157.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L157.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L268.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L268.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L269.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L269.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L300.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L300.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L157.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L157.polynomialNegative.map (Nat.castRingHom ℤ)))))))) + (((((A811TargetLeaves.L302.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L302.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L303.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L303.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L334.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L334.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L108.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L108.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811TargetLeaves.L336.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L336.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L337.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L337.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L368.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L368.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L157.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L157.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L370.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L370.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L371.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L371.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L403.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L403.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L108.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L108.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811TargetLeaves.L405.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L405.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L406.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L406.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L437.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L437.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L157.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L157.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L439.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L439.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L440.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L440.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L471.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L471.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L157.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L157.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811TargetLeaves.L473.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L473.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L474.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L474.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L505.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L505.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L108.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L108.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L507.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L507.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L508.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L508.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L539.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L539.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L108.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L108.polynomialNegative.map (Nat.castRingHom ℤ))))))))) = ((((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L0.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L1.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L2.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L48.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L49.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L52.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L54.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L48.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L108.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L110.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L111.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L156.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L157.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L159.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L160.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L195.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L157.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L198.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L199.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L230.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L108.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L232.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L233.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L266.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L157.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L268.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L269.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L300.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L157.groups))))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L302.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L303.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L334.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L108.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L336.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L337.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L368.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L157.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L370.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L371.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L403.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L108.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L405.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L406.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L437.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L157.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L439.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L440.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L471.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L157.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L473.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L474.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L505.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L108.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L507.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L508.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L539.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L108.groups))))))))
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, ← A811TargetLeaves.L0.signed_binding, ← A811TargetLeaves.L1.signed_binding, ← A811TargetLeaves.L2.signed_binding, ← A811TargetLeaves.L48.signed_binding, ← A811TargetLeaves.L49.signed_binding, ← A811TargetLeaves.L52.signed_binding, ← A811TargetLeaves.L53.signed_binding, ← A811TargetLeaves.L54.signed_binding, ← A811TargetLeaves.L108.signed_binding, ← A811TargetLeaves.L110.signed_binding, ← A811TargetLeaves.L111.signed_binding, ← A811TargetLeaves.L156.signed_binding, ← A811TargetLeaves.L157.signed_binding, ← A811TargetLeaves.L159.signed_binding, ← A811TargetLeaves.L160.signed_binding, ← A811TargetLeaves.L195.signed_binding, ← A811TargetLeaves.L198.signed_binding, ← A811TargetLeaves.L199.signed_binding, ← A811TargetLeaves.L230.signed_binding, ← A811TargetLeaves.L232.signed_binding, ← A811TargetLeaves.L233.signed_binding, ← A811TargetLeaves.L266.signed_binding, ← A811TargetLeaves.L268.signed_binding, ← A811TargetLeaves.L269.signed_binding, ← A811TargetLeaves.L300.signed_binding, ← A811TargetLeaves.L302.signed_binding, ← A811TargetLeaves.L303.signed_binding, ← A811TargetLeaves.L334.signed_binding, ← A811TargetLeaves.L336.signed_binding, ← A811TargetLeaves.L337.signed_binding, ← A811TargetLeaves.L368.signed_binding, ← A811TargetLeaves.L370.signed_binding, ← A811TargetLeaves.L371.signed_binding, ← A811TargetLeaves.L403.signed_binding, ← A811TargetLeaves.L405.signed_binding, ← A811TargetLeaves.L406.signed_binding, ← A811TargetLeaves.L437.signed_binding, ← A811TargetLeaves.L439.signed_binding, ← A811TargetLeaves.L440.signed_binding, ← A811TargetLeaves.L471.signed_binding, ← A811TargetLeaves.L473.signed_binding, ← A811TargetLeaves.L474.signed_binding, ← A811TargetLeaves.L505.signed_binding, ← A811TargetLeaves.L507.signed_binding, ← A811TargetLeaves.L508.signed_binding, ← A811TargetLeaves.L539.signed_binding]

theorem signed_packed_zero :
    eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1548 (signedGroups j)) signedCircuit = 0 := by
  rw [← signed_binding]
  exact expanded_polynomial_zero

theorem leaf_degrees : ∀ j i, (Recon.SparseBivariateCircuit.denote (signedGroups j)).degreeOf i ≤ degreeBoxes j i := by
  intro j
  fin_cases j
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L0.degreeW
    · exact A811TargetLeaves.L0.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L1.degreeW
    · exact A811TargetLeaves.L1.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L2.degreeW
    · exact A811TargetLeaves.L2.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L48.degreeW
    · exact A811TargetLeaves.L48.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L49.degreeW
    · exact A811TargetLeaves.L49.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L52.degreeW
    · exact A811TargetLeaves.L52.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L53.degreeW
    · exact A811TargetLeaves.L53.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L54.degreeW
    · exact A811TargetLeaves.L54.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L108.degreeW
    · exact A811TargetLeaves.L108.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L110.degreeW
    · exact A811TargetLeaves.L110.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L111.degreeW
    · exact A811TargetLeaves.L111.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L156.degreeW
    · exact A811TargetLeaves.L156.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L157.degreeW
    · exact A811TargetLeaves.L157.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L159.degreeW
    · exact A811TargetLeaves.L159.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L160.degreeW
    · exact A811TargetLeaves.L160.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L195.degreeW
    · exact A811TargetLeaves.L195.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L198.degreeW
    · exact A811TargetLeaves.L198.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L199.degreeW
    · exact A811TargetLeaves.L199.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L230.degreeW
    · exact A811TargetLeaves.L230.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L232.degreeW
    · exact A811TargetLeaves.L232.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L233.degreeW
    · exact A811TargetLeaves.L233.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L266.degreeW
    · exact A811TargetLeaves.L266.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L268.degreeW
    · exact A811TargetLeaves.L268.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L269.degreeW
    · exact A811TargetLeaves.L269.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L300.degreeW
    · exact A811TargetLeaves.L300.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L302.degreeW
    · exact A811TargetLeaves.L302.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L303.degreeW
    · exact A811TargetLeaves.L303.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L334.degreeW
    · exact A811TargetLeaves.L334.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L336.degreeW
    · exact A811TargetLeaves.L336.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L337.degreeW
    · exact A811TargetLeaves.L337.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L368.degreeW
    · exact A811TargetLeaves.L368.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L370.degreeW
    · exact A811TargetLeaves.L370.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L371.degreeW
    · exact A811TargetLeaves.L371.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L403.degreeW
    · exact A811TargetLeaves.L403.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L405.degreeW
    · exact A811TargetLeaves.L405.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L406.degreeW
    · exact A811TargetLeaves.L406.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L437.degreeW
    · exact A811TargetLeaves.L437.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L439.degreeW
    · exact A811TargetLeaves.L439.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L440.degreeW
    · exact A811TargetLeaves.L440.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L471.degreeW
    · exact A811TargetLeaves.L471.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L473.degreeW
    · exact A811TargetLeaves.L473.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L474.degreeW
    · exact A811TargetLeaves.L474.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L505.degreeW
    · exact A811TargetLeaves.L505.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L507.degreeW
    · exact A811TargetLeaves.L507.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L508.degreeW
    · exact A811TargetLeaves.L508.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L539.degreeW
    · exact A811TargetLeaves.L539.degreeH

theorem symbolic_zero :
    eval (fun j => Recon.SparseBivariateCircuit.denote (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.zero_of_packed signedGroups signedCircuit 1547
    (by decide) degreeBoxes leaf_degrees (by decide) signed_packed_zero

theorem symbolic_value_zero {R : Type*} [CommRing R] (W H : R) :
    eval (fun j => Recon.SparseBivariateCircuit.value W H (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.value_zero_of_symbolic_zero signedGroups signedCircuit symbolic_zero W H

#print axioms symbolic_zero
#print axioms symbolic_value_zero
end JonesRec.Ore.Check.Ann.A811TargetPackedCondition30
