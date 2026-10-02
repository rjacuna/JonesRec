import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L0
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L1
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L2
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L4
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B5
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L52
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L53
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L54
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B45
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L110
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L111
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B105
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L159
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L160
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B156
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L198
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L199
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B192
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L232
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L233
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B227
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L268
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L269
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B262
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L302
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L303
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B297
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L336
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L337
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B332
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L370
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L371
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B367
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L405
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L406
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B402
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L439
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L440
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B437
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L473
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L474
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B472
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L507
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L508
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B510
import JonesRec.Recon.SuppliedPolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Scalar target condition 1, using the exact signed coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
This certifies one cleared symbolic scalar condition, not source-reduction
provenance, denominator regularity, full-state matching or Jones AnnAll. -/
namespace JonesRec.Ore.Check.Ann.A811TargetPackedCondition1
open Recon.PolynomialCircuit Recon.SuppliedPolynomialCircuit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def unsignedPolynomials : Fin 94 → Polynomial ℕ := ![A811TargetLeaves.L0.polynomialPositive,A811TargetLeaves.L0.polynomialNegative,A811TargetLeaves.L1.polynomialPositive,A811TargetLeaves.L1.polynomialNegative,A811TargetLeaves.L2.polynomialPositive,A811TargetLeaves.L2.polynomialNegative,A811TargetLeaves.L4.polynomialPositive,A811TargetLeaves.L4.polynomialNegative,A811TargetLeaves.L5.polynomialPositive,A811TargetLeaves.L5.polynomialNegative,A811TargetLeaves.L7.polynomialPositive,A811TargetLeaves.L7.polynomialNegative,A811TargetLeaves.L52.polynomialPositive,A811TargetLeaves.L52.polynomialNegative,A811TargetLeaves.L53.polynomialPositive,A811TargetLeaves.L53.polynomialNegative,A811TargetLeaves.L54.polynomialPositive,A811TargetLeaves.L54.polynomialNegative,A811TargetLeaves.L56.polynomialPositive,A811TargetLeaves.L56.polynomialNegative,A811TargetLeaves.L110.polynomialPositive,A811TargetLeaves.L110.polynomialNegative,A811TargetLeaves.L111.polynomialPositive,A811TargetLeaves.L111.polynomialNegative,A811TargetLeaves.L113.polynomialPositive,A811TargetLeaves.L113.polynomialNegative,A811TargetLeaves.L159.polynomialPositive,A811TargetLeaves.L159.polynomialNegative,A811TargetLeaves.L160.polynomialPositive,A811TargetLeaves.L160.polynomialNegative,A811TargetLeaves.L163.polynomialPositive,A811TargetLeaves.L163.polynomialNegative,A811TargetLeaves.L198.polynomialPositive,A811TargetLeaves.L198.polynomialNegative,A811TargetLeaves.L199.polynomialPositive,A811TargetLeaves.L199.polynomialNegative,A811TargetLeaves.L201.polynomialPositive,A811TargetLeaves.L201.polynomialNegative,A811TargetLeaves.L232.polynomialPositive,A811TargetLeaves.L232.polynomialNegative,A811TargetLeaves.L233.polynomialPositive,A811TargetLeaves.L233.polynomialNegative,A811TargetLeaves.L235.polynomialPositive,A811TargetLeaves.L235.polynomialNegative,A811TargetLeaves.L236.polynomialPositive,A811TargetLeaves.L236.polynomialNegative,A811TargetLeaves.L268.polynomialPositive,A811TargetLeaves.L268.polynomialNegative,A811TargetLeaves.L269.polynomialPositive,A811TargetLeaves.L269.polynomialNegative,A811TargetLeaves.L271.polynomialPositive,A811TargetLeaves.L271.polynomialNegative,A811TargetLeaves.L302.polynomialPositive,A811TargetLeaves.L302.polynomialNegative,A811TargetLeaves.L303.polynomialPositive,A811TargetLeaves.L303.polynomialNegative,A811TargetLeaves.L305.polynomialPositive,A811TargetLeaves.L305.polynomialNegative,A811TargetLeaves.L336.polynomialPositive,A811TargetLeaves.L336.polynomialNegative,A811TargetLeaves.L337.polynomialPositive,A811TargetLeaves.L337.polynomialNegative,A811TargetLeaves.L339.polynomialPositive,A811TargetLeaves.L339.polynomialNegative,A811TargetLeaves.L370.polynomialPositive,A811TargetLeaves.L370.polynomialNegative,A811TargetLeaves.L371.polynomialPositive,A811TargetLeaves.L371.polynomialNegative,A811TargetLeaves.L373.polynomialPositive,A811TargetLeaves.L373.polynomialNegative,A811TargetLeaves.L405.polynomialPositive,A811TargetLeaves.L405.polynomialNegative,A811TargetLeaves.L406.polynomialPositive,A811TargetLeaves.L406.polynomialNegative,A811TargetLeaves.L408.polynomialPositive,A811TargetLeaves.L408.polynomialNegative,A811TargetLeaves.L439.polynomialPositive,A811TargetLeaves.L439.polynomialNegative,A811TargetLeaves.L440.polynomialPositive,A811TargetLeaves.L440.polynomialNegative,A811TargetLeaves.L442.polynomialPositive,A811TargetLeaves.L442.polynomialNegative,A811TargetLeaves.L473.polynomialPositive,A811TargetLeaves.L473.polynomialNegative,A811TargetLeaves.L474.polynomialPositive,A811TargetLeaves.L474.polynomialNegative,A811TargetLeaves.L476.polynomialPositive,A811TargetLeaves.L476.polynomialNegative,A811TargetLeaves.L507.polynomialPositive,A811TargetLeaves.L507.polynomialNegative,A811TargetLeaves.L508.polynomialPositive,A811TargetLeaves.L508.polynomialNegative,A811TargetLeaves.L510.polynomialPositive,A811TargetLeaves.L510.polynomialNegative]
noncomputable def packedValues : Fin 94 → ℕ := ![A811TargetPackedLeaves.L0.packedPositive,A811TargetPackedLeaves.L0.packedNegative,A811TargetPackedLeaves.L1.packedPositive,A811TargetPackedLeaves.L1.packedNegative,A811TargetPackedLeaves.L2.packedPositive,A811TargetPackedLeaves.L2.packedNegative,A811TargetPackedLeaves.L4.packedPositive,A811TargetPackedLeaves.L4.packedNegative,A811TargetPackedLeaves.L5.packedPositive,A811TargetPackedLeaves.L5.packedNegative,A811TargetPackedLeaves.L7.packedPositive,A811TargetPackedLeaves.L7.packedNegative,A811TargetPackedLeaves.L52.packedPositive,A811TargetPackedLeaves.L52.packedNegative,A811TargetPackedLeaves.L53.packedPositive,A811TargetPackedLeaves.L53.packedNegative,A811TargetPackedLeaves.L54.packedPositive,A811TargetPackedLeaves.L54.packedNegative,A811TargetPackedLeaves.L56.packedPositive,A811TargetPackedLeaves.L56.packedNegative,A811TargetPackedLeaves.L110.packedPositive,A811TargetPackedLeaves.L110.packedNegative,A811TargetPackedLeaves.L111.packedPositive,A811TargetPackedLeaves.L111.packedNegative,A811TargetPackedLeaves.L113.packedPositive,A811TargetPackedLeaves.L113.packedNegative,A811TargetPackedLeaves.L159.packedPositive,A811TargetPackedLeaves.L159.packedNegative,A811TargetPackedLeaves.L160.packedPositive,A811TargetPackedLeaves.L160.packedNegative,A811TargetPackedLeaves.L163.packedPositive,A811TargetPackedLeaves.L163.packedNegative,A811TargetPackedLeaves.L198.packedPositive,A811TargetPackedLeaves.L198.packedNegative,A811TargetPackedLeaves.L199.packedPositive,A811TargetPackedLeaves.L199.packedNegative,A811TargetPackedLeaves.L201.packedPositive,A811TargetPackedLeaves.L201.packedNegative,A811TargetPackedLeaves.L232.packedPositive,A811TargetPackedLeaves.L232.packedNegative,A811TargetPackedLeaves.L233.packedPositive,A811TargetPackedLeaves.L233.packedNegative,A811TargetPackedLeaves.L235.packedPositive,A811TargetPackedLeaves.L235.packedNegative,A811TargetPackedLeaves.L236.packedPositive,A811TargetPackedLeaves.L236.packedNegative,A811TargetPackedLeaves.L268.packedPositive,A811TargetPackedLeaves.L268.packedNegative,A811TargetPackedLeaves.L269.packedPositive,A811TargetPackedLeaves.L269.packedNegative,A811TargetPackedLeaves.L271.packedPositive,A811TargetPackedLeaves.L271.packedNegative,A811TargetPackedLeaves.L302.packedPositive,A811TargetPackedLeaves.L302.packedNegative,A811TargetPackedLeaves.L303.packedPositive,A811TargetPackedLeaves.L303.packedNegative,A811TargetPackedLeaves.L305.packedPositive,A811TargetPackedLeaves.L305.packedNegative,A811TargetPackedLeaves.L336.packedPositive,A811TargetPackedLeaves.L336.packedNegative,A811TargetPackedLeaves.L337.packedPositive,A811TargetPackedLeaves.L337.packedNegative,A811TargetPackedLeaves.L339.packedPositive,A811TargetPackedLeaves.L339.packedNegative,A811TargetPackedLeaves.L370.packedPositive,A811TargetPackedLeaves.L370.packedNegative,A811TargetPackedLeaves.L371.packedPositive,A811TargetPackedLeaves.L371.packedNegative,A811TargetPackedLeaves.L373.packedPositive,A811TargetPackedLeaves.L373.packedNegative,A811TargetPackedLeaves.L405.packedPositive,A811TargetPackedLeaves.L405.packedNegative,A811TargetPackedLeaves.L406.packedPositive,A811TargetPackedLeaves.L406.packedNegative,A811TargetPackedLeaves.L408.packedPositive,A811TargetPackedLeaves.L408.packedNegative,A811TargetPackedLeaves.L439.packedPositive,A811TargetPackedLeaves.L439.packedNegative,A811TargetPackedLeaves.L440.packedPositive,A811TargetPackedLeaves.L440.packedNegative,A811TargetPackedLeaves.L442.packedPositive,A811TargetPackedLeaves.L442.packedNegative,A811TargetPackedLeaves.L473.packedPositive,A811TargetPackedLeaves.L473.packedNegative,A811TargetPackedLeaves.L474.packedPositive,A811TargetPackedLeaves.L474.packedNegative,A811TargetPackedLeaves.L476.packedPositive,A811TargetPackedLeaves.L476.packedNegative,A811TargetPackedLeaves.L507.packedPositive,A811TargetPackedLeaves.L507.packedNegative,A811TargetPackedLeaves.L508.packedPositive,A811TargetPackedLeaves.L508.packedNegative,A811TargetPackedLeaves.L510.packedPositive,A811TargetPackedLeaves.L510.packedNegative]
def masses : Fin 94 → ℕ := ![2210378005665743781884,2210378005665743781884,1,0,4096,4096,8,8,0,0,1,1,249745844524560627065660,249745844524560627065660,1,1,2048,2048,8,8,9293064011396412503717526,9293064011396412503717526,2048,2048,83,83,171241555570843447790952179,171241555570843447790952179,2048,2048,4213,4213,1491428906064758973886230580,1491428906064758973886230580,2048,2048,234526,234526,5331060356139515994973786715,5331060356139515994973786715,2048,2048,13682240,13682240,8,8,5845633078544389022159308612,5845633078544389022159308612,2048,2048,808487709,808487709,5845633078544389022159308612,5845633078544389022159308612,2048,2048,48086925441,48086925441,5331060356139515994973786715,5331060356139515994973786715,2048,2048,2865093425958,2865093425958,1491428906064758973886230580,1491428906064758973886230580,2048,2048,170807648139238,170807648139238,171241555570843447790952179,171241555570843447790952179,2048,2048,10181733621811194,10181733621811194,9293064011396412503717526,9293064011396412503717526,2048,2048,606635042123563267,606635042123563267,249745844524560627065660,249745844524560627065660,2048,2048,36126729618060970745,36126729618060970745,2210378005665743781884,2210378005665743781884,2048,2048,2150764019362444683800,2150764019362444683800]
def signedGroups : Fin 47 → List (ℕ × List (ℕ × ℤ)) := ![A811TargetLeaves.L0.groups,A811TargetLeaves.L1.groups,A811TargetLeaves.L2.groups,A811TargetLeaves.L4.groups,A811TargetLeaves.L5.groups,A811TargetLeaves.L7.groups,A811TargetLeaves.L52.groups,A811TargetLeaves.L53.groups,A811TargetLeaves.L54.groups,A811TargetLeaves.L56.groups,A811TargetLeaves.L110.groups,A811TargetLeaves.L111.groups,A811TargetLeaves.L113.groups,A811TargetLeaves.L159.groups,A811TargetLeaves.L160.groups,A811TargetLeaves.L163.groups,A811TargetLeaves.L198.groups,A811TargetLeaves.L199.groups,A811TargetLeaves.L201.groups,A811TargetLeaves.L232.groups,A811TargetLeaves.L233.groups,A811TargetLeaves.L235.groups,A811TargetLeaves.L236.groups,A811TargetLeaves.L268.groups,A811TargetLeaves.L269.groups,A811TargetLeaves.L271.groups,A811TargetLeaves.L302.groups,A811TargetLeaves.L303.groups,A811TargetLeaves.L305.groups,A811TargetLeaves.L336.groups,A811TargetLeaves.L337.groups,A811TargetLeaves.L339.groups,A811TargetLeaves.L370.groups,A811TargetLeaves.L371.groups,A811TargetLeaves.L373.groups,A811TargetLeaves.L405.groups,A811TargetLeaves.L406.groups,A811TargetLeaves.L408.groups,A811TargetLeaves.L439.groups,A811TargetLeaves.L440.groups,A811TargetLeaves.L442.groups,A811TargetLeaves.L473.groups,A811TargetLeaves.L474.groups,A811TargetLeaves.L476.groups,A811TargetLeaves.L507.groups,A811TargetLeaves.L508.groups,A811TargetLeaves.L510.groups]
def degreeBoxes : Fin 47 → Fin 2 → ℕ := ![![926,108],![0,0],![373,66],![12,7],![0,0],![3,2],![944,116],![1,1],![360,58],![9,7],![968,124],![339,50],![20,10],![1000,132],![310,42],![45,18],![1020,135],![280,36],![78,26],![1041,138],![245,30],![119,34],![9,7],![1064,141],![205,24],![168,42],![1068,141],![181,21],![225,50],![1048,138],![155,18],![290,58],![1024,135],![126,15],![363,66],![996,132],![94,12],![444,74],![910,124],![92,12],![533,82],![814,116],![91,12],![630,90],![710,108],![90,12],![735,98]]
def expandedCircuit : Expr 94 := (.add (.add (.add (.mul (.mul (.add (.var 0) (.mul (.int (-1)) (.var 1))) (.add (.var 2) (.mul (.int (-1)) (.var 3)))) (.mul (.add (.var 4) (.mul (.int (-1)) (.var 5))) (.mul (.add (.var 8) (.mul (.int (-1)) (.var 9))) (.add (.var 6) (.mul (.int (-1)) (.var 7)))))) (.add (.mul (.mul (.add (.var 12) (.mul (.int (-1)) (.var 13))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 16) (.mul (.int (-1)) (.var 17))) (.mul (.add (.var 10) (.mul (.int (-1)) (.var 11))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 20) (.mul (.int (-1)) (.var 21))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 22) (.mul (.int (-1)) (.var 23))) (.mul (.add (.var 24) (.mul (.int (-1)) (.var 25))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))))) (.add (.add (.mul (.mul (.add (.var 26) (.mul (.int (-1)) (.var 27))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 28) (.mul (.int (-1)) (.var 29))) (.mul (.add (.var 30) (.mul (.int (-1)) (.var 31))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 32) (.mul (.int (-1)) (.var 33))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 34) (.mul (.int (-1)) (.var 35))) (.mul (.add (.var 36) (.mul (.int (-1)) (.var 37))) (.add (.var 18) (.mul (.int (-1)) (.var 19))))))) (.add (.mul (.mul (.add (.var 38) (.mul (.int (-1)) (.var 39))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 40) (.mul (.int (-1)) (.var 41))) (.mul (.add (.var 42) (.mul (.int (-1)) (.var 43))) (.add (.var 44) (.mul (.int (-1)) (.var 45)))))) (.mul (.mul (.add (.var 46) (.mul (.int (-1)) (.var 47))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 48) (.mul (.int (-1)) (.var 49))) (.mul (.add (.var 50) (.mul (.int (-1)) (.var 51))) (.add (.var 44) (.mul (.int (-1)) (.var 45))))))))) (.add (.add (.mul (.mul (.add (.var 52) (.mul (.int (-1)) (.var 53))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 54) (.mul (.int (-1)) (.var 55))) (.mul (.add (.var 56) (.mul (.int (-1)) (.var 57))) (.add (.var 44) (.mul (.int (-1)) (.var 45)))))) (.add (.mul (.mul (.add (.var 58) (.mul (.int (-1)) (.var 59))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 60) (.mul (.int (-1)) (.var 61))) (.mul (.add (.var 62) (.mul (.int (-1)) (.var 63))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 64) (.mul (.int (-1)) (.var 65))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 66) (.mul (.int (-1)) (.var 67))) (.mul (.add (.var 68) (.mul (.int (-1)) (.var 69))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))))) (.add (.add (.mul (.mul (.add (.var 70) (.mul (.int (-1)) (.var 71))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 72) (.mul (.int (-1)) (.var 73))) (.mul (.add (.var 74) (.mul (.int (-1)) (.var 75))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 76) (.mul (.int (-1)) (.var 77))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 78) (.mul (.int (-1)) (.var 79))) (.mul (.add (.var 80) (.mul (.int (-1)) (.var 81))) (.add (.var 18) (.mul (.int (-1)) (.var 19))))))) (.add (.mul (.mul (.add (.var 82) (.mul (.int (-1)) (.var 83))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 84) (.mul (.int (-1)) (.var 85))) (.mul (.add (.var 86) (.mul (.int (-1)) (.var 87))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 88) (.mul (.int (-1)) (.var 89))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 90) (.mul (.int (-1)) (.var 91))) (.mul (.add (.var 92) (.mul (.int (-1)) (.var 93))) (.add (.var 44) (.mul (.int (-1)) (.var 45))))))))))
def signedCircuit : Expr 47 := (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 4) (.var 3)))) (.add (.mul (.mul (.var 6) (.var 7)) (.mul (.var 8) (.mul (.var 5) (.var 9)))) (.mul (.mul (.var 10) (.var 7)) (.mul (.var 11) (.mul (.var 12) (.var 9)))))) (.add (.add (.mul (.mul (.var 13) (.var 7)) (.mul (.var 14) (.mul (.var 15) (.var 9)))) (.mul (.mul (.var 16) (.var 7)) (.mul (.var 17) (.mul (.var 18) (.var 9))))) (.add (.mul (.mul (.var 19) (.var 7)) (.mul (.var 20) (.mul (.var 21) (.var 22)))) (.mul (.mul (.var 23) (.var 7)) (.mul (.var 24) (.mul (.var 25) (.var 22))))))) (.add (.add (.mul (.mul (.var 26) (.var 7)) (.mul (.var 27) (.mul (.var 28) (.var 22)))) (.add (.mul (.mul (.var 29) (.var 7)) (.mul (.var 30) (.mul (.var 31) (.var 9)))) (.mul (.mul (.var 32) (.var 7)) (.mul (.var 33) (.mul (.var 34) (.var 9)))))) (.add (.add (.mul (.mul (.var 35) (.var 7)) (.mul (.var 36) (.mul (.var 37) (.var 9)))) (.mul (.mul (.var 38) (.var 7)) (.mul (.var 39) (.mul (.var 40) (.var 9))))) (.add (.mul (.mul (.var 41) (.var 7)) (.mul (.var 42) (.mul (.var 43) (.var 9)))) (.mul (.mul (.var 44) (.var 7)) (.mul (.var 45) (.mul (.var 46) (.var 22))))))))

theorem packed_bindings : ∀ j, packedValues j = (unsignedPolynomials j).eval (2^166) := by
  intro j
  fin_cases j
  · exact A811TargetPackedLeaves.L0.packedPositive_binding
  · exact A811TargetPackedLeaves.L0.packedNegative_binding
  · exact A811TargetPackedLeaves.L1.packedPositive_binding
  · exact A811TargetPackedLeaves.L1.packedNegative_binding
  · exact A811TargetPackedLeaves.L2.packedPositive_binding
  · exact A811TargetPackedLeaves.L2.packedNegative_binding
  · exact A811TargetPackedLeaves.L4.packedPositive_binding
  · exact A811TargetPackedLeaves.L4.packedNegative_binding
  · exact A811TargetPackedLeaves.L5.packedPositive_binding
  · exact A811TargetPackedLeaves.L5.packedNegative_binding
  · exact A811TargetPackedLeaves.L7.packedPositive_binding
  · exact A811TargetPackedLeaves.L7.packedNegative_binding
  · exact A811TargetPackedLeaves.L52.packedPositive_binding
  · exact A811TargetPackedLeaves.L52.packedNegative_binding
  · exact A811TargetPackedLeaves.L53.packedPositive_binding
  · exact A811TargetPackedLeaves.L53.packedNegative_binding
  · exact A811TargetPackedLeaves.L54.packedPositive_binding
  · exact A811TargetPackedLeaves.L54.packedNegative_binding
  · exact A811TargetPackedLeaves.L56.packedPositive_binding
  · exact A811TargetPackedLeaves.L56.packedNegative_binding
  · exact A811TargetPackedLeaves.L110.packedPositive_binding
  · exact A811TargetPackedLeaves.L110.packedNegative_binding
  · exact A811TargetPackedLeaves.L111.packedPositive_binding
  · exact A811TargetPackedLeaves.L111.packedNegative_binding
  · exact A811TargetPackedLeaves.L113.packedPositive_binding
  · exact A811TargetPackedLeaves.L113.packedNegative_binding
  · exact A811TargetPackedLeaves.L159.packedPositive_binding
  · exact A811TargetPackedLeaves.L159.packedNegative_binding
  · exact A811TargetPackedLeaves.L160.packedPositive_binding
  · exact A811TargetPackedLeaves.L160.packedNegative_binding
  · exact A811TargetPackedLeaves.L163.packedPositive_binding
  · exact A811TargetPackedLeaves.L163.packedNegative_binding
  · exact A811TargetPackedLeaves.L198.packedPositive_binding
  · exact A811TargetPackedLeaves.L198.packedNegative_binding
  · exact A811TargetPackedLeaves.L199.packedPositive_binding
  · exact A811TargetPackedLeaves.L199.packedNegative_binding
  · exact A811TargetPackedLeaves.L201.packedPositive_binding
  · exact A811TargetPackedLeaves.L201.packedNegative_binding
  · exact A811TargetPackedLeaves.L232.packedPositive_binding
  · exact A811TargetPackedLeaves.L232.packedNegative_binding
  · exact A811TargetPackedLeaves.L233.packedPositive_binding
  · exact A811TargetPackedLeaves.L233.packedNegative_binding
  · exact A811TargetPackedLeaves.L235.packedPositive_binding
  · exact A811TargetPackedLeaves.L235.packedNegative_binding
  · exact A811TargetPackedLeaves.L236.packedPositive_binding
  · exact A811TargetPackedLeaves.L236.packedNegative_binding
  · exact A811TargetPackedLeaves.L268.packedPositive_binding
  · exact A811TargetPackedLeaves.L268.packedNegative_binding
  · exact A811TargetPackedLeaves.L269.packedPositive_binding
  · exact A811TargetPackedLeaves.L269.packedNegative_binding
  · exact A811TargetPackedLeaves.L271.packedPositive_binding
  · exact A811TargetPackedLeaves.L271.packedNegative_binding
  · exact A811TargetPackedLeaves.L302.packedPositive_binding
  · exact A811TargetPackedLeaves.L302.packedNegative_binding
  · exact A811TargetPackedLeaves.L303.packedPositive_binding
  · exact A811TargetPackedLeaves.L303.packedNegative_binding
  · exact A811TargetPackedLeaves.L305.packedPositive_binding
  · exact A811TargetPackedLeaves.L305.packedNegative_binding
  · exact A811TargetPackedLeaves.L336.packedPositive_binding
  · exact A811TargetPackedLeaves.L336.packedNegative_binding
  · exact A811TargetPackedLeaves.L337.packedPositive_binding
  · exact A811TargetPackedLeaves.L337.packedNegative_binding
  · exact A811TargetPackedLeaves.L339.packedPositive_binding
  · exact A811TargetPackedLeaves.L339.packedNegative_binding
  · exact A811TargetPackedLeaves.L370.packedPositive_binding
  · exact A811TargetPackedLeaves.L370.packedNegative_binding
  · exact A811TargetPackedLeaves.L371.packedPositive_binding
  · exact A811TargetPackedLeaves.L371.packedNegative_binding
  · exact A811TargetPackedLeaves.L373.packedPositive_binding
  · exact A811TargetPackedLeaves.L373.packedNegative_binding
  · exact A811TargetPackedLeaves.L405.packedPositive_binding
  · exact A811TargetPackedLeaves.L405.packedNegative_binding
  · exact A811TargetPackedLeaves.L406.packedPositive_binding
  · exact A811TargetPackedLeaves.L406.packedNegative_binding
  · exact A811TargetPackedLeaves.L408.packedPositive_binding
  · exact A811TargetPackedLeaves.L408.packedNegative_binding
  · exact A811TargetPackedLeaves.L439.packedPositive_binding
  · exact A811TargetPackedLeaves.L439.packedNegative_binding
  · exact A811TargetPackedLeaves.L440.packedPositive_binding
  · exact A811TargetPackedLeaves.L440.packedNegative_binding
  · exact A811TargetPackedLeaves.L442.packedPositive_binding
  · exact A811TargetPackedLeaves.L442.packedNegative_binding
  · exact A811TargetPackedLeaves.L473.packedPositive_binding
  · exact A811TargetPackedLeaves.L473.packedNegative_binding
  · exact A811TargetPackedLeaves.L474.packedPositive_binding
  · exact A811TargetPackedLeaves.L474.packedNegative_binding
  · exact A811TargetPackedLeaves.L476.packedPositive_binding
  · exact A811TargetPackedLeaves.L476.packedNegative_binding
  · exact A811TargetPackedLeaves.L507.packedPositive_binding
  · exact A811TargetPackedLeaves.L507.packedNegative_binding
  · exact A811TargetPackedLeaves.L508.packedPositive_binding
  · exact A811TargetPackedLeaves.L508.packedNegative_binding
  · exact A811TargetPackedLeaves.L510.packedPositive_binding
  · exact A811TargetPackedLeaves.L510.packedNegative_binding

theorem mass_bindings : ∀ j, (unsignedPolynomials j).eval 1 = masses j := by
  intro j
  fin_cases j
  · exact A811TargetLeaves.L0.massPositive
  · exact A811TargetLeaves.L0.massNegative
  · exact A811TargetLeaves.L1.massPositive
  · exact A811TargetLeaves.L1.massNegative
  · exact A811TargetLeaves.L2.massPositive
  · exact A811TargetLeaves.L2.massNegative
  · exact A811TargetLeaves.L4.massPositive
  · exact A811TargetLeaves.L4.massNegative
  · exact A811TargetLeaves.L5.massPositive
  · exact A811TargetLeaves.L5.massNegative
  · exact A811TargetLeaves.L7.massPositive
  · exact A811TargetLeaves.L7.massNegative
  · exact A811TargetLeaves.L52.massPositive
  · exact A811TargetLeaves.L52.massNegative
  · exact A811TargetLeaves.L53.massPositive
  · exact A811TargetLeaves.L53.massNegative
  · exact A811TargetLeaves.L54.massPositive
  · exact A811TargetLeaves.L54.massNegative
  · exact A811TargetLeaves.L56.massPositive
  · exact A811TargetLeaves.L56.massNegative
  · exact A811TargetLeaves.L110.massPositive
  · exact A811TargetLeaves.L110.massNegative
  · exact A811TargetLeaves.L111.massPositive
  · exact A811TargetLeaves.L111.massNegative
  · exact A811TargetLeaves.L113.massPositive
  · exact A811TargetLeaves.L113.massNegative
  · exact A811TargetLeaves.L159.massPositive
  · exact A811TargetLeaves.L159.massNegative
  · exact A811TargetLeaves.L160.massPositive
  · exact A811TargetLeaves.L160.massNegative
  · exact A811TargetLeaves.L163.massPositive
  · exact A811TargetLeaves.L163.massNegative
  · exact A811TargetLeaves.L198.massPositive
  · exact A811TargetLeaves.L198.massNegative
  · exact A811TargetLeaves.L199.massPositive
  · exact A811TargetLeaves.L199.massNegative
  · exact A811TargetLeaves.L201.massPositive
  · exact A811TargetLeaves.L201.massNegative
  · exact A811TargetLeaves.L232.massPositive
  · exact A811TargetLeaves.L232.massNegative
  · exact A811TargetLeaves.L233.massPositive
  · exact A811TargetLeaves.L233.massNegative
  · exact A811TargetLeaves.L235.massPositive
  · exact A811TargetLeaves.L235.massNegative
  · exact A811TargetLeaves.L236.massPositive
  · exact A811TargetLeaves.L236.massNegative
  · exact A811TargetLeaves.L268.massPositive
  · exact A811TargetLeaves.L268.massNegative
  · exact A811TargetLeaves.L269.massPositive
  · exact A811TargetLeaves.L269.massNegative
  · exact A811TargetLeaves.L271.massPositive
  · exact A811TargetLeaves.L271.massNegative
  · exact A811TargetLeaves.L302.massPositive
  · exact A811TargetLeaves.L302.massNegative
  · exact A811TargetLeaves.L303.massPositive
  · exact A811TargetLeaves.L303.massNegative
  · exact A811TargetLeaves.L305.massPositive
  · exact A811TargetLeaves.L305.massNegative
  · exact A811TargetLeaves.L336.massPositive
  · exact A811TargetLeaves.L336.massNegative
  · exact A811TargetLeaves.L337.massPositive
  · exact A811TargetLeaves.L337.massNegative
  · exact A811TargetLeaves.L339.massPositive
  · exact A811TargetLeaves.L339.massNegative
  · exact A811TargetLeaves.L370.massPositive
  · exact A811TargetLeaves.L370.massNegative
  · exact A811TargetLeaves.L371.massPositive
  · exact A811TargetLeaves.L371.massNegative
  · exact A811TargetLeaves.L373.massPositive
  · exact A811TargetLeaves.L373.massNegative
  · exact A811TargetLeaves.L405.massPositive
  · exact A811TargetLeaves.L405.massNegative
  · exact A811TargetLeaves.L406.massPositive
  · exact A811TargetLeaves.L406.massNegative
  · exact A811TargetLeaves.L408.massPositive
  · exact A811TargetLeaves.L408.massNegative
  · exact A811TargetLeaves.L439.massPositive
  · exact A811TargetLeaves.L439.massNegative
  · exact A811TargetLeaves.L440.massPositive
  · exact A811TargetLeaves.L440.massNegative
  · exact A811TargetLeaves.L442.massPositive
  · exact A811TargetLeaves.L442.massNegative
  · exact A811TargetLeaves.L473.massPositive
  · exact A811TargetLeaves.L473.massNegative
  · exact A811TargetLeaves.L474.massPositive
  · exact A811TargetLeaves.L474.massNegative
  · exact A811TargetLeaves.L476.massPositive
  · exact A811TargetLeaves.L476.massNegative
  · exact A811TargetLeaves.L507.massPositive
  · exact A811TargetLeaves.L507.massNegative
  · exact A811TargetLeaves.L508.massPositive
  · exact A811TargetLeaves.L508.massNegative
  · exact A811TargetLeaves.L510.massPositive
  · exact A811TargetLeaves.L510.massNegative

theorem coefficient_budget : bound (fun j => (unsignedPolynomials j).eval 1) expandedCircuit ≤ 11234361271487739599667830771606558341960042020864 := by
  rw [funext mass_bindings]
  decide

theorem packed_check : digitsCheck (2^166) (2^166) 0
    (fastParts packedValues expandedCircuit).1 (fastParts packedValues expandedCircuit).2 = true := by decide

theorem expanded_polynomial_zero :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit = 0 :=
  zero_of_supplied_checks unsignedPolynomials expandedCircuit (2^166) 11234361271487739599667830771606558341960042020864
    packedValues packed_bindings coefficient_budget (by decide) [2^166]
    (by simp) (by decide) 0 (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact packed_check)

theorem signed_binding :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit =
      eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1548 (signedGroups j)) signedCircuit := by
  change ((((((A811TargetLeaves.L0.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L0.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L1.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L1.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L2.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L2.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L5.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L5.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L4.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L4.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811TargetLeaves.L52.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L52.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L54.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L54.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L7.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L7.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L110.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L110.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L111.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L111.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L113.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L113.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811TargetLeaves.L159.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L159.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L160.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L160.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L163.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L163.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L198.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L198.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L199.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L199.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L201.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L201.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811TargetLeaves.L232.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L232.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L233.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L233.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L235.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L235.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L236.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L236.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L268.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L268.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L269.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L269.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L271.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L271.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L236.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L236.polynomialNegative.map (Nat.castRingHom ℤ)))))))) + (((((A811TargetLeaves.L302.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L302.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L303.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L303.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L305.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L305.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L236.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L236.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811TargetLeaves.L336.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L336.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L337.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L337.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L339.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L339.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L370.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L370.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L371.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L371.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L373.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L373.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811TargetLeaves.L405.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L405.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L406.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L406.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L408.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L408.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L439.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L439.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L440.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L440.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L442.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L442.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811TargetLeaves.L473.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L473.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L474.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L474.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L476.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L476.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L56.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L56.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L507.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L507.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L508.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L508.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L510.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L510.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L236.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L236.polynomialNegative.map (Nat.castRingHom ℤ))))))))) = ((((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L0.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L1.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L2.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L5.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L4.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L52.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L54.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L7.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L110.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L111.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L113.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L159.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L160.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L163.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L198.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L199.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L201.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L232.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L233.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L235.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L236.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L268.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L269.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L271.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L236.groups))))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L302.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L303.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L305.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L236.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L336.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L337.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L339.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L370.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L371.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L373.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L405.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L406.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L408.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L439.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L440.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L442.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L473.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L474.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L476.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L56.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L507.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L508.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L510.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L236.groups))))))))
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, ← A811TargetLeaves.L0.signed_binding, ← A811TargetLeaves.L1.signed_binding, ← A811TargetLeaves.L2.signed_binding, ← A811TargetLeaves.L4.signed_binding, ← A811TargetLeaves.L5.signed_binding, ← A811TargetLeaves.L7.signed_binding, ← A811TargetLeaves.L52.signed_binding, ← A811TargetLeaves.L53.signed_binding, ← A811TargetLeaves.L54.signed_binding, ← A811TargetLeaves.L56.signed_binding, ← A811TargetLeaves.L110.signed_binding, ← A811TargetLeaves.L111.signed_binding, ← A811TargetLeaves.L113.signed_binding, ← A811TargetLeaves.L159.signed_binding, ← A811TargetLeaves.L160.signed_binding, ← A811TargetLeaves.L163.signed_binding, ← A811TargetLeaves.L198.signed_binding, ← A811TargetLeaves.L199.signed_binding, ← A811TargetLeaves.L201.signed_binding, ← A811TargetLeaves.L232.signed_binding, ← A811TargetLeaves.L233.signed_binding, ← A811TargetLeaves.L235.signed_binding, ← A811TargetLeaves.L236.signed_binding, ← A811TargetLeaves.L268.signed_binding, ← A811TargetLeaves.L269.signed_binding, ← A811TargetLeaves.L271.signed_binding, ← A811TargetLeaves.L302.signed_binding, ← A811TargetLeaves.L303.signed_binding, ← A811TargetLeaves.L305.signed_binding, ← A811TargetLeaves.L336.signed_binding, ← A811TargetLeaves.L337.signed_binding, ← A811TargetLeaves.L339.signed_binding, ← A811TargetLeaves.L370.signed_binding, ← A811TargetLeaves.L371.signed_binding, ← A811TargetLeaves.L373.signed_binding, ← A811TargetLeaves.L405.signed_binding, ← A811TargetLeaves.L406.signed_binding, ← A811TargetLeaves.L408.signed_binding, ← A811TargetLeaves.L439.signed_binding, ← A811TargetLeaves.L440.signed_binding, ← A811TargetLeaves.L442.signed_binding, ← A811TargetLeaves.L473.signed_binding, ← A811TargetLeaves.L474.signed_binding, ← A811TargetLeaves.L476.signed_binding, ← A811TargetLeaves.L507.signed_binding, ← A811TargetLeaves.L508.signed_binding, ← A811TargetLeaves.L510.signed_binding]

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
    · exact A811TargetLeaves.L4.degreeW
    · exact A811TargetLeaves.L4.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L5.degreeW
    · exact A811TargetLeaves.L5.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L7.degreeW
    · exact A811TargetLeaves.L7.degreeH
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
    · exact A811TargetLeaves.L56.degreeW
    · exact A811TargetLeaves.L56.degreeH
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
    · exact A811TargetLeaves.L113.degreeW
    · exact A811TargetLeaves.L113.degreeH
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
    · exact A811TargetLeaves.L163.degreeW
    · exact A811TargetLeaves.L163.degreeH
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
    · exact A811TargetLeaves.L201.degreeW
    · exact A811TargetLeaves.L201.degreeH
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
    · exact A811TargetLeaves.L235.degreeW
    · exact A811TargetLeaves.L235.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L236.degreeW
    · exact A811TargetLeaves.L236.degreeH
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
    · exact A811TargetLeaves.L271.degreeW
    · exact A811TargetLeaves.L271.degreeH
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
    · exact A811TargetLeaves.L305.degreeW
    · exact A811TargetLeaves.L305.degreeH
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
    · exact A811TargetLeaves.L339.degreeW
    · exact A811TargetLeaves.L339.degreeH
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
    · exact A811TargetLeaves.L373.degreeW
    · exact A811TargetLeaves.L373.degreeH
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
    · exact A811TargetLeaves.L408.degreeW
    · exact A811TargetLeaves.L408.degreeH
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
    · exact A811TargetLeaves.L442.degreeW
    · exact A811TargetLeaves.L442.degreeH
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
    · exact A811TargetLeaves.L476.degreeW
    · exact A811TargetLeaves.L476.degreeH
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
    · exact A811TargetLeaves.L510.degreeW
    · exact A811TargetLeaves.L510.degreeH

theorem symbolic_zero :
    eval (fun j => Recon.SparseBivariateCircuit.denote (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.zero_of_packed signedGroups signedCircuit 1547
    (by decide) degreeBoxes leaf_degrees (by decide) signed_packed_zero

theorem symbolic_value_zero {R : Type*} [CommRing R] (W H : R) :
    eval (fun j => Recon.SparseBivariateCircuit.value W H (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.value_zero_of_symbolic_zero signedGroups signedCircuit symbolic_zero W H

#print axioms symbolic_zero
#print axioms symbolic_value_zero
end JonesRec.Ore.Check.Ann.A811TargetPackedCondition1
