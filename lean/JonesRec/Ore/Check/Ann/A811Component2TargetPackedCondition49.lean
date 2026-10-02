import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B0
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B24
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B56
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B72
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B80
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B144
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B168
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B208
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B216
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B256
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B272
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B312
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B320
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B360
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B368
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B408
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B424
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B464
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B472
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B512
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B520
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B528
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B560
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B576
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B616
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B624
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B664
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B680
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B720
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B728
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B768
import JonesRec.Recon.SuppliedPolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Scalar target condition 49, using the exact signed coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
This certifies one cleared symbolic scalar condition, not source-reduction
provenance, denominator regularity, full-state matching or Jones AnnAll. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetPackedCondition49
open Recon.PolynomialCircuit Recon.SuppliedPolynomialCircuit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def unsignedPolynomials : Fin 92 → Polynomial ℕ := ![A811Component2TargetLeaves.L0.polynomialPositive,A811Component2TargetLeaves.L0.polynomialNegative,A811Component2TargetLeaves.L1.polynomialPositive,A811Component2TargetLeaves.L1.polynomialNegative,A811Component2TargetLeaves.L2.polynomialPositive,A811Component2TargetLeaves.L2.polynomialNegative,A811Component2TargetLeaves.L25.polynomialPositive,A811Component2TargetLeaves.L25.polynomialNegative,A811Component2TargetLeaves.L59.polynomialPositive,A811Component2TargetLeaves.L59.polynomialNegative,A811Component2TargetLeaves.L79.polynomialPositive,A811Component2TargetLeaves.L79.polynomialNegative,A811Component2TargetLeaves.L80.polynomialPositive,A811Component2TargetLeaves.L80.polynomialNegative,A811Component2TargetLeaves.L81.polynomialPositive,A811Component2TargetLeaves.L81.polynomialNegative,A811Component2TargetLeaves.L149.polynomialPositive,A811Component2TargetLeaves.L149.polynomialNegative,A811Component2TargetLeaves.L150.polynomialPositive,A811Component2TargetLeaves.L150.polynomialNegative,A811Component2TargetLeaves.L168.polynomialPositive,A811Component2TargetLeaves.L168.polynomialNegative,A811Component2TargetLeaves.L169.polynomialPositive,A811Component2TargetLeaves.L169.polynomialNegative,A811Component2TargetLeaves.L210.polynomialPositive,A811Component2TargetLeaves.L210.polynomialNegative,A811Component2TargetLeaves.L221.polynomialPositive,A811Component2TargetLeaves.L221.polynomialNegative,A811Component2TargetLeaves.L222.polynomialPositive,A811Component2TargetLeaves.L222.polynomialNegative,A811Component2TargetLeaves.L261.polynomialPositive,A811Component2TargetLeaves.L261.polynomialNegative,A811Component2TargetLeaves.L272.polynomialPositive,A811Component2TargetLeaves.L272.polynomialNegative,A811Component2TargetLeaves.L273.polynomialPositive,A811Component2TargetLeaves.L273.polynomialNegative,A811Component2TargetLeaves.L312.polynomialPositive,A811Component2TargetLeaves.L312.polynomialNegative,A811Component2TargetLeaves.L323.polynomialPositive,A811Component2TargetLeaves.L323.polynomialNegative,A811Component2TargetLeaves.L324.polynomialPositive,A811Component2TargetLeaves.L324.polynomialNegative,A811Component2TargetLeaves.L363.polynomialPositive,A811Component2TargetLeaves.L363.polynomialNegative,A811Component2TargetLeaves.L374.polynomialPositive,A811Component2TargetLeaves.L374.polynomialNegative,A811Component2TargetLeaves.L375.polynomialPositive,A811Component2TargetLeaves.L375.polynomialNegative,A811Component2TargetLeaves.L414.polynomialPositive,A811Component2TargetLeaves.L414.polynomialNegative,A811Component2TargetLeaves.L425.polynomialPositive,A811Component2TargetLeaves.L425.polynomialNegative,A811Component2TargetLeaves.L426.polynomialPositive,A811Component2TargetLeaves.L426.polynomialNegative,A811Component2TargetLeaves.L465.polynomialPositive,A811Component2TargetLeaves.L465.polynomialNegative,A811Component2TargetLeaves.L476.polynomialPositive,A811Component2TargetLeaves.L476.polynomialNegative,A811Component2TargetLeaves.L477.polynomialPositive,A811Component2TargetLeaves.L477.polynomialNegative,A811Component2TargetLeaves.L516.polynomialPositive,A811Component2TargetLeaves.L516.polynomialNegative,A811Component2TargetLeaves.L527.polynomialPositive,A811Component2TargetLeaves.L527.polynomialNegative,A811Component2TargetLeaves.L528.polynomialPositive,A811Component2TargetLeaves.L528.polynomialNegative,A811Component2TargetLeaves.L567.polynomialPositive,A811Component2TargetLeaves.L567.polynomialNegative,A811Component2TargetLeaves.L578.polynomialPositive,A811Component2TargetLeaves.L578.polynomialNegative,A811Component2TargetLeaves.L579.polynomialPositive,A811Component2TargetLeaves.L579.polynomialNegative,A811Component2TargetLeaves.L618.polynomialPositive,A811Component2TargetLeaves.L618.polynomialNegative,A811Component2TargetLeaves.L629.polynomialPositive,A811Component2TargetLeaves.L629.polynomialNegative,A811Component2TargetLeaves.L630.polynomialPositive,A811Component2TargetLeaves.L630.polynomialNegative,A811Component2TargetLeaves.L669.polynomialPositive,A811Component2TargetLeaves.L669.polynomialNegative,A811Component2TargetLeaves.L680.polynomialPositive,A811Component2TargetLeaves.L680.polynomialNegative,A811Component2TargetLeaves.L681.polynomialPositive,A811Component2TargetLeaves.L681.polynomialNegative,A811Component2TargetLeaves.L720.polynomialPositive,A811Component2TargetLeaves.L720.polynomialNegative,A811Component2TargetLeaves.L731.polynomialPositive,A811Component2TargetLeaves.L731.polynomialNegative,A811Component2TargetLeaves.L732.polynomialPositive,A811Component2TargetLeaves.L732.polynomialNegative,A811Component2TargetLeaves.L771.polynomialPositive,A811Component2TargetLeaves.L771.polynomialNegative]
noncomputable def packedValues : Fin 92 → ℕ := ![A811Component2TargetPackedLeaves.L0.packedPositive,A811Component2TargetPackedLeaves.L0.packedNegative,A811Component2TargetPackedLeaves.L1.packedPositive,A811Component2TargetPackedLeaves.L1.packedNegative,A811Component2TargetPackedLeaves.L2.packedPositive,A811Component2TargetPackedLeaves.L2.packedNegative,A811Component2TargetPackedLeaves.L25.packedPositive,A811Component2TargetPackedLeaves.L25.packedNegative,A811Component2TargetPackedLeaves.L59.packedPositive,A811Component2TargetPackedLeaves.L59.packedNegative,A811Component2TargetPackedLeaves.L79.packedPositive,A811Component2TargetPackedLeaves.L79.packedNegative,A811Component2TargetPackedLeaves.L80.packedPositive,A811Component2TargetPackedLeaves.L80.packedNegative,A811Component2TargetPackedLeaves.L81.packedPositive,A811Component2TargetPackedLeaves.L81.packedNegative,A811Component2TargetPackedLeaves.L149.packedPositive,A811Component2TargetPackedLeaves.L149.packedNegative,A811Component2TargetPackedLeaves.L150.packedPositive,A811Component2TargetPackedLeaves.L150.packedNegative,A811Component2TargetPackedLeaves.L168.packedPositive,A811Component2TargetPackedLeaves.L168.packedNegative,A811Component2TargetPackedLeaves.L169.packedPositive,A811Component2TargetPackedLeaves.L169.packedNegative,A811Component2TargetPackedLeaves.L210.packedPositive,A811Component2TargetPackedLeaves.L210.packedNegative,A811Component2TargetPackedLeaves.L221.packedPositive,A811Component2TargetPackedLeaves.L221.packedNegative,A811Component2TargetPackedLeaves.L222.packedPositive,A811Component2TargetPackedLeaves.L222.packedNegative,A811Component2TargetPackedLeaves.L261.packedPositive,A811Component2TargetPackedLeaves.L261.packedNegative,A811Component2TargetPackedLeaves.L272.packedPositive,A811Component2TargetPackedLeaves.L272.packedNegative,A811Component2TargetPackedLeaves.L273.packedPositive,A811Component2TargetPackedLeaves.L273.packedNegative,A811Component2TargetPackedLeaves.L312.packedPositive,A811Component2TargetPackedLeaves.L312.packedNegative,A811Component2TargetPackedLeaves.L323.packedPositive,A811Component2TargetPackedLeaves.L323.packedNegative,A811Component2TargetPackedLeaves.L324.packedPositive,A811Component2TargetPackedLeaves.L324.packedNegative,A811Component2TargetPackedLeaves.L363.packedPositive,A811Component2TargetPackedLeaves.L363.packedNegative,A811Component2TargetPackedLeaves.L374.packedPositive,A811Component2TargetPackedLeaves.L374.packedNegative,A811Component2TargetPackedLeaves.L375.packedPositive,A811Component2TargetPackedLeaves.L375.packedNegative,A811Component2TargetPackedLeaves.L414.packedPositive,A811Component2TargetPackedLeaves.L414.packedNegative,A811Component2TargetPackedLeaves.L425.packedPositive,A811Component2TargetPackedLeaves.L425.packedNegative,A811Component2TargetPackedLeaves.L426.packedPositive,A811Component2TargetPackedLeaves.L426.packedNegative,A811Component2TargetPackedLeaves.L465.packedPositive,A811Component2TargetPackedLeaves.L465.packedNegative,A811Component2TargetPackedLeaves.L476.packedPositive,A811Component2TargetPackedLeaves.L476.packedNegative,A811Component2TargetPackedLeaves.L477.packedPositive,A811Component2TargetPackedLeaves.L477.packedNegative,A811Component2TargetPackedLeaves.L516.packedPositive,A811Component2TargetPackedLeaves.L516.packedNegative,A811Component2TargetPackedLeaves.L527.packedPositive,A811Component2TargetPackedLeaves.L527.packedNegative,A811Component2TargetPackedLeaves.L528.packedPositive,A811Component2TargetPackedLeaves.L528.packedNegative,A811Component2TargetPackedLeaves.L567.packedPositive,A811Component2TargetPackedLeaves.L567.packedNegative,A811Component2TargetPackedLeaves.L578.packedPositive,A811Component2TargetPackedLeaves.L578.packedNegative,A811Component2TargetPackedLeaves.L579.packedPositive,A811Component2TargetPackedLeaves.L579.packedNegative,A811Component2TargetPackedLeaves.L618.packedPositive,A811Component2TargetPackedLeaves.L618.packedNegative,A811Component2TargetPackedLeaves.L629.packedPositive,A811Component2TargetPackedLeaves.L629.packedNegative,A811Component2TargetPackedLeaves.L630.packedPositive,A811Component2TargetPackedLeaves.L630.packedNegative,A811Component2TargetPackedLeaves.L669.packedPositive,A811Component2TargetPackedLeaves.L669.packedNegative,A811Component2TargetPackedLeaves.L680.packedPositive,A811Component2TargetPackedLeaves.L680.packedNegative,A811Component2TargetPackedLeaves.L681.packedPositive,A811Component2TargetPackedLeaves.L681.packedNegative,A811Component2TargetPackedLeaves.L720.packedPositive,A811Component2TargetPackedLeaves.L720.packedNegative,A811Component2TargetPackedLeaves.L731.packedPositive,A811Component2TargetPackedLeaves.L731.packedNegative,A811Component2TargetPackedLeaves.L732.packedPositive,A811Component2TargetPackedLeaves.L732.packedNegative,A811Component2TargetPackedLeaves.L771.packedPositive,A811Component2TargetPackedLeaves.L771.packedNegative]
def masses : Fin 92 → ℕ := ![2210378005665743781884,2210378005665743781884,1,0,4096,4096,0,1,8,8,249745844524560627065660,249745844524560627065660,1,1,2048,2048,3,2,8,8,9293064011396412503717526,9293064011396412503717526,2048,2048,91,92,171241555570843447790952179,171241555570843447790952179,2048,2048,4497,4496,1491428906064758973886230580,1491428906064758973886230580,2048,2048,250606,250607,5331060356139515994973786715,5331060356139515994973786715,2048,2048,14533268,14533267,5845633078544389022159308612,5845633078544389022159308612,2048,2048,854870284,854870285,5845633078544389022159308612,5845633078544389022159308612,2048,2048,50698061071,50698061070,5331060356139515994973786715,5331060356139515994973786715,2048,2048,3011139601667,3011139601668,1491428906064758973886230580,1491428906064758973886230580,2048,2048,178997282786999,178997282786998,171241555570843447790952179,171241555570843447790952179,2048,2048,10643662005376346,10643662005376347,9293064011396412503717526,9293064011396412503717526,2048,2048,633250943682738527,633250943682738526,249745844524560627065660,249745844524560627065660,2048,2048,37708076409184023382,37708076409184023383,2210378005665743781884,2210378005665743781884,2048,2048,2247368182833198788488,2247368182833198788487]
def signedGroups : Fin 46 → List (ℕ × List (ℕ × ℤ)) := ![A811Component2TargetLeaves.L0.groups,A811Component2TargetLeaves.L1.groups,A811Component2TargetLeaves.L2.groups,A811Component2TargetLeaves.L25.groups,A811Component2TargetLeaves.L59.groups,A811Component2TargetLeaves.L79.groups,A811Component2TargetLeaves.L80.groups,A811Component2TargetLeaves.L81.groups,A811Component2TargetLeaves.L149.groups,A811Component2TargetLeaves.L150.groups,A811Component2TargetLeaves.L168.groups,A811Component2TargetLeaves.L169.groups,A811Component2TargetLeaves.L210.groups,A811Component2TargetLeaves.L221.groups,A811Component2TargetLeaves.L222.groups,A811Component2TargetLeaves.L261.groups,A811Component2TargetLeaves.L272.groups,A811Component2TargetLeaves.L273.groups,A811Component2TargetLeaves.L312.groups,A811Component2TargetLeaves.L323.groups,A811Component2TargetLeaves.L324.groups,A811Component2TargetLeaves.L363.groups,A811Component2TargetLeaves.L374.groups,A811Component2TargetLeaves.L375.groups,A811Component2TargetLeaves.L414.groups,A811Component2TargetLeaves.L425.groups,A811Component2TargetLeaves.L426.groups,A811Component2TargetLeaves.L465.groups,A811Component2TargetLeaves.L476.groups,A811Component2TargetLeaves.L477.groups,A811Component2TargetLeaves.L516.groups,A811Component2TargetLeaves.L527.groups,A811Component2TargetLeaves.L528.groups,A811Component2TargetLeaves.L567.groups,A811Component2TargetLeaves.L578.groups,A811Component2TargetLeaves.L579.groups,A811Component2TargetLeaves.L618.groups,A811Component2TargetLeaves.L629.groups,A811Component2TargetLeaves.L630.groups,A811Component2TargetLeaves.L669.groups,A811Component2TargetLeaves.L680.groups,A811Component2TargetLeaves.L681.groups,A811Component2TargetLeaves.L720.groups,A811Component2TargetLeaves.L731.groups,A811Component2TargetLeaves.L732.groups,A811Component2TargetLeaves.L771.groups]
def degreeBoxes : Fin 46 → Fin 2 → ℕ := ![![926,108],![0,0],![373,66],![0,0],![10,6],![944,116],![1,1],![360,58],![5,3],![11,8],![968,124],![339,50],![22,11],![1000,132],![310,42],![47,19],![1020,135],![280,36],![80,27],![1041,138],![245,30],![121,35],![1064,141],![205,24],![170,43],![1068,141],![181,21],![227,51],![1048,138],![155,18],![292,59],![1024,135],![126,15],![365,67],![996,132],![94,12],![446,75],![910,124],![92,12],![535,83],![814,116],![91,12],![632,91],![710,108],![90,12],![737,99]]
def expandedCircuit : Expr 92 := (.add (.add (.add (.mul (.mul (.add (.var 0) (.mul (.int (-1)) (.var 1))) (.add (.var 2) (.mul (.int (-1)) (.var 3)))) (.mul (.add (.var 4) (.mul (.int (-1)) (.var 5))) (.mul (.add (.var 6) (.mul (.int (-1)) (.var 7))) (.add (.var 8) (.mul (.int (-1)) (.var 9)))))) (.add (.mul (.mul (.add (.var 10) (.mul (.int (-1)) (.var 11))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 14) (.mul (.int (-1)) (.var 15))) (.mul (.add (.var 16) (.mul (.int (-1)) (.var 17))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 20) (.mul (.int (-1)) (.var 21))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 22) (.mul (.int (-1)) (.var 23))) (.mul (.add (.var 24) (.mul (.int (-1)) (.var 25))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))))) (.add (.add (.mul (.mul (.add (.var 26) (.mul (.int (-1)) (.var 27))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 28) (.mul (.int (-1)) (.var 29))) (.mul (.add (.var 30) (.mul (.int (-1)) (.var 31))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 32) (.mul (.int (-1)) (.var 33))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 34) (.mul (.int (-1)) (.var 35))) (.mul (.add (.var 36) (.mul (.int (-1)) (.var 37))) (.add (.var 18) (.mul (.int (-1)) (.var 19))))))) (.add (.mul (.mul (.add (.var 38) (.mul (.int (-1)) (.var 39))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 40) (.mul (.int (-1)) (.var 41))) (.mul (.add (.var 42) (.mul (.int (-1)) (.var 43))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 44) (.mul (.int (-1)) (.var 45))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 46) (.mul (.int (-1)) (.var 47))) (.mul (.add (.var 48) (.mul (.int (-1)) (.var 49))) (.add (.var 18) (.mul (.int (-1)) (.var 19))))))))) (.add (.add (.mul (.mul (.add (.var 50) (.mul (.int (-1)) (.var 51))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 52) (.mul (.int (-1)) (.var 53))) (.mul (.add (.var 54) (.mul (.int (-1)) (.var 55))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.add (.mul (.mul (.add (.var 56) (.mul (.int (-1)) (.var 57))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 58) (.mul (.int (-1)) (.var 59))) (.mul (.add (.var 60) (.mul (.int (-1)) (.var 61))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 62) (.mul (.int (-1)) (.var 63))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 64) (.mul (.int (-1)) (.var 65))) (.mul (.add (.var 66) (.mul (.int (-1)) (.var 67))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))))) (.add (.add (.mul (.mul (.add (.var 68) (.mul (.int (-1)) (.var 69))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 70) (.mul (.int (-1)) (.var 71))) (.mul (.add (.var 72) (.mul (.int (-1)) (.var 73))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 74) (.mul (.int (-1)) (.var 75))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 76) (.mul (.int (-1)) (.var 77))) (.mul (.add (.var 78) (.mul (.int (-1)) (.var 79))) (.add (.var 18) (.mul (.int (-1)) (.var 19))))))) (.add (.mul (.mul (.add (.var 80) (.mul (.int (-1)) (.var 81))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 82) (.mul (.int (-1)) (.var 83))) (.mul (.add (.var 84) (.mul (.int (-1)) (.var 85))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 86) (.mul (.int (-1)) (.var 87))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 88) (.mul (.int (-1)) (.var 89))) (.mul (.add (.var 90) (.mul (.int (-1)) (.var 91))) (.add (.var 18) (.mul (.int (-1)) (.var 19))))))))))
def signedCircuit : Expr 46 := (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.add (.mul (.mul (.var 5) (.var 6)) (.mul (.var 7) (.mul (.var 8) (.var 9)))) (.mul (.mul (.var 10) (.var 6)) (.mul (.var 11) (.mul (.var 12) (.var 9)))))) (.add (.add (.mul (.mul (.var 13) (.var 6)) (.mul (.var 14) (.mul (.var 15) (.var 9)))) (.mul (.mul (.var 16) (.var 6)) (.mul (.var 17) (.mul (.var 18) (.var 9))))) (.add (.mul (.mul (.var 19) (.var 6)) (.mul (.var 20) (.mul (.var 21) (.var 9)))) (.mul (.mul (.var 22) (.var 6)) (.mul (.var 23) (.mul (.var 24) (.var 9))))))) (.add (.add (.mul (.mul (.var 25) (.var 6)) (.mul (.var 26) (.mul (.var 27) (.var 9)))) (.add (.mul (.mul (.var 28) (.var 6)) (.mul (.var 29) (.mul (.var 30) (.var 9)))) (.mul (.mul (.var 31) (.var 6)) (.mul (.var 32) (.mul (.var 33) (.var 9)))))) (.add (.add (.mul (.mul (.var 34) (.var 6)) (.mul (.var 35) (.mul (.var 36) (.var 9)))) (.mul (.mul (.var 37) (.var 6)) (.mul (.var 38) (.mul (.var 39) (.var 9))))) (.add (.mul (.mul (.var 40) (.var 6)) (.mul (.var 41) (.mul (.var 42) (.var 9)))) (.mul (.mul (.var 43) (.var 6)) (.mul (.var 44) (.mul (.var 45) (.var 9))))))))

theorem packed_bindings : ∀ j, packedValues j = (unsignedPolynomials j).eval (2^167) := by
  intro j
  fin_cases j
  · exact A811Component2TargetPackedLeaves.L0.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L0.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L1.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L1.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L2.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L2.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L25.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L25.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L59.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L59.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L79.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L79.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L80.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L80.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L81.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L81.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L149.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L149.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L150.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L150.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L168.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L168.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L169.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L169.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L210.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L210.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L221.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L221.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L222.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L222.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L261.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L261.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L272.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L272.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L273.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L273.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L312.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L312.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L323.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L323.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L324.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L324.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L363.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L363.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L374.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L374.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L375.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L375.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L414.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L414.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L425.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L425.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L426.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L426.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L465.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L465.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L476.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L476.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L477.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L477.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L516.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L516.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L527.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L527.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L528.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L528.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L567.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L567.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L578.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L578.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L579.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L579.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L618.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L618.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L629.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L629.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L630.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L630.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L669.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L669.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L680.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L680.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L681.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L681.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L720.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L720.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L731.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L731.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L732.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L732.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L771.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L771.packedNegative_binding

theorem mass_bindings : ∀ j, (unsignedPolynomials j).eval 1 = masses j := by
  intro j
  fin_cases j
  · exact A811Component2TargetLeaves.L0.massPositive
  · exact A811Component2TargetLeaves.L0.massNegative
  · exact A811Component2TargetLeaves.L1.massPositive
  · exact A811Component2TargetLeaves.L1.massNegative
  · exact A811Component2TargetLeaves.L2.massPositive
  · exact A811Component2TargetLeaves.L2.massNegative
  · exact A811Component2TargetLeaves.L25.massPositive
  · exact A811Component2TargetLeaves.L25.massNegative
  · exact A811Component2TargetLeaves.L59.massPositive
  · exact A811Component2TargetLeaves.L59.massNegative
  · exact A811Component2TargetLeaves.L79.massPositive
  · exact A811Component2TargetLeaves.L79.massNegative
  · exact A811Component2TargetLeaves.L80.massPositive
  · exact A811Component2TargetLeaves.L80.massNegative
  · exact A811Component2TargetLeaves.L81.massPositive
  · exact A811Component2TargetLeaves.L81.massNegative
  · exact A811Component2TargetLeaves.L149.massPositive
  · exact A811Component2TargetLeaves.L149.massNegative
  · exact A811Component2TargetLeaves.L150.massPositive
  · exact A811Component2TargetLeaves.L150.massNegative
  · exact A811Component2TargetLeaves.L168.massPositive
  · exact A811Component2TargetLeaves.L168.massNegative
  · exact A811Component2TargetLeaves.L169.massPositive
  · exact A811Component2TargetLeaves.L169.massNegative
  · exact A811Component2TargetLeaves.L210.massPositive
  · exact A811Component2TargetLeaves.L210.massNegative
  · exact A811Component2TargetLeaves.L221.massPositive
  · exact A811Component2TargetLeaves.L221.massNegative
  · exact A811Component2TargetLeaves.L222.massPositive
  · exact A811Component2TargetLeaves.L222.massNegative
  · exact A811Component2TargetLeaves.L261.massPositive
  · exact A811Component2TargetLeaves.L261.massNegative
  · exact A811Component2TargetLeaves.L272.massPositive
  · exact A811Component2TargetLeaves.L272.massNegative
  · exact A811Component2TargetLeaves.L273.massPositive
  · exact A811Component2TargetLeaves.L273.massNegative
  · exact A811Component2TargetLeaves.L312.massPositive
  · exact A811Component2TargetLeaves.L312.massNegative
  · exact A811Component2TargetLeaves.L323.massPositive
  · exact A811Component2TargetLeaves.L323.massNegative
  · exact A811Component2TargetLeaves.L324.massPositive
  · exact A811Component2TargetLeaves.L324.massNegative
  · exact A811Component2TargetLeaves.L363.massPositive
  · exact A811Component2TargetLeaves.L363.massNegative
  · exact A811Component2TargetLeaves.L374.massPositive
  · exact A811Component2TargetLeaves.L374.massNegative
  · exact A811Component2TargetLeaves.L375.massPositive
  · exact A811Component2TargetLeaves.L375.massNegative
  · exact A811Component2TargetLeaves.L414.massPositive
  · exact A811Component2TargetLeaves.L414.massNegative
  · exact A811Component2TargetLeaves.L425.massPositive
  · exact A811Component2TargetLeaves.L425.massNegative
  · exact A811Component2TargetLeaves.L426.massPositive
  · exact A811Component2TargetLeaves.L426.massNegative
  · exact A811Component2TargetLeaves.L465.massPositive
  · exact A811Component2TargetLeaves.L465.massNegative
  · exact A811Component2TargetLeaves.L476.massPositive
  · exact A811Component2TargetLeaves.L476.massNegative
  · exact A811Component2TargetLeaves.L477.massPositive
  · exact A811Component2TargetLeaves.L477.massNegative
  · exact A811Component2TargetLeaves.L516.massPositive
  · exact A811Component2TargetLeaves.L516.massNegative
  · exact A811Component2TargetLeaves.L527.massPositive
  · exact A811Component2TargetLeaves.L527.massNegative
  · exact A811Component2TargetLeaves.L528.massPositive
  · exact A811Component2TargetLeaves.L528.massNegative
  · exact A811Component2TargetLeaves.L567.massPositive
  · exact A811Component2TargetLeaves.L567.massNegative
  · exact A811Component2TargetLeaves.L578.massPositive
  · exact A811Component2TargetLeaves.L578.massNegative
  · exact A811Component2TargetLeaves.L579.massPositive
  · exact A811Component2TargetLeaves.L579.massNegative
  · exact A811Component2TargetLeaves.L618.massPositive
  · exact A811Component2TargetLeaves.L618.massNegative
  · exact A811Component2TargetLeaves.L629.massPositive
  · exact A811Component2TargetLeaves.L629.massNegative
  · exact A811Component2TargetLeaves.L630.massPositive
  · exact A811Component2TargetLeaves.L630.massNegative
  · exact A811Component2TargetLeaves.L669.massPositive
  · exact A811Component2TargetLeaves.L669.massNegative
  · exact A811Component2TargetLeaves.L680.massPositive
  · exact A811Component2TargetLeaves.L680.massNegative
  · exact A811Component2TargetLeaves.L681.massPositive
  · exact A811Component2TargetLeaves.L681.massNegative
  · exact A811Component2TargetLeaves.L720.massPositive
  · exact A811Component2TargetLeaves.L720.massNegative
  · exact A811Component2TargetLeaves.L731.massPositive
  · exact A811Component2TargetLeaves.L731.massNegative
  · exact A811Component2TargetLeaves.L732.massPositive
  · exact A811Component2TargetLeaves.L732.massNegative
  · exact A811Component2TargetLeaves.L771.massPositive
  · exact A811Component2TargetLeaves.L771.massNegative

theorem coefficient_budget : bound (fun j => (unsignedPolynomials j).eval 1) expandedCircuit ≤ 11731344089338889045049474597433306046589903568896 := by
  rw [funext mass_bindings]
  decide

theorem packed_check : digitsCheck (2^167) (2^167) 0
    (fastParts packedValues expandedCircuit).1 (fastParts packedValues expandedCircuit).2 = true := by decide

theorem expanded_polynomial_zero :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit = 0 :=
  zero_of_supplied_checks unsignedPolynomials expandedCircuit (2^167) 11731344089338889045049474597433306046589903568896
    packedValues packed_bindings coefficient_budget (by decide) [2^167]
    (by simp) (by decide) 0 (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact packed_check)

theorem signed_binding :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit =
      eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1553 (signedGroups j)) signedCircuit := by
  change ((((((A811Component2TargetLeaves.L0.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L0.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L1.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L1.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L2.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L2.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L25.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L25.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L59.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L59.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811Component2TargetLeaves.L79.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L79.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L81.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L81.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L149.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L149.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L168.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L168.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L169.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L169.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L210.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L210.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811Component2TargetLeaves.L221.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L221.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L222.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L222.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L261.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L261.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L272.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L272.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L273.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L273.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L312.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L312.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811Component2TargetLeaves.L323.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L323.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L324.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L324.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L363.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L363.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L374.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L374.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L375.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L375.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L414.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L414.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ)))))))) + (((((A811Component2TargetLeaves.L425.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L425.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L426.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L426.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L465.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L465.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811Component2TargetLeaves.L476.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L476.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L477.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L477.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L516.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L516.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L527.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L527.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L528.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L528.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L567.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L567.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811Component2TargetLeaves.L578.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L578.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L579.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L579.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L618.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L618.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L629.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L629.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L630.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L630.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L669.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L669.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811Component2TargetLeaves.L680.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L680.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L681.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L681.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L720.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L720.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L731.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L731.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L732.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L732.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L771.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L771.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L150.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L150.polynomialNegative.map (Nat.castRingHom ℤ))))))))) = ((((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L0.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L1.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L2.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L25.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L59.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L79.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L81.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L149.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L168.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L169.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L210.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L221.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L222.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L261.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L272.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L273.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L312.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L323.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L324.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L363.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L374.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L375.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L414.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups))))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L425.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L426.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L465.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L476.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L477.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L516.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L527.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L528.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L567.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L578.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L579.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L618.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L629.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L630.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L669.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L680.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L681.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L720.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L731.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L732.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L771.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L150.groups))))))))
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, ← A811Component2TargetLeaves.L0.signed_binding, ← A811Component2TargetLeaves.L1.signed_binding, ← A811Component2TargetLeaves.L2.signed_binding, ← A811Component2TargetLeaves.L25.signed_binding, ← A811Component2TargetLeaves.L59.signed_binding, ← A811Component2TargetLeaves.L79.signed_binding, ← A811Component2TargetLeaves.L80.signed_binding, ← A811Component2TargetLeaves.L81.signed_binding, ← A811Component2TargetLeaves.L149.signed_binding, ← A811Component2TargetLeaves.L150.signed_binding, ← A811Component2TargetLeaves.L168.signed_binding, ← A811Component2TargetLeaves.L169.signed_binding, ← A811Component2TargetLeaves.L210.signed_binding, ← A811Component2TargetLeaves.L221.signed_binding, ← A811Component2TargetLeaves.L222.signed_binding, ← A811Component2TargetLeaves.L261.signed_binding, ← A811Component2TargetLeaves.L272.signed_binding, ← A811Component2TargetLeaves.L273.signed_binding, ← A811Component2TargetLeaves.L312.signed_binding, ← A811Component2TargetLeaves.L323.signed_binding, ← A811Component2TargetLeaves.L324.signed_binding, ← A811Component2TargetLeaves.L363.signed_binding, ← A811Component2TargetLeaves.L374.signed_binding, ← A811Component2TargetLeaves.L375.signed_binding, ← A811Component2TargetLeaves.L414.signed_binding, ← A811Component2TargetLeaves.L425.signed_binding, ← A811Component2TargetLeaves.L426.signed_binding, ← A811Component2TargetLeaves.L465.signed_binding, ← A811Component2TargetLeaves.L476.signed_binding, ← A811Component2TargetLeaves.L477.signed_binding, ← A811Component2TargetLeaves.L516.signed_binding, ← A811Component2TargetLeaves.L527.signed_binding, ← A811Component2TargetLeaves.L528.signed_binding, ← A811Component2TargetLeaves.L567.signed_binding, ← A811Component2TargetLeaves.L578.signed_binding, ← A811Component2TargetLeaves.L579.signed_binding, ← A811Component2TargetLeaves.L618.signed_binding, ← A811Component2TargetLeaves.L629.signed_binding, ← A811Component2TargetLeaves.L630.signed_binding, ← A811Component2TargetLeaves.L669.signed_binding, ← A811Component2TargetLeaves.L680.signed_binding, ← A811Component2TargetLeaves.L681.signed_binding, ← A811Component2TargetLeaves.L720.signed_binding, ← A811Component2TargetLeaves.L731.signed_binding, ← A811Component2TargetLeaves.L732.signed_binding, ← A811Component2TargetLeaves.L771.signed_binding]

theorem signed_packed_zero :
    eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1553 (signedGroups j)) signedCircuit = 0 := by
  rw [← signed_binding]
  exact expanded_polynomial_zero

theorem leaf_degrees : ∀ j i, (Recon.SparseBivariateCircuit.denote (signedGroups j)).degreeOf i ≤ degreeBoxes j i := by
  intro j
  fin_cases j
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L0.degreeW
    · exact A811Component2TargetLeaves.L0.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L1.degreeW
    · exact A811Component2TargetLeaves.L1.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L2.degreeW
    · exact A811Component2TargetLeaves.L2.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L25.degreeW
    · exact A811Component2TargetLeaves.L25.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L59.degreeW
    · exact A811Component2TargetLeaves.L59.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L79.degreeW
    · exact A811Component2TargetLeaves.L79.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L80.degreeW
    · exact A811Component2TargetLeaves.L80.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L81.degreeW
    · exact A811Component2TargetLeaves.L81.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L149.degreeW
    · exact A811Component2TargetLeaves.L149.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L150.degreeW
    · exact A811Component2TargetLeaves.L150.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L168.degreeW
    · exact A811Component2TargetLeaves.L168.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L169.degreeW
    · exact A811Component2TargetLeaves.L169.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L210.degreeW
    · exact A811Component2TargetLeaves.L210.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L221.degreeW
    · exact A811Component2TargetLeaves.L221.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L222.degreeW
    · exact A811Component2TargetLeaves.L222.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L261.degreeW
    · exact A811Component2TargetLeaves.L261.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L272.degreeW
    · exact A811Component2TargetLeaves.L272.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L273.degreeW
    · exact A811Component2TargetLeaves.L273.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L312.degreeW
    · exact A811Component2TargetLeaves.L312.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L323.degreeW
    · exact A811Component2TargetLeaves.L323.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L324.degreeW
    · exact A811Component2TargetLeaves.L324.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L363.degreeW
    · exact A811Component2TargetLeaves.L363.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L374.degreeW
    · exact A811Component2TargetLeaves.L374.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L375.degreeW
    · exact A811Component2TargetLeaves.L375.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L414.degreeW
    · exact A811Component2TargetLeaves.L414.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L425.degreeW
    · exact A811Component2TargetLeaves.L425.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L426.degreeW
    · exact A811Component2TargetLeaves.L426.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L465.degreeW
    · exact A811Component2TargetLeaves.L465.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L476.degreeW
    · exact A811Component2TargetLeaves.L476.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L477.degreeW
    · exact A811Component2TargetLeaves.L477.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L516.degreeW
    · exact A811Component2TargetLeaves.L516.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L527.degreeW
    · exact A811Component2TargetLeaves.L527.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L528.degreeW
    · exact A811Component2TargetLeaves.L528.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L567.degreeW
    · exact A811Component2TargetLeaves.L567.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L578.degreeW
    · exact A811Component2TargetLeaves.L578.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L579.degreeW
    · exact A811Component2TargetLeaves.L579.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L618.degreeW
    · exact A811Component2TargetLeaves.L618.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L629.degreeW
    · exact A811Component2TargetLeaves.L629.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L630.degreeW
    · exact A811Component2TargetLeaves.L630.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L669.degreeW
    · exact A811Component2TargetLeaves.L669.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L680.degreeW
    · exact A811Component2TargetLeaves.L680.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L681.degreeW
    · exact A811Component2TargetLeaves.L681.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L720.degreeW
    · exact A811Component2TargetLeaves.L720.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L731.degreeW
    · exact A811Component2TargetLeaves.L731.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L732.degreeW
    · exact A811Component2TargetLeaves.L732.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L771.degreeW
    · exact A811Component2TargetLeaves.L771.degreeH

theorem symbolic_zero :
    eval (fun j => Recon.SparseBivariateCircuit.denote (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.zero_of_packed signedGroups signedCircuit 1552
    (by decide) degreeBoxes leaf_degrees (by decide) signed_packed_zero

theorem symbolic_value_zero {R : Type*} [CommRing R] (W H : R) :
    eval (fun j => Recon.SparseBivariateCircuit.value W H (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.value_zero_of_symbolic_zero signedGroups signedCircuit symbolic_zero W H

#print axioms symbolic_zero
#print axioms symbolic_value_zero
end JonesRec.Ore.Check.Ann.A811Component2TargetPackedCondition49
