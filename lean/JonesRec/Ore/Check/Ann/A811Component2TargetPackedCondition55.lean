import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B0
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B64
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B72
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B80
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B160
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B168
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B216
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B264
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B272
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B312
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B320
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B368
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B416
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B424
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B464
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B472
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B520
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B528
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B568
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B576
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B624
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B672
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B680
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B720
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B728
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B776
import JonesRec.Recon.SuppliedPolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Scalar target condition 55, using the exact signed coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
This certifies one cleared symbolic scalar condition, not source-reduction
provenance, denominator regularity, full-state matching or Jones AnnAll. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetPackedCondition55
open Recon.PolynomialCircuit Recon.SuppliedPolynomialCircuit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def unsignedPolynomials : Fin 92 → Polynomial ℕ := ![A811Component2TargetLeaves.L0.polynomialPositive,A811Component2TargetLeaves.L0.polynomialNegative,A811Component2TargetLeaves.L1.polynomialPositive,A811Component2TargetLeaves.L1.polynomialNegative,A811Component2TargetLeaves.L2.polynomialPositive,A811Component2TargetLeaves.L2.polynomialNegative,A811Component2TargetLeaves.L69.polynomialPositive,A811Component2TargetLeaves.L69.polynomialNegative,A811Component2TargetLeaves.L70.polynomialPositive,A811Component2TargetLeaves.L70.polynomialNegative,A811Component2TargetLeaves.L79.polynomialPositive,A811Component2TargetLeaves.L79.polynomialNegative,A811Component2TargetLeaves.L80.polynomialPositive,A811Component2TargetLeaves.L80.polynomialNegative,A811Component2TargetLeaves.L81.polynomialPositive,A811Component2TargetLeaves.L81.polynomialNegative,A811Component2TargetLeaves.L160.polynomialPositive,A811Component2TargetLeaves.L160.polynomialNegative,A811Component2TargetLeaves.L161.polynomialPositive,A811Component2TargetLeaves.L161.polynomialNegative,A811Component2TargetLeaves.L168.polynomialPositive,A811Component2TargetLeaves.L168.polynomialNegative,A811Component2TargetLeaves.L169.polynomialPositive,A811Component2TargetLeaves.L169.polynomialNegative,A811Component2TargetLeaves.L216.polynomialPositive,A811Component2TargetLeaves.L216.polynomialNegative,A811Component2TargetLeaves.L221.polynomialPositive,A811Component2TargetLeaves.L221.polynomialNegative,A811Component2TargetLeaves.L222.polynomialPositive,A811Component2TargetLeaves.L222.polynomialNegative,A811Component2TargetLeaves.L267.polynomialPositive,A811Component2TargetLeaves.L267.polynomialNegative,A811Component2TargetLeaves.L272.polynomialPositive,A811Component2TargetLeaves.L272.polynomialNegative,A811Component2TargetLeaves.L273.polynomialPositive,A811Component2TargetLeaves.L273.polynomialNegative,A811Component2TargetLeaves.L318.polynomialPositive,A811Component2TargetLeaves.L318.polynomialNegative,A811Component2TargetLeaves.L323.polynomialPositive,A811Component2TargetLeaves.L323.polynomialNegative,A811Component2TargetLeaves.L324.polynomialPositive,A811Component2TargetLeaves.L324.polynomialNegative,A811Component2TargetLeaves.L369.polynomialPositive,A811Component2TargetLeaves.L369.polynomialNegative,A811Component2TargetLeaves.L374.polynomialPositive,A811Component2TargetLeaves.L374.polynomialNegative,A811Component2TargetLeaves.L375.polynomialPositive,A811Component2TargetLeaves.L375.polynomialNegative,A811Component2TargetLeaves.L420.polynomialPositive,A811Component2TargetLeaves.L420.polynomialNegative,A811Component2TargetLeaves.L425.polynomialPositive,A811Component2TargetLeaves.L425.polynomialNegative,A811Component2TargetLeaves.L426.polynomialPositive,A811Component2TargetLeaves.L426.polynomialNegative,A811Component2TargetLeaves.L471.polynomialPositive,A811Component2TargetLeaves.L471.polynomialNegative,A811Component2TargetLeaves.L476.polynomialPositive,A811Component2TargetLeaves.L476.polynomialNegative,A811Component2TargetLeaves.L477.polynomialPositive,A811Component2TargetLeaves.L477.polynomialNegative,A811Component2TargetLeaves.L522.polynomialPositive,A811Component2TargetLeaves.L522.polynomialNegative,A811Component2TargetLeaves.L527.polynomialPositive,A811Component2TargetLeaves.L527.polynomialNegative,A811Component2TargetLeaves.L528.polynomialPositive,A811Component2TargetLeaves.L528.polynomialNegative,A811Component2TargetLeaves.L573.polynomialPositive,A811Component2TargetLeaves.L573.polynomialNegative,A811Component2TargetLeaves.L578.polynomialPositive,A811Component2TargetLeaves.L578.polynomialNegative,A811Component2TargetLeaves.L579.polynomialPositive,A811Component2TargetLeaves.L579.polynomialNegative,A811Component2TargetLeaves.L624.polynomialPositive,A811Component2TargetLeaves.L624.polynomialNegative,A811Component2TargetLeaves.L629.polynomialPositive,A811Component2TargetLeaves.L629.polynomialNegative,A811Component2TargetLeaves.L630.polynomialPositive,A811Component2TargetLeaves.L630.polynomialNegative,A811Component2TargetLeaves.L675.polynomialPositive,A811Component2TargetLeaves.L675.polynomialNegative,A811Component2TargetLeaves.L680.polynomialPositive,A811Component2TargetLeaves.L680.polynomialNegative,A811Component2TargetLeaves.L681.polynomialPositive,A811Component2TargetLeaves.L681.polynomialNegative,A811Component2TargetLeaves.L726.polynomialPositive,A811Component2TargetLeaves.L726.polynomialNegative,A811Component2TargetLeaves.L731.polynomialPositive,A811Component2TargetLeaves.L731.polynomialNegative,A811Component2TargetLeaves.L732.polynomialPositive,A811Component2TargetLeaves.L732.polynomialNegative,A811Component2TargetLeaves.L777.polynomialPositive,A811Component2TargetLeaves.L777.polynomialNegative]
noncomputable def packedValues : Fin 92 → ℕ := ![A811Component2TargetPackedLeaves.L0.packedPositive,A811Component2TargetPackedLeaves.L0.packedNegative,A811Component2TargetPackedLeaves.L1.packedPositive,A811Component2TargetPackedLeaves.L1.packedNegative,A811Component2TargetPackedLeaves.L2.packedPositive,A811Component2TargetPackedLeaves.L2.packedNegative,A811Component2TargetPackedLeaves.L69.packedPositive,A811Component2TargetPackedLeaves.L69.packedNegative,A811Component2TargetPackedLeaves.L70.packedPositive,A811Component2TargetPackedLeaves.L70.packedNegative,A811Component2TargetPackedLeaves.L79.packedPositive,A811Component2TargetPackedLeaves.L79.packedNegative,A811Component2TargetPackedLeaves.L80.packedPositive,A811Component2TargetPackedLeaves.L80.packedNegative,A811Component2TargetPackedLeaves.L81.packedPositive,A811Component2TargetPackedLeaves.L81.packedNegative,A811Component2TargetPackedLeaves.L160.packedPositive,A811Component2TargetPackedLeaves.L160.packedNegative,A811Component2TargetPackedLeaves.L161.packedPositive,A811Component2TargetPackedLeaves.L161.packedNegative,A811Component2TargetPackedLeaves.L168.packedPositive,A811Component2TargetPackedLeaves.L168.packedNegative,A811Component2TargetPackedLeaves.L169.packedPositive,A811Component2TargetPackedLeaves.L169.packedNegative,A811Component2TargetPackedLeaves.L216.packedPositive,A811Component2TargetPackedLeaves.L216.packedNegative,A811Component2TargetPackedLeaves.L221.packedPositive,A811Component2TargetPackedLeaves.L221.packedNegative,A811Component2TargetPackedLeaves.L222.packedPositive,A811Component2TargetPackedLeaves.L222.packedNegative,A811Component2TargetPackedLeaves.L267.packedPositive,A811Component2TargetPackedLeaves.L267.packedNegative,A811Component2TargetPackedLeaves.L272.packedPositive,A811Component2TargetPackedLeaves.L272.packedNegative,A811Component2TargetPackedLeaves.L273.packedPositive,A811Component2TargetPackedLeaves.L273.packedNegative,A811Component2TargetPackedLeaves.L318.packedPositive,A811Component2TargetPackedLeaves.L318.packedNegative,A811Component2TargetPackedLeaves.L323.packedPositive,A811Component2TargetPackedLeaves.L323.packedNegative,A811Component2TargetPackedLeaves.L324.packedPositive,A811Component2TargetPackedLeaves.L324.packedNegative,A811Component2TargetPackedLeaves.L369.packedPositive,A811Component2TargetPackedLeaves.L369.packedNegative,A811Component2TargetPackedLeaves.L374.packedPositive,A811Component2TargetPackedLeaves.L374.packedNegative,A811Component2TargetPackedLeaves.L375.packedPositive,A811Component2TargetPackedLeaves.L375.packedNegative,A811Component2TargetPackedLeaves.L420.packedPositive,A811Component2TargetPackedLeaves.L420.packedNegative,A811Component2TargetPackedLeaves.L425.packedPositive,A811Component2TargetPackedLeaves.L425.packedNegative,A811Component2TargetPackedLeaves.L426.packedPositive,A811Component2TargetPackedLeaves.L426.packedNegative,A811Component2TargetPackedLeaves.L471.packedPositive,A811Component2TargetPackedLeaves.L471.packedNegative,A811Component2TargetPackedLeaves.L476.packedPositive,A811Component2TargetPackedLeaves.L476.packedNegative,A811Component2TargetPackedLeaves.L477.packedPositive,A811Component2TargetPackedLeaves.L477.packedNegative,A811Component2TargetPackedLeaves.L522.packedPositive,A811Component2TargetPackedLeaves.L522.packedNegative,A811Component2TargetPackedLeaves.L527.packedPositive,A811Component2TargetPackedLeaves.L527.packedNegative,A811Component2TargetPackedLeaves.L528.packedPositive,A811Component2TargetPackedLeaves.L528.packedNegative,A811Component2TargetPackedLeaves.L573.packedPositive,A811Component2TargetPackedLeaves.L573.packedNegative,A811Component2TargetPackedLeaves.L578.packedPositive,A811Component2TargetPackedLeaves.L578.packedNegative,A811Component2TargetPackedLeaves.L579.packedPositive,A811Component2TargetPackedLeaves.L579.packedNegative,A811Component2TargetPackedLeaves.L624.packedPositive,A811Component2TargetPackedLeaves.L624.packedNegative,A811Component2TargetPackedLeaves.L629.packedPositive,A811Component2TargetPackedLeaves.L629.packedNegative,A811Component2TargetPackedLeaves.L630.packedPositive,A811Component2TargetPackedLeaves.L630.packedNegative,A811Component2TargetPackedLeaves.L675.packedPositive,A811Component2TargetPackedLeaves.L675.packedNegative,A811Component2TargetPackedLeaves.L680.packedPositive,A811Component2TargetPackedLeaves.L680.packedNegative,A811Component2TargetPackedLeaves.L681.packedPositive,A811Component2TargetPackedLeaves.L681.packedNegative,A811Component2TargetPackedLeaves.L726.packedPositive,A811Component2TargetPackedLeaves.L726.packedNegative,A811Component2TargetPackedLeaves.L731.packedPositive,A811Component2TargetPackedLeaves.L731.packedNegative,A811Component2TargetPackedLeaves.L732.packedPositive,A811Component2TargetPackedLeaves.L732.packedNegative,A811Component2TargetPackedLeaves.L777.packedPositive,A811Component2TargetPackedLeaves.L777.packedNegative]
def masses : Fin 92 → ℕ := ![2210378005665743781884,2210378005665743781884,1,0,4096,4096,2,2,4,4,249745844524560627065660,249745844524560627065660,1,1,2048,2048,2,2,4,4,9293064011396412503717526,9293064011396412503717526,2048,2048,137,137,171241555570843447790952179,171241555570843447790952179,2048,2048,2872,2872,1491428906064758973886230580,1491428906064758973886230580,2048,2048,79401,79401,5331060356139515994973786715,5331060356139515994973786715,2048,2048,2736961,2736961,5845633078544389022159308612,5845633078544389022159308612,2048,2048,111625023,111625023,5845633078544389022159308612,5845633078544389022159308612,2048,2048,4955555716,4955555716,5331060356139515994973786715,5331060356139515994973786715,2048,2048,232142342087,232142342087,1491428906064758973886230580,1491428906064758973886230580,2048,2048,11271782093002,11271782093002,171241555570843447790952179,171241555570843447790952179,2048,2048,561204424538225,561204424538225,9293064011396412503717526,9293064011396412503717526,2048,2048,28498249240369838,28498249240369838,249745844524560627065660,249745844524560627065660,2048,2048,1470376275409916954,1470376275409916954,2210378005665743781884,2210378005665743781884,2048,2048,76880370504335021429,76880370504335021429]
def signedGroups : Fin 46 → List (ℕ × List (ℕ × ℤ)) := ![A811Component2TargetLeaves.L0.groups,A811Component2TargetLeaves.L1.groups,A811Component2TargetLeaves.L2.groups,A811Component2TargetLeaves.L69.groups,A811Component2TargetLeaves.L70.groups,A811Component2TargetLeaves.L79.groups,A811Component2TargetLeaves.L80.groups,A811Component2TargetLeaves.L81.groups,A811Component2TargetLeaves.L160.groups,A811Component2TargetLeaves.L161.groups,A811Component2TargetLeaves.L168.groups,A811Component2TargetLeaves.L169.groups,A811Component2TargetLeaves.L216.groups,A811Component2TargetLeaves.L221.groups,A811Component2TargetLeaves.L222.groups,A811Component2TargetLeaves.L267.groups,A811Component2TargetLeaves.L272.groups,A811Component2TargetLeaves.L273.groups,A811Component2TargetLeaves.L318.groups,A811Component2TargetLeaves.L323.groups,A811Component2TargetLeaves.L324.groups,A811Component2TargetLeaves.L369.groups,A811Component2TargetLeaves.L374.groups,A811Component2TargetLeaves.L375.groups,A811Component2TargetLeaves.L420.groups,A811Component2TargetLeaves.L425.groups,A811Component2TargetLeaves.L426.groups,A811Component2TargetLeaves.L471.groups,A811Component2TargetLeaves.L476.groups,A811Component2TargetLeaves.L477.groups,A811Component2TargetLeaves.L522.groups,A811Component2TargetLeaves.L527.groups,A811Component2TargetLeaves.L528.groups,A811Component2TargetLeaves.L573.groups,A811Component2TargetLeaves.L578.groups,A811Component2TargetLeaves.L579.groups,A811Component2TargetLeaves.L624.groups,A811Component2TargetLeaves.L629.groups,A811Component2TargetLeaves.L630.groups,A811Component2TargetLeaves.L675.groups,A811Component2TargetLeaves.L680.groups,A811Component2TargetLeaves.L681.groups,A811Component2TargetLeaves.L726.groups,A811Component2TargetLeaves.L731.groups,A811Component2TargetLeaves.L732.groups,A811Component2TargetLeaves.L777.groups]
def degreeBoxes : Fin 46 → Fin 2 → ℕ := ![![926,108],![0,0],![373,66],![3,1],![8,6],![944,116],![1,1],![360,58],![3,1],![9,8],![968,124],![339,50],![20,9],![1000,132],![310,42],![45,17],![1020,135],![280,36],![78,25],![1041,138],![245,30],![119,33],![1064,141],![205,24],![168,41],![1068,141],![181,21],![225,49],![1048,138],![155,18],![290,57],![1024,135],![126,15],![363,65],![996,132],![94,12],![444,73],![910,124],![92,12],![533,81],![814,116],![91,12],![630,89],![710,108],![90,12],![735,97]]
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
  · exact A811Component2TargetPackedLeaves.L69.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L69.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L70.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L70.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L79.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L79.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L80.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L80.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L81.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L81.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L160.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L160.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L161.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L161.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L168.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L168.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L169.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L169.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L216.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L216.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L221.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L221.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L222.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L222.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L267.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L267.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L272.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L272.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L273.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L273.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L318.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L318.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L323.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L323.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L324.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L324.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L369.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L369.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L374.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L374.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L375.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L375.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L420.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L420.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L425.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L425.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L426.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L426.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L471.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L471.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L476.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L476.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L477.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L477.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L522.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L522.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L527.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L527.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L528.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L528.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L573.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L573.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L578.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L578.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L579.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L579.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L624.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L624.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L629.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L629.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L630.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L630.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L675.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L675.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L680.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L680.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L681.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L681.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L726.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L726.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L731.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L731.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L732.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L732.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L777.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L777.packedNegative_binding

theorem mass_bindings : ∀ j, (unsignedPolynomials j).eval 1 = masses j := by
  intro j
  fin_cases j
  · exact A811Component2TargetLeaves.L0.massPositive
  · exact A811Component2TargetLeaves.L0.massNegative
  · exact A811Component2TargetLeaves.L1.massPositive
  · exact A811Component2TargetLeaves.L1.massNegative
  · exact A811Component2TargetLeaves.L2.massPositive
  · exact A811Component2TargetLeaves.L2.massNegative
  · exact A811Component2TargetLeaves.L69.massPositive
  · exact A811Component2TargetLeaves.L69.massNegative
  · exact A811Component2TargetLeaves.L70.massPositive
  · exact A811Component2TargetLeaves.L70.massNegative
  · exact A811Component2TargetLeaves.L79.massPositive
  · exact A811Component2TargetLeaves.L79.massNegative
  · exact A811Component2TargetLeaves.L80.massPositive
  · exact A811Component2TargetLeaves.L80.massNegative
  · exact A811Component2TargetLeaves.L81.massPositive
  · exact A811Component2TargetLeaves.L81.massNegative
  · exact A811Component2TargetLeaves.L160.massPositive
  · exact A811Component2TargetLeaves.L160.massNegative
  · exact A811Component2TargetLeaves.L161.massPositive
  · exact A811Component2TargetLeaves.L161.massNegative
  · exact A811Component2TargetLeaves.L168.massPositive
  · exact A811Component2TargetLeaves.L168.massNegative
  · exact A811Component2TargetLeaves.L169.massPositive
  · exact A811Component2TargetLeaves.L169.massNegative
  · exact A811Component2TargetLeaves.L216.massPositive
  · exact A811Component2TargetLeaves.L216.massNegative
  · exact A811Component2TargetLeaves.L221.massPositive
  · exact A811Component2TargetLeaves.L221.massNegative
  · exact A811Component2TargetLeaves.L222.massPositive
  · exact A811Component2TargetLeaves.L222.massNegative
  · exact A811Component2TargetLeaves.L267.massPositive
  · exact A811Component2TargetLeaves.L267.massNegative
  · exact A811Component2TargetLeaves.L272.massPositive
  · exact A811Component2TargetLeaves.L272.massNegative
  · exact A811Component2TargetLeaves.L273.massPositive
  · exact A811Component2TargetLeaves.L273.massNegative
  · exact A811Component2TargetLeaves.L318.massPositive
  · exact A811Component2TargetLeaves.L318.massNegative
  · exact A811Component2TargetLeaves.L323.massPositive
  · exact A811Component2TargetLeaves.L323.massNegative
  · exact A811Component2TargetLeaves.L324.massPositive
  · exact A811Component2TargetLeaves.L324.massNegative
  · exact A811Component2TargetLeaves.L369.massPositive
  · exact A811Component2TargetLeaves.L369.massNegative
  · exact A811Component2TargetLeaves.L374.massPositive
  · exact A811Component2TargetLeaves.L374.massNegative
  · exact A811Component2TargetLeaves.L375.massPositive
  · exact A811Component2TargetLeaves.L375.massNegative
  · exact A811Component2TargetLeaves.L420.massPositive
  · exact A811Component2TargetLeaves.L420.massNegative
  · exact A811Component2TargetLeaves.L425.massPositive
  · exact A811Component2TargetLeaves.L425.massNegative
  · exact A811Component2TargetLeaves.L426.massPositive
  · exact A811Component2TargetLeaves.L426.massNegative
  · exact A811Component2TargetLeaves.L471.massPositive
  · exact A811Component2TargetLeaves.L471.massNegative
  · exact A811Component2TargetLeaves.L476.massPositive
  · exact A811Component2TargetLeaves.L476.massNegative
  · exact A811Component2TargetLeaves.L477.massPositive
  · exact A811Component2TargetLeaves.L477.massNegative
  · exact A811Component2TargetLeaves.L522.massPositive
  · exact A811Component2TargetLeaves.L522.massNegative
  · exact A811Component2TargetLeaves.L527.massPositive
  · exact A811Component2TargetLeaves.L527.massNegative
  · exact A811Component2TargetLeaves.L528.massPositive
  · exact A811Component2TargetLeaves.L528.massNegative
  · exact A811Component2TargetLeaves.L573.massPositive
  · exact A811Component2TargetLeaves.L573.massNegative
  · exact A811Component2TargetLeaves.L578.massPositive
  · exact A811Component2TargetLeaves.L578.massNegative
  · exact A811Component2TargetLeaves.L579.massPositive
  · exact A811Component2TargetLeaves.L579.massNegative
  · exact A811Component2TargetLeaves.L624.massPositive
  · exact A811Component2TargetLeaves.L624.massNegative
  · exact A811Component2TargetLeaves.L629.massPositive
  · exact A811Component2TargetLeaves.L629.massNegative
  · exact A811Component2TargetLeaves.L630.massPositive
  · exact A811Component2TargetLeaves.L630.massNegative
  · exact A811Component2TargetLeaves.L675.massPositive
  · exact A811Component2TargetLeaves.L675.massNegative
  · exact A811Component2TargetLeaves.L680.massPositive
  · exact A811Component2TargetLeaves.L680.massNegative
  · exact A811Component2TargetLeaves.L681.massPositive
  · exact A811Component2TargetLeaves.L681.massNegative
  · exact A811Component2TargetLeaves.L726.massPositive
  · exact A811Component2TargetLeaves.L726.massNegative
  · exact A811Component2TargetLeaves.L731.massPositive
  · exact A811Component2TargetLeaves.L731.massNegative
  · exact A811Component2TargetLeaves.L732.massPositive
  · exact A811Component2TargetLeaves.L732.massNegative
  · exact A811Component2TargetLeaves.L777.massPositive
  · exact A811Component2TargetLeaves.L777.massNegative

theorem coefficient_budget : bound (fun j => (unsignedPolynomials j).eval 1) expandedCircuit ≤ 240168699119115647601183492357851391963825438720 := by
  rw [funext mass_bindings]
  decide

theorem packed_check : digitsCheck (2^167) (2^167) 0
    (fastParts packedValues expandedCircuit).1 (fastParts packedValues expandedCircuit).2 = true := by decide

theorem expanded_polynomial_zero :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit = 0 :=
  zero_of_supplied_checks unsignedPolynomials expandedCircuit (2^167) 240168699119115647601183492357851391963825438720
    packedValues packed_bindings coefficient_budget (by decide) [2^167]
    (by simp) (by decide) 0 (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact packed_check)

theorem signed_binding :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit =
      eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1553 (signedGroups j)) signedCircuit := by
  change ((((((A811Component2TargetLeaves.L0.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L0.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L1.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L1.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L2.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L2.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L69.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L69.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L70.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L70.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811Component2TargetLeaves.L79.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L79.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L81.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L81.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L160.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L160.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L168.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L168.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L169.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L169.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L216.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L216.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811Component2TargetLeaves.L221.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L221.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L222.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L222.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L267.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L267.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L272.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L272.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L273.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L273.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L318.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L318.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811Component2TargetLeaves.L323.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L323.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L324.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L324.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L369.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L369.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L374.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L374.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L375.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L375.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L420.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L420.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ)))))))) + (((((A811Component2TargetLeaves.L425.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L425.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L426.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L426.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L471.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L471.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811Component2TargetLeaves.L476.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L476.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L477.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L477.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L522.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L522.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L527.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L527.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L528.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L528.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L573.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L573.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811Component2TargetLeaves.L578.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L578.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L579.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L579.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L624.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L624.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L629.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L629.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L630.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L630.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L675.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L675.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811Component2TargetLeaves.L680.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L680.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L681.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L681.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L726.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L726.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L731.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L731.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L732.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L732.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L777.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L777.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L161.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L161.polynomialNegative.map (Nat.castRingHom ℤ))))))))) = ((((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L0.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L1.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L2.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L69.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L70.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L79.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L81.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L160.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L168.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L169.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L216.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L221.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L222.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L267.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L272.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L273.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L318.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L323.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L324.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L369.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L374.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L375.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L420.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups))))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L425.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L426.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L471.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L476.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L477.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L522.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L527.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L528.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L573.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L578.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L579.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L624.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L629.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L630.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L675.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L680.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L681.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L726.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L731.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L732.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L777.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L161.groups))))))))
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, ← A811Component2TargetLeaves.L0.signed_binding, ← A811Component2TargetLeaves.L1.signed_binding, ← A811Component2TargetLeaves.L2.signed_binding, ← A811Component2TargetLeaves.L69.signed_binding, ← A811Component2TargetLeaves.L70.signed_binding, ← A811Component2TargetLeaves.L79.signed_binding, ← A811Component2TargetLeaves.L80.signed_binding, ← A811Component2TargetLeaves.L81.signed_binding, ← A811Component2TargetLeaves.L160.signed_binding, ← A811Component2TargetLeaves.L161.signed_binding, ← A811Component2TargetLeaves.L168.signed_binding, ← A811Component2TargetLeaves.L169.signed_binding, ← A811Component2TargetLeaves.L216.signed_binding, ← A811Component2TargetLeaves.L221.signed_binding, ← A811Component2TargetLeaves.L222.signed_binding, ← A811Component2TargetLeaves.L267.signed_binding, ← A811Component2TargetLeaves.L272.signed_binding, ← A811Component2TargetLeaves.L273.signed_binding, ← A811Component2TargetLeaves.L318.signed_binding, ← A811Component2TargetLeaves.L323.signed_binding, ← A811Component2TargetLeaves.L324.signed_binding, ← A811Component2TargetLeaves.L369.signed_binding, ← A811Component2TargetLeaves.L374.signed_binding, ← A811Component2TargetLeaves.L375.signed_binding, ← A811Component2TargetLeaves.L420.signed_binding, ← A811Component2TargetLeaves.L425.signed_binding, ← A811Component2TargetLeaves.L426.signed_binding, ← A811Component2TargetLeaves.L471.signed_binding, ← A811Component2TargetLeaves.L476.signed_binding, ← A811Component2TargetLeaves.L477.signed_binding, ← A811Component2TargetLeaves.L522.signed_binding, ← A811Component2TargetLeaves.L527.signed_binding, ← A811Component2TargetLeaves.L528.signed_binding, ← A811Component2TargetLeaves.L573.signed_binding, ← A811Component2TargetLeaves.L578.signed_binding, ← A811Component2TargetLeaves.L579.signed_binding, ← A811Component2TargetLeaves.L624.signed_binding, ← A811Component2TargetLeaves.L629.signed_binding, ← A811Component2TargetLeaves.L630.signed_binding, ← A811Component2TargetLeaves.L675.signed_binding, ← A811Component2TargetLeaves.L680.signed_binding, ← A811Component2TargetLeaves.L681.signed_binding, ← A811Component2TargetLeaves.L726.signed_binding, ← A811Component2TargetLeaves.L731.signed_binding, ← A811Component2TargetLeaves.L732.signed_binding, ← A811Component2TargetLeaves.L777.signed_binding]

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
    · exact A811Component2TargetLeaves.L69.degreeW
    · exact A811Component2TargetLeaves.L69.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L70.degreeW
    · exact A811Component2TargetLeaves.L70.degreeH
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
    · exact A811Component2TargetLeaves.L160.degreeW
    · exact A811Component2TargetLeaves.L160.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L161.degreeW
    · exact A811Component2TargetLeaves.L161.degreeH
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
    · exact A811Component2TargetLeaves.L216.degreeW
    · exact A811Component2TargetLeaves.L216.degreeH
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
    · exact A811Component2TargetLeaves.L267.degreeW
    · exact A811Component2TargetLeaves.L267.degreeH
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
    · exact A811Component2TargetLeaves.L318.degreeW
    · exact A811Component2TargetLeaves.L318.degreeH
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
    · exact A811Component2TargetLeaves.L369.degreeW
    · exact A811Component2TargetLeaves.L369.degreeH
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
    · exact A811Component2TargetLeaves.L420.degreeW
    · exact A811Component2TargetLeaves.L420.degreeH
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
    · exact A811Component2TargetLeaves.L471.degreeW
    · exact A811Component2TargetLeaves.L471.degreeH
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
    · exact A811Component2TargetLeaves.L522.degreeW
    · exact A811Component2TargetLeaves.L522.degreeH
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
    · exact A811Component2TargetLeaves.L573.degreeW
    · exact A811Component2TargetLeaves.L573.degreeH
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
    · exact A811Component2TargetLeaves.L624.degreeW
    · exact A811Component2TargetLeaves.L624.degreeH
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
    · exact A811Component2TargetLeaves.L675.degreeW
    · exact A811Component2TargetLeaves.L675.degreeH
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
    · exact A811Component2TargetLeaves.L726.degreeW
    · exact A811Component2TargetLeaves.L726.degreeH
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
    · exact A811Component2TargetLeaves.L777.degreeW
    · exact A811Component2TargetLeaves.L777.degreeH

theorem symbolic_zero :
    eval (fun j => Recon.SparseBivariateCircuit.denote (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.zero_of_packed signedGroups signedCircuit 1552
    (by decide) degreeBoxes leaf_degrees (by decide) signed_packed_zero

theorem symbolic_value_zero {R : Type*} [CommRing R] (W H : R) :
    eval (fun j => Recon.SparseBivariateCircuit.value W H (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.value_zero_of_symbolic_zero signedGroups signedCircuit symbolic_zero W H

#print axioms symbolic_zero
#print axioms symbolic_value_zero
end JonesRec.Ore.Check.Ann.A811Component2TargetPackedCondition55
