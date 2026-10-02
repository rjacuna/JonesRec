import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B0
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B16
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B32
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B72
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B80
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B112
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B168
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B184
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B216
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B240
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B272
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B288
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B320
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B344
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B368
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B392
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B424
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B448
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B472
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B496
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B520
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B528
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B544
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B576
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B600
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B624
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B648
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B680
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B696
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B728
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B752
import JonesRec.Recon.SuppliedPolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Scalar target condition 26, using the exact signed coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
This certifies one cleared symbolic scalar condition, not source-reduction
provenance, denominator regularity, full-state matching or Jones AnnAll. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetPackedCondition26
open Recon.PolynomialCircuit Recon.SuppliedPolynomialCircuit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def unsignedPolynomials : Fin 92 → Polynomial ℕ := ![A811Component2TargetLeaves.L0.polynomialPositive,A811Component2TargetLeaves.L0.polynomialNegative,A811Component2TargetLeaves.L1.polynomialPositive,A811Component2TargetLeaves.L1.polynomialNegative,A811Component2TargetLeaves.L2.polynomialPositive,A811Component2TargetLeaves.L2.polynomialNegative,A811Component2TargetLeaves.L17.polynomialPositive,A811Component2TargetLeaves.L17.polynomialNegative,A811Component2TargetLeaves.L38.polynomialPositive,A811Component2TargetLeaves.L38.polynomialNegative,A811Component2TargetLeaves.L39.polynomialPositive,A811Component2TargetLeaves.L39.polynomialNegative,A811Component2TargetLeaves.L79.polynomialPositive,A811Component2TargetLeaves.L79.polynomialNegative,A811Component2TargetLeaves.L80.polynomialPositive,A811Component2TargetLeaves.L80.polynomialNegative,A811Component2TargetLeaves.L81.polynomialPositive,A811Component2TargetLeaves.L81.polynomialNegative,A811Component2TargetLeaves.L118.polynomialPositive,A811Component2TargetLeaves.L118.polynomialNegative,A811Component2TargetLeaves.L168.polynomialPositive,A811Component2TargetLeaves.L168.polynomialNegative,A811Component2TargetLeaves.L169.polynomialPositive,A811Component2TargetLeaves.L169.polynomialNegative,A811Component2TargetLeaves.L191.polynomialPositive,A811Component2TargetLeaves.L191.polynomialNegative,A811Component2TargetLeaves.L221.polynomialPositive,A811Component2TargetLeaves.L221.polynomialNegative,A811Component2TargetLeaves.L222.polynomialPositive,A811Component2TargetLeaves.L222.polynomialNegative,A811Component2TargetLeaves.L244.polynomialPositive,A811Component2TargetLeaves.L244.polynomialNegative,A811Component2TargetLeaves.L272.polynomialPositive,A811Component2TargetLeaves.L272.polynomialNegative,A811Component2TargetLeaves.L273.polynomialPositive,A811Component2TargetLeaves.L273.polynomialNegative,A811Component2TargetLeaves.L295.polynomialPositive,A811Component2TargetLeaves.L295.polynomialNegative,A811Component2TargetLeaves.L323.polynomialPositive,A811Component2TargetLeaves.L323.polynomialNegative,A811Component2TargetLeaves.L324.polynomialPositive,A811Component2TargetLeaves.L324.polynomialNegative,A811Component2TargetLeaves.L346.polynomialPositive,A811Component2TargetLeaves.L346.polynomialNegative,A811Component2TargetLeaves.L374.polynomialPositive,A811Component2TargetLeaves.L374.polynomialNegative,A811Component2TargetLeaves.L375.polynomialPositive,A811Component2TargetLeaves.L375.polynomialNegative,A811Component2TargetLeaves.L397.polynomialPositive,A811Component2TargetLeaves.L397.polynomialNegative,A811Component2TargetLeaves.L425.polynomialPositive,A811Component2TargetLeaves.L425.polynomialNegative,A811Component2TargetLeaves.L426.polynomialPositive,A811Component2TargetLeaves.L426.polynomialNegative,A811Component2TargetLeaves.L448.polynomialPositive,A811Component2TargetLeaves.L448.polynomialNegative,A811Component2TargetLeaves.L476.polynomialPositive,A811Component2TargetLeaves.L476.polynomialNegative,A811Component2TargetLeaves.L477.polynomialPositive,A811Component2TargetLeaves.L477.polynomialNegative,A811Component2TargetLeaves.L499.polynomialPositive,A811Component2TargetLeaves.L499.polynomialNegative,A811Component2TargetLeaves.L527.polynomialPositive,A811Component2TargetLeaves.L527.polynomialNegative,A811Component2TargetLeaves.L528.polynomialPositive,A811Component2TargetLeaves.L528.polynomialNegative,A811Component2TargetLeaves.L550.polynomialPositive,A811Component2TargetLeaves.L550.polynomialNegative,A811Component2TargetLeaves.L578.polynomialPositive,A811Component2TargetLeaves.L578.polynomialNegative,A811Component2TargetLeaves.L579.polynomialPositive,A811Component2TargetLeaves.L579.polynomialNegative,A811Component2TargetLeaves.L601.polynomialPositive,A811Component2TargetLeaves.L601.polynomialNegative,A811Component2TargetLeaves.L629.polynomialPositive,A811Component2TargetLeaves.L629.polynomialNegative,A811Component2TargetLeaves.L630.polynomialPositive,A811Component2TargetLeaves.L630.polynomialNegative,A811Component2TargetLeaves.L652.polynomialPositive,A811Component2TargetLeaves.L652.polynomialNegative,A811Component2TargetLeaves.L680.polynomialPositive,A811Component2TargetLeaves.L680.polynomialNegative,A811Component2TargetLeaves.L681.polynomialPositive,A811Component2TargetLeaves.L681.polynomialNegative,A811Component2TargetLeaves.L703.polynomialPositive,A811Component2TargetLeaves.L703.polynomialNegative,A811Component2TargetLeaves.L731.polynomialPositive,A811Component2TargetLeaves.L731.polynomialNegative,A811Component2TargetLeaves.L732.polynomialPositive,A811Component2TargetLeaves.L732.polynomialNegative,A811Component2TargetLeaves.L754.polynomialPositive,A811Component2TargetLeaves.L754.polynomialNegative]
noncomputable def packedValues : Fin 92 → ℕ := ![A811Component2TargetPackedLeaves.L0.packedPositive,A811Component2TargetPackedLeaves.L0.packedNegative,A811Component2TargetPackedLeaves.L1.packedPositive,A811Component2TargetPackedLeaves.L1.packedNegative,A811Component2TargetPackedLeaves.L2.packedPositive,A811Component2TargetPackedLeaves.L2.packedNegative,A811Component2TargetPackedLeaves.L17.packedPositive,A811Component2TargetPackedLeaves.L17.packedNegative,A811Component2TargetPackedLeaves.L38.packedPositive,A811Component2TargetPackedLeaves.L38.packedNegative,A811Component2TargetPackedLeaves.L39.packedPositive,A811Component2TargetPackedLeaves.L39.packedNegative,A811Component2TargetPackedLeaves.L79.packedPositive,A811Component2TargetPackedLeaves.L79.packedNegative,A811Component2TargetPackedLeaves.L80.packedPositive,A811Component2TargetPackedLeaves.L80.packedNegative,A811Component2TargetPackedLeaves.L81.packedPositive,A811Component2TargetPackedLeaves.L81.packedNegative,A811Component2TargetPackedLeaves.L118.packedPositive,A811Component2TargetPackedLeaves.L118.packedNegative,A811Component2TargetPackedLeaves.L168.packedPositive,A811Component2TargetPackedLeaves.L168.packedNegative,A811Component2TargetPackedLeaves.L169.packedPositive,A811Component2TargetPackedLeaves.L169.packedNegative,A811Component2TargetPackedLeaves.L191.packedPositive,A811Component2TargetPackedLeaves.L191.packedNegative,A811Component2TargetPackedLeaves.L221.packedPositive,A811Component2TargetPackedLeaves.L221.packedNegative,A811Component2TargetPackedLeaves.L222.packedPositive,A811Component2TargetPackedLeaves.L222.packedNegative,A811Component2TargetPackedLeaves.L244.packedPositive,A811Component2TargetPackedLeaves.L244.packedNegative,A811Component2TargetPackedLeaves.L272.packedPositive,A811Component2TargetPackedLeaves.L272.packedNegative,A811Component2TargetPackedLeaves.L273.packedPositive,A811Component2TargetPackedLeaves.L273.packedNegative,A811Component2TargetPackedLeaves.L295.packedPositive,A811Component2TargetPackedLeaves.L295.packedNegative,A811Component2TargetPackedLeaves.L323.packedPositive,A811Component2TargetPackedLeaves.L323.packedNegative,A811Component2TargetPackedLeaves.L324.packedPositive,A811Component2TargetPackedLeaves.L324.packedNegative,A811Component2TargetPackedLeaves.L346.packedPositive,A811Component2TargetPackedLeaves.L346.packedNegative,A811Component2TargetPackedLeaves.L374.packedPositive,A811Component2TargetPackedLeaves.L374.packedNegative,A811Component2TargetPackedLeaves.L375.packedPositive,A811Component2TargetPackedLeaves.L375.packedNegative,A811Component2TargetPackedLeaves.L397.packedPositive,A811Component2TargetPackedLeaves.L397.packedNegative,A811Component2TargetPackedLeaves.L425.packedPositive,A811Component2TargetPackedLeaves.L425.packedNegative,A811Component2TargetPackedLeaves.L426.packedPositive,A811Component2TargetPackedLeaves.L426.packedNegative,A811Component2TargetPackedLeaves.L448.packedPositive,A811Component2TargetPackedLeaves.L448.packedNegative,A811Component2TargetPackedLeaves.L476.packedPositive,A811Component2TargetPackedLeaves.L476.packedNegative,A811Component2TargetPackedLeaves.L477.packedPositive,A811Component2TargetPackedLeaves.L477.packedNegative,A811Component2TargetPackedLeaves.L499.packedPositive,A811Component2TargetPackedLeaves.L499.packedNegative,A811Component2TargetPackedLeaves.L527.packedPositive,A811Component2TargetPackedLeaves.L527.packedNegative,A811Component2TargetPackedLeaves.L528.packedPositive,A811Component2TargetPackedLeaves.L528.packedNegative,A811Component2TargetPackedLeaves.L550.packedPositive,A811Component2TargetPackedLeaves.L550.packedNegative,A811Component2TargetPackedLeaves.L578.packedPositive,A811Component2TargetPackedLeaves.L578.packedNegative,A811Component2TargetPackedLeaves.L579.packedPositive,A811Component2TargetPackedLeaves.L579.packedNegative,A811Component2TargetPackedLeaves.L601.packedPositive,A811Component2TargetPackedLeaves.L601.packedNegative,A811Component2TargetPackedLeaves.L629.packedPositive,A811Component2TargetPackedLeaves.L629.packedNegative,A811Component2TargetPackedLeaves.L630.packedPositive,A811Component2TargetPackedLeaves.L630.packedNegative,A811Component2TargetPackedLeaves.L652.packedPositive,A811Component2TargetPackedLeaves.L652.packedNegative,A811Component2TargetPackedLeaves.L680.packedPositive,A811Component2TargetPackedLeaves.L680.packedNegative,A811Component2TargetPackedLeaves.L681.packedPositive,A811Component2TargetPackedLeaves.L681.packedNegative,A811Component2TargetPackedLeaves.L703.packedPositive,A811Component2TargetPackedLeaves.L703.packedNegative,A811Component2TargetPackedLeaves.L731.packedPositive,A811Component2TargetPackedLeaves.L731.packedNegative,A811Component2TargetPackedLeaves.L732.packedPositive,A811Component2TargetPackedLeaves.L732.packedNegative,A811Component2TargetPackedLeaves.L754.packedPositive,A811Component2TargetPackedLeaves.L754.packedNegative]
def masses : Fin 92 → ℕ := ![2210378005665743781884,2210378005665743781884,1,0,4096,4096,9,9,1,1,1,1,249745844524560627065660,249745844524560627065660,1,1,2048,2048,77,77,9293064011396412503717526,9293064011396412503717526,2048,2048,1699,1699,171241555570843447790952179,171241555570843447790952179,2048,2048,45631,45631,1491428906064758973886230580,1491428906064758973886230580,2048,2048,2062139,2062139,5331060356139515994973786715,5331060356139515994973786715,2048,2048,108893405,108893405,5845633078544389022159308612,5845633078544389022159308612,2048,2048,6089588134,6089588134,5845633078544389022159308612,5845633078544389022159308612,2048,2048,350093517810,350093517810,5331060356139515994973786715,5331060356139515994973786715,2048,2048,20413366535310,20413366535310,1491428906064758973886230580,1491428906064758973886230580,2048,2048,1198757745435057,1198757745435057,171241555570843447790952179,171241555570843447790952179,2048,2048,70719425108300946,70719425108300946,9293064011396412503717526,9293064011396412503717526,2048,2048,4186176861002900412,4186176861002900412,249745844524560627065660,249745844524560627065660,2048,2048,248452509966120301472,248452509966120301472,2210378005665743781884,2210378005665743781884,2048,2048,14789080722716371884211,14789080722716371884211]
def signedGroups : Fin 46 → List (ℕ × List (ℕ × ℤ)) := ![A811Component2TargetLeaves.L0.groups,A811Component2TargetLeaves.L1.groups,A811Component2TargetLeaves.L2.groups,A811Component2TargetLeaves.L17.groups,A811Component2TargetLeaves.L38.groups,A811Component2TargetLeaves.L39.groups,A811Component2TargetLeaves.L79.groups,A811Component2TargetLeaves.L80.groups,A811Component2TargetLeaves.L81.groups,A811Component2TargetLeaves.L118.groups,A811Component2TargetLeaves.L168.groups,A811Component2TargetLeaves.L169.groups,A811Component2TargetLeaves.L191.groups,A811Component2TargetLeaves.L221.groups,A811Component2TargetLeaves.L222.groups,A811Component2TargetLeaves.L244.groups,A811Component2TargetLeaves.L272.groups,A811Component2TargetLeaves.L273.groups,A811Component2TargetLeaves.L295.groups,A811Component2TargetLeaves.L323.groups,A811Component2TargetLeaves.L324.groups,A811Component2TargetLeaves.L346.groups,A811Component2TargetLeaves.L374.groups,A811Component2TargetLeaves.L375.groups,A811Component2TargetLeaves.L397.groups,A811Component2TargetLeaves.L425.groups,A811Component2TargetLeaves.L426.groups,A811Component2TargetLeaves.L448.groups,A811Component2TargetLeaves.L476.groups,A811Component2TargetLeaves.L477.groups,A811Component2TargetLeaves.L499.groups,A811Component2TargetLeaves.L527.groups,A811Component2TargetLeaves.L528.groups,A811Component2TargetLeaves.L550.groups,A811Component2TargetLeaves.L578.groups,A811Component2TargetLeaves.L579.groups,A811Component2TargetLeaves.L601.groups,A811Component2TargetLeaves.L629.groups,A811Component2TargetLeaves.L630.groups,A811Component2TargetLeaves.L652.groups,A811Component2TargetLeaves.L680.groups,A811Component2TargetLeaves.L681.groups,A811Component2TargetLeaves.L703.groups,A811Component2TargetLeaves.L731.groups,A811Component2TargetLeaves.L732.groups,A811Component2TargetLeaves.L754.groups]
def degreeBoxes : Fin 46 → Fin 2 → ℕ := ![![926,108],![0,0],![373,66],![7,5],![8,4],![6,3],![944,116],![1,1],![360,58],![11,9],![968,124],![339,50],![28,16],![1000,132],![310,42],![53,24],![1020,135],![280,36],![86,32],![1041,138],![245,30],![127,40],![1064,141],![205,24],![176,48],![1068,141],![181,21],![233,56],![1048,138],![155,18],![298,64],![1024,135],![126,15],![371,72],![996,132],![94,12],![452,80],![910,124],![92,12],![541,88],![814,116],![91,12],![638,96],![710,108],![90,12],![743,104]]
def expandedCircuit : Expr 92 := (.add (.add (.add (.mul (.mul (.add (.var 0) (.mul (.int (-1)) (.var 1))) (.add (.var 2) (.mul (.int (-1)) (.var 3)))) (.mul (.add (.var 4) (.mul (.int (-1)) (.var 5))) (.mul (.add (.var 6) (.mul (.int (-1)) (.var 7))) (.add (.var 8) (.mul (.int (-1)) (.var 9)))))) (.add (.mul (.mul (.add (.var 12) (.mul (.int (-1)) (.var 13))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 16) (.mul (.int (-1)) (.var 17))) (.mul (.add (.var 18) (.mul (.int (-1)) (.var 19))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))) (.mul (.mul (.add (.var 20) (.mul (.int (-1)) (.var 21))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 22) (.mul (.int (-1)) (.var 23))) (.mul (.add (.var 24) (.mul (.int (-1)) (.var 25))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))))) (.add (.add (.mul (.mul (.add (.var 26) (.mul (.int (-1)) (.var 27))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 28) (.mul (.int (-1)) (.var 29))) (.mul (.add (.var 30) (.mul (.int (-1)) (.var 31))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))) (.mul (.mul (.add (.var 32) (.mul (.int (-1)) (.var 33))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 34) (.mul (.int (-1)) (.var 35))) (.mul (.add (.var 36) (.mul (.int (-1)) (.var 37))) (.add (.var 10) (.mul (.int (-1)) (.var 11))))))) (.add (.mul (.mul (.add (.var 38) (.mul (.int (-1)) (.var 39))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 40) (.mul (.int (-1)) (.var 41))) (.mul (.add (.var 42) (.mul (.int (-1)) (.var 43))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))) (.mul (.mul (.add (.var 44) (.mul (.int (-1)) (.var 45))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 46) (.mul (.int (-1)) (.var 47))) (.mul (.add (.var 48) (.mul (.int (-1)) (.var 49))) (.add (.var 10) (.mul (.int (-1)) (.var 11))))))))) (.add (.add (.mul (.mul (.add (.var 50) (.mul (.int (-1)) (.var 51))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 52) (.mul (.int (-1)) (.var 53))) (.mul (.add (.var 54) (.mul (.int (-1)) (.var 55))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))) (.add (.mul (.mul (.add (.var 56) (.mul (.int (-1)) (.var 57))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 58) (.mul (.int (-1)) (.var 59))) (.mul (.add (.var 60) (.mul (.int (-1)) (.var 61))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))) (.mul (.mul (.add (.var 62) (.mul (.int (-1)) (.var 63))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 64) (.mul (.int (-1)) (.var 65))) (.mul (.add (.var 66) (.mul (.int (-1)) (.var 67))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))))) (.add (.add (.mul (.mul (.add (.var 68) (.mul (.int (-1)) (.var 69))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 70) (.mul (.int (-1)) (.var 71))) (.mul (.add (.var 72) (.mul (.int (-1)) (.var 73))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))) (.mul (.mul (.add (.var 74) (.mul (.int (-1)) (.var 75))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 76) (.mul (.int (-1)) (.var 77))) (.mul (.add (.var 78) (.mul (.int (-1)) (.var 79))) (.add (.var 10) (.mul (.int (-1)) (.var 11))))))) (.add (.mul (.mul (.add (.var 80) (.mul (.int (-1)) (.var 81))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 82) (.mul (.int (-1)) (.var 83))) (.mul (.add (.var 84) (.mul (.int (-1)) (.var 85))) (.add (.var 10) (.mul (.int (-1)) (.var 11)))))) (.mul (.mul (.add (.var 86) (.mul (.int (-1)) (.var 87))) (.add (.var 14) (.mul (.int (-1)) (.var 15)))) (.mul (.add (.var 88) (.mul (.int (-1)) (.var 89))) (.mul (.add (.var 90) (.mul (.int (-1)) (.var 91))) (.add (.var 10) (.mul (.int (-1)) (.var 11))))))))))
def signedCircuit : Expr 46 := (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.add (.mul (.mul (.var 6) (.var 7)) (.mul (.var 8) (.mul (.var 9) (.var 5)))) (.mul (.mul (.var 10) (.var 7)) (.mul (.var 11) (.mul (.var 12) (.var 5)))))) (.add (.add (.mul (.mul (.var 13) (.var 7)) (.mul (.var 14) (.mul (.var 15) (.var 5)))) (.mul (.mul (.var 16) (.var 7)) (.mul (.var 17) (.mul (.var 18) (.var 5))))) (.add (.mul (.mul (.var 19) (.var 7)) (.mul (.var 20) (.mul (.var 21) (.var 5)))) (.mul (.mul (.var 22) (.var 7)) (.mul (.var 23) (.mul (.var 24) (.var 5))))))) (.add (.add (.mul (.mul (.var 25) (.var 7)) (.mul (.var 26) (.mul (.var 27) (.var 5)))) (.add (.mul (.mul (.var 28) (.var 7)) (.mul (.var 29) (.mul (.var 30) (.var 5)))) (.mul (.mul (.var 31) (.var 7)) (.mul (.var 32) (.mul (.var 33) (.var 5)))))) (.add (.add (.mul (.mul (.var 34) (.var 7)) (.mul (.var 35) (.mul (.var 36) (.var 5)))) (.mul (.mul (.var 37) (.var 7)) (.mul (.var 38) (.mul (.var 39) (.var 5))))) (.add (.mul (.mul (.var 40) (.var 7)) (.mul (.var 41) (.mul (.var 42) (.var 5)))) (.mul (.mul (.var 43) (.var 7)) (.mul (.var 44) (.mul (.var 45) (.var 5))))))))

theorem packed_bindings : ∀ j, packedValues j = (unsignedPolynomials j).eval (2^167) := by
  intro j
  fin_cases j
  · exact A811Component2TargetPackedLeaves.L0.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L0.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L1.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L1.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L2.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L2.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L17.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L17.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L38.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L38.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L39.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L39.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L79.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L79.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L80.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L80.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L81.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L81.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L118.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L118.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L168.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L168.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L169.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L169.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L191.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L191.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L221.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L221.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L222.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L222.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L244.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L244.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L272.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L272.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L273.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L273.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L295.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L295.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L323.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L323.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L324.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L324.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L346.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L346.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L374.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L374.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L375.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L375.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L397.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L397.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L425.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L425.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L426.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L426.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L448.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L448.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L476.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L476.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L477.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L477.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L499.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L499.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L527.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L527.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L528.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L528.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L550.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L550.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L578.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L578.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L579.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L579.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L601.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L601.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L629.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L629.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L630.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L630.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L652.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L652.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L680.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L680.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L681.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L681.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L703.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L703.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L731.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L731.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L732.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L732.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L754.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L754.packedNegative_binding

theorem mass_bindings : ∀ j, (unsignedPolynomials j).eval 1 = masses j := by
  intro j
  fin_cases j
  · exact A811Component2TargetLeaves.L0.massPositive
  · exact A811Component2TargetLeaves.L0.massNegative
  · exact A811Component2TargetLeaves.L1.massPositive
  · exact A811Component2TargetLeaves.L1.massNegative
  · exact A811Component2TargetLeaves.L2.massPositive
  · exact A811Component2TargetLeaves.L2.massNegative
  · exact A811Component2TargetLeaves.L17.massPositive
  · exact A811Component2TargetLeaves.L17.massNegative
  · exact A811Component2TargetLeaves.L38.massPositive
  · exact A811Component2TargetLeaves.L38.massNegative
  · exact A811Component2TargetLeaves.L39.massPositive
  · exact A811Component2TargetLeaves.L39.massNegative
  · exact A811Component2TargetLeaves.L79.massPositive
  · exact A811Component2TargetLeaves.L79.massNegative
  · exact A811Component2TargetLeaves.L80.massPositive
  · exact A811Component2TargetLeaves.L80.massNegative
  · exact A811Component2TargetLeaves.L81.massPositive
  · exact A811Component2TargetLeaves.L81.massNegative
  · exact A811Component2TargetLeaves.L118.massPositive
  · exact A811Component2TargetLeaves.L118.massNegative
  · exact A811Component2TargetLeaves.L168.massPositive
  · exact A811Component2TargetLeaves.L168.massNegative
  · exact A811Component2TargetLeaves.L169.massPositive
  · exact A811Component2TargetLeaves.L169.massNegative
  · exact A811Component2TargetLeaves.L191.massPositive
  · exact A811Component2TargetLeaves.L191.massNegative
  · exact A811Component2TargetLeaves.L221.massPositive
  · exact A811Component2TargetLeaves.L221.massNegative
  · exact A811Component2TargetLeaves.L222.massPositive
  · exact A811Component2TargetLeaves.L222.massNegative
  · exact A811Component2TargetLeaves.L244.massPositive
  · exact A811Component2TargetLeaves.L244.massNegative
  · exact A811Component2TargetLeaves.L272.massPositive
  · exact A811Component2TargetLeaves.L272.massNegative
  · exact A811Component2TargetLeaves.L273.massPositive
  · exact A811Component2TargetLeaves.L273.massNegative
  · exact A811Component2TargetLeaves.L295.massPositive
  · exact A811Component2TargetLeaves.L295.massNegative
  · exact A811Component2TargetLeaves.L323.massPositive
  · exact A811Component2TargetLeaves.L323.massNegative
  · exact A811Component2TargetLeaves.L324.massPositive
  · exact A811Component2TargetLeaves.L324.massNegative
  · exact A811Component2TargetLeaves.L346.massPositive
  · exact A811Component2TargetLeaves.L346.massNegative
  · exact A811Component2TargetLeaves.L374.massPositive
  · exact A811Component2TargetLeaves.L374.massNegative
  · exact A811Component2TargetLeaves.L375.massPositive
  · exact A811Component2TargetLeaves.L375.massNegative
  · exact A811Component2TargetLeaves.L397.massPositive
  · exact A811Component2TargetLeaves.L397.massNegative
  · exact A811Component2TargetLeaves.L425.massPositive
  · exact A811Component2TargetLeaves.L425.massNegative
  · exact A811Component2TargetLeaves.L426.massPositive
  · exact A811Component2TargetLeaves.L426.massNegative
  · exact A811Component2TargetLeaves.L448.massPositive
  · exact A811Component2TargetLeaves.L448.massNegative
  · exact A811Component2TargetLeaves.L476.massPositive
  · exact A811Component2TargetLeaves.L476.massNegative
  · exact A811Component2TargetLeaves.L477.massPositive
  · exact A811Component2TargetLeaves.L477.massNegative
  · exact A811Component2TargetLeaves.L499.massPositive
  · exact A811Component2TargetLeaves.L499.massNegative
  · exact A811Component2TargetLeaves.L527.massPositive
  · exact A811Component2TargetLeaves.L527.massNegative
  · exact A811Component2TargetLeaves.L528.massPositive
  · exact A811Component2TargetLeaves.L528.massNegative
  · exact A811Component2TargetLeaves.L550.massPositive
  · exact A811Component2TargetLeaves.L550.massNegative
  · exact A811Component2TargetLeaves.L578.massPositive
  · exact A811Component2TargetLeaves.L578.massNegative
  · exact A811Component2TargetLeaves.L579.massPositive
  · exact A811Component2TargetLeaves.L579.massNegative
  · exact A811Component2TargetLeaves.L601.massPositive
  · exact A811Component2TargetLeaves.L601.massNegative
  · exact A811Component2TargetLeaves.L629.massPositive
  · exact A811Component2TargetLeaves.L629.massNegative
  · exact A811Component2TargetLeaves.L630.massPositive
  · exact A811Component2TargetLeaves.L630.massNegative
  · exact A811Component2TargetLeaves.L652.massPositive
  · exact A811Component2TargetLeaves.L652.massNegative
  · exact A811Component2TargetLeaves.L680.massPositive
  · exact A811Component2TargetLeaves.L680.massNegative
  · exact A811Component2TargetLeaves.L681.massPositive
  · exact A811Component2TargetLeaves.L681.massNegative
  · exact A811Component2TargetLeaves.L703.massPositive
  · exact A811Component2TargetLeaves.L703.massNegative
  · exact A811Component2TargetLeaves.L731.massPositive
  · exact A811Component2TargetLeaves.L731.massNegative
  · exact A811Component2TargetLeaves.L732.massPositive
  · exact A811Component2TargetLeaves.L732.massNegative
  · exact A811Component2TargetLeaves.L754.massPositive
  · exact A811Component2TargetLeaves.L754.massNegative

theorem coefficient_budget : bound (fun j => (unsignedPolynomials j).eval 1) expandedCircuit ≤ 9676437855765798460105572924935647021379166011392 := by
  rw [funext mass_bindings]
  decide

theorem packed_check : digitsCheck (2^167) (2^167) 0
    (fastParts packedValues expandedCircuit).1 (fastParts packedValues expandedCircuit).2 = true := by decide

theorem expanded_polynomial_zero :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit = 0 :=
  zero_of_supplied_checks unsignedPolynomials expandedCircuit (2^167) 9676437855765798460105572924935647021379166011392
    packedValues packed_bindings coefficient_budget (by decide) [2^167]
    (by simp) (by decide) 0 (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact packed_check)

theorem signed_binding :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit =
      eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1553 (signedGroups j)) signedCircuit := by
  change ((((((A811Component2TargetLeaves.L0.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L0.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L1.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L1.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L2.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L2.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L17.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L17.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L38.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L38.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811Component2TargetLeaves.L79.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L79.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L81.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L81.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L118.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L118.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L168.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L168.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L169.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L169.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L191.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L191.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811Component2TargetLeaves.L221.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L221.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L222.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L222.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L244.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L244.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L272.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L272.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L273.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L273.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L295.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L295.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811Component2TargetLeaves.L323.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L323.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L324.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L324.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L346.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L346.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L374.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L374.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L375.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L375.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L397.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L397.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ)))))))) + (((((A811Component2TargetLeaves.L425.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L425.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L426.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L426.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L448.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L448.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811Component2TargetLeaves.L476.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L476.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L477.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L477.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L499.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L499.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L527.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L527.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L528.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L528.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L550.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L550.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811Component2TargetLeaves.L578.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L578.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L579.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L579.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L601.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L601.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L629.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L629.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L630.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L630.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L652.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L652.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811Component2TargetLeaves.L680.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L680.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L681.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L681.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L703.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L703.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L731.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L731.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L732.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L732.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L754.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L754.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L39.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L39.polynomialNegative.map (Nat.castRingHom ℤ))))))))) = ((((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L0.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L1.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L2.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L17.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L38.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L79.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L81.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L118.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L168.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L169.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L191.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L221.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L222.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L244.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L272.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L273.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L295.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L323.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L324.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L346.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L374.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L375.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L397.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups))))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L425.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L426.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L448.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L476.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L477.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L499.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L527.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L528.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L550.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L578.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L579.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L601.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L629.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L630.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L652.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L680.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L681.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L703.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L731.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L732.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L754.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L39.groups))))))))
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, ← A811Component2TargetLeaves.L0.signed_binding, ← A811Component2TargetLeaves.L1.signed_binding, ← A811Component2TargetLeaves.L2.signed_binding, ← A811Component2TargetLeaves.L17.signed_binding, ← A811Component2TargetLeaves.L38.signed_binding, ← A811Component2TargetLeaves.L39.signed_binding, ← A811Component2TargetLeaves.L79.signed_binding, ← A811Component2TargetLeaves.L80.signed_binding, ← A811Component2TargetLeaves.L81.signed_binding, ← A811Component2TargetLeaves.L118.signed_binding, ← A811Component2TargetLeaves.L168.signed_binding, ← A811Component2TargetLeaves.L169.signed_binding, ← A811Component2TargetLeaves.L191.signed_binding, ← A811Component2TargetLeaves.L221.signed_binding, ← A811Component2TargetLeaves.L222.signed_binding, ← A811Component2TargetLeaves.L244.signed_binding, ← A811Component2TargetLeaves.L272.signed_binding, ← A811Component2TargetLeaves.L273.signed_binding, ← A811Component2TargetLeaves.L295.signed_binding, ← A811Component2TargetLeaves.L323.signed_binding, ← A811Component2TargetLeaves.L324.signed_binding, ← A811Component2TargetLeaves.L346.signed_binding, ← A811Component2TargetLeaves.L374.signed_binding, ← A811Component2TargetLeaves.L375.signed_binding, ← A811Component2TargetLeaves.L397.signed_binding, ← A811Component2TargetLeaves.L425.signed_binding, ← A811Component2TargetLeaves.L426.signed_binding, ← A811Component2TargetLeaves.L448.signed_binding, ← A811Component2TargetLeaves.L476.signed_binding, ← A811Component2TargetLeaves.L477.signed_binding, ← A811Component2TargetLeaves.L499.signed_binding, ← A811Component2TargetLeaves.L527.signed_binding, ← A811Component2TargetLeaves.L528.signed_binding, ← A811Component2TargetLeaves.L550.signed_binding, ← A811Component2TargetLeaves.L578.signed_binding, ← A811Component2TargetLeaves.L579.signed_binding, ← A811Component2TargetLeaves.L601.signed_binding, ← A811Component2TargetLeaves.L629.signed_binding, ← A811Component2TargetLeaves.L630.signed_binding, ← A811Component2TargetLeaves.L652.signed_binding, ← A811Component2TargetLeaves.L680.signed_binding, ← A811Component2TargetLeaves.L681.signed_binding, ← A811Component2TargetLeaves.L703.signed_binding, ← A811Component2TargetLeaves.L731.signed_binding, ← A811Component2TargetLeaves.L732.signed_binding, ← A811Component2TargetLeaves.L754.signed_binding]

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
    · exact A811Component2TargetLeaves.L17.degreeW
    · exact A811Component2TargetLeaves.L17.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L38.degreeW
    · exact A811Component2TargetLeaves.L38.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L39.degreeW
    · exact A811Component2TargetLeaves.L39.degreeH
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
    · exact A811Component2TargetLeaves.L118.degreeW
    · exact A811Component2TargetLeaves.L118.degreeH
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
    · exact A811Component2TargetLeaves.L191.degreeW
    · exact A811Component2TargetLeaves.L191.degreeH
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
    · exact A811Component2TargetLeaves.L244.degreeW
    · exact A811Component2TargetLeaves.L244.degreeH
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
    · exact A811Component2TargetLeaves.L295.degreeW
    · exact A811Component2TargetLeaves.L295.degreeH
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
    · exact A811Component2TargetLeaves.L346.degreeW
    · exact A811Component2TargetLeaves.L346.degreeH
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
    · exact A811Component2TargetLeaves.L397.degreeW
    · exact A811Component2TargetLeaves.L397.degreeH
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
    · exact A811Component2TargetLeaves.L448.degreeW
    · exact A811Component2TargetLeaves.L448.degreeH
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
    · exact A811Component2TargetLeaves.L499.degreeW
    · exact A811Component2TargetLeaves.L499.degreeH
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
    · exact A811Component2TargetLeaves.L550.degreeW
    · exact A811Component2TargetLeaves.L550.degreeH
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
    · exact A811Component2TargetLeaves.L601.degreeW
    · exact A811Component2TargetLeaves.L601.degreeH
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
    · exact A811Component2TargetLeaves.L652.degreeW
    · exact A811Component2TargetLeaves.L652.degreeH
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
    · exact A811Component2TargetLeaves.L703.degreeW
    · exact A811Component2TargetLeaves.L703.degreeH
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
    · exact A811Component2TargetLeaves.L754.degreeW
    · exact A811Component2TargetLeaves.L754.degreeH

theorem symbolic_zero :
    eval (fun j => Recon.SparseBivariateCircuit.denote (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.zero_of_packed signedGroups signedCircuit 1552
    (by decide) degreeBoxes leaf_degrees (by decide) signed_packed_zero

theorem symbolic_value_zero {R : Type*} [CommRing R] (W H : R) :
    eval (fun j => Recon.SparseBivariateCircuit.value W H (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.value_zero_of_symbolic_zero signedGroups signedCircuit symbolic_zero W H

#print axioms symbolic_zero
#print axioms symbolic_value_zero
end JonesRec.Ore.Check.Ann.A811Component2TargetPackedCondition26
