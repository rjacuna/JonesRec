import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B0
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B32
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B40
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B72
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B80
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B128
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B136
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B152
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B168
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B200
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B216
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B248
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B272
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B304
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B320
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B352
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B368
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B400
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B424
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B456
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B472
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B504
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B520
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B528
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B560
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B576
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B608
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B624
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B656
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B680
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B712
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B728
import JonesRec.Ore.Check.Ann.A811Component2TargetPackedBatches.B760
import JonesRec.Recon.SuppliedPolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Scalar target condition 38, using the exact signed coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
This certifies one cleared symbolic scalar condition, not source-reduction
provenance, denominator regularity, full-state matching or Jones AnnAll. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetPackedCondition38
open Recon.PolynomialCircuit Recon.SuppliedPolynomialCircuit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def unsignedPolynomials : Fin 94 → Polynomial ℕ := ![A811Component2TargetLeaves.L0.polynomialPositive,A811Component2TargetLeaves.L0.polynomialNegative,A811Component2TargetLeaves.L1.polynomialPositive,A811Component2TargetLeaves.L1.polynomialNegative,A811Component2TargetLeaves.L2.polynomialPositive,A811Component2TargetLeaves.L2.polynomialNegative,A811Component2TargetLeaves.L35.polynomialPositive,A811Component2TargetLeaves.L35.polynomialNegative,A811Component2TargetLeaves.L46.polynomialPositive,A811Component2TargetLeaves.L46.polynomialNegative,A811Component2TargetLeaves.L79.polynomialPositive,A811Component2TargetLeaves.L79.polynomialNegative,A811Component2TargetLeaves.L80.polynomialPositive,A811Component2TargetLeaves.L80.polynomialNegative,A811Component2TargetLeaves.L81.polynomialPositive,A811Component2TargetLeaves.L81.polynomialNegative,A811Component2TargetLeaves.L135.polynomialPositive,A811Component2TargetLeaves.L135.polynomialNegative,A811Component2TargetLeaves.L136.polynomialPositive,A811Component2TargetLeaves.L136.polynomialNegative,A811Component2TargetLeaves.L155.polynomialPositive,A811Component2TargetLeaves.L155.polynomialNegative,A811Component2TargetLeaves.L168.polynomialPositive,A811Component2TargetLeaves.L168.polynomialNegative,A811Component2TargetLeaves.L169.polynomialPositive,A811Component2TargetLeaves.L169.polynomialNegative,A811Component2TargetLeaves.L203.polynomialPositive,A811Component2TargetLeaves.L203.polynomialNegative,A811Component2TargetLeaves.L221.polynomialPositive,A811Component2TargetLeaves.L221.polynomialNegative,A811Component2TargetLeaves.L222.polynomialPositive,A811Component2TargetLeaves.L222.polynomialNegative,A811Component2TargetLeaves.L254.polynomialPositive,A811Component2TargetLeaves.L254.polynomialNegative,A811Component2TargetLeaves.L272.polynomialPositive,A811Component2TargetLeaves.L272.polynomialNegative,A811Component2TargetLeaves.L273.polynomialPositive,A811Component2TargetLeaves.L273.polynomialNegative,A811Component2TargetLeaves.L305.polynomialPositive,A811Component2TargetLeaves.L305.polynomialNegative,A811Component2TargetLeaves.L323.polynomialPositive,A811Component2TargetLeaves.L323.polynomialNegative,A811Component2TargetLeaves.L324.polynomialPositive,A811Component2TargetLeaves.L324.polynomialNegative,A811Component2TargetLeaves.L356.polynomialPositive,A811Component2TargetLeaves.L356.polynomialNegative,A811Component2TargetLeaves.L374.polynomialPositive,A811Component2TargetLeaves.L374.polynomialNegative,A811Component2TargetLeaves.L375.polynomialPositive,A811Component2TargetLeaves.L375.polynomialNegative,A811Component2TargetLeaves.L407.polynomialPositive,A811Component2TargetLeaves.L407.polynomialNegative,A811Component2TargetLeaves.L425.polynomialPositive,A811Component2TargetLeaves.L425.polynomialNegative,A811Component2TargetLeaves.L426.polynomialPositive,A811Component2TargetLeaves.L426.polynomialNegative,A811Component2TargetLeaves.L458.polynomialPositive,A811Component2TargetLeaves.L458.polynomialNegative,A811Component2TargetLeaves.L476.polynomialPositive,A811Component2TargetLeaves.L476.polynomialNegative,A811Component2TargetLeaves.L477.polynomialPositive,A811Component2TargetLeaves.L477.polynomialNegative,A811Component2TargetLeaves.L509.polynomialPositive,A811Component2TargetLeaves.L509.polynomialNegative,A811Component2TargetLeaves.L527.polynomialPositive,A811Component2TargetLeaves.L527.polynomialNegative,A811Component2TargetLeaves.L528.polynomialPositive,A811Component2TargetLeaves.L528.polynomialNegative,A811Component2TargetLeaves.L560.polynomialPositive,A811Component2TargetLeaves.L560.polynomialNegative,A811Component2TargetLeaves.L578.polynomialPositive,A811Component2TargetLeaves.L578.polynomialNegative,A811Component2TargetLeaves.L579.polynomialPositive,A811Component2TargetLeaves.L579.polynomialNegative,A811Component2TargetLeaves.L611.polynomialPositive,A811Component2TargetLeaves.L611.polynomialNegative,A811Component2TargetLeaves.L629.polynomialPositive,A811Component2TargetLeaves.L629.polynomialNegative,A811Component2TargetLeaves.L630.polynomialPositive,A811Component2TargetLeaves.L630.polynomialNegative,A811Component2TargetLeaves.L662.polynomialPositive,A811Component2TargetLeaves.L662.polynomialNegative,A811Component2TargetLeaves.L680.polynomialPositive,A811Component2TargetLeaves.L680.polynomialNegative,A811Component2TargetLeaves.L681.polynomialPositive,A811Component2TargetLeaves.L681.polynomialNegative,A811Component2TargetLeaves.L713.polynomialPositive,A811Component2TargetLeaves.L713.polynomialNegative,A811Component2TargetLeaves.L731.polynomialPositive,A811Component2TargetLeaves.L731.polynomialNegative,A811Component2TargetLeaves.L732.polynomialPositive,A811Component2TargetLeaves.L732.polynomialNegative,A811Component2TargetLeaves.L764.polynomialPositive,A811Component2TargetLeaves.L764.polynomialNegative]
noncomputable def packedValues : Fin 94 → ℕ := ![A811Component2TargetPackedLeaves.L0.packedPositive,A811Component2TargetPackedLeaves.L0.packedNegative,A811Component2TargetPackedLeaves.L1.packedPositive,A811Component2TargetPackedLeaves.L1.packedNegative,A811Component2TargetPackedLeaves.L2.packedPositive,A811Component2TargetPackedLeaves.L2.packedNegative,A811Component2TargetPackedLeaves.L35.packedPositive,A811Component2TargetPackedLeaves.L35.packedNegative,A811Component2TargetPackedLeaves.L46.packedPositive,A811Component2TargetPackedLeaves.L46.packedNegative,A811Component2TargetPackedLeaves.L79.packedPositive,A811Component2TargetPackedLeaves.L79.packedNegative,A811Component2TargetPackedLeaves.L80.packedPositive,A811Component2TargetPackedLeaves.L80.packedNegative,A811Component2TargetPackedLeaves.L81.packedPositive,A811Component2TargetPackedLeaves.L81.packedNegative,A811Component2TargetPackedLeaves.L135.packedPositive,A811Component2TargetPackedLeaves.L135.packedNegative,A811Component2TargetPackedLeaves.L136.packedPositive,A811Component2TargetPackedLeaves.L136.packedNegative,A811Component2TargetPackedLeaves.L155.packedPositive,A811Component2TargetPackedLeaves.L155.packedNegative,A811Component2TargetPackedLeaves.L168.packedPositive,A811Component2TargetPackedLeaves.L168.packedNegative,A811Component2TargetPackedLeaves.L169.packedPositive,A811Component2TargetPackedLeaves.L169.packedNegative,A811Component2TargetPackedLeaves.L203.packedPositive,A811Component2TargetPackedLeaves.L203.packedNegative,A811Component2TargetPackedLeaves.L221.packedPositive,A811Component2TargetPackedLeaves.L221.packedNegative,A811Component2TargetPackedLeaves.L222.packedPositive,A811Component2TargetPackedLeaves.L222.packedNegative,A811Component2TargetPackedLeaves.L254.packedPositive,A811Component2TargetPackedLeaves.L254.packedNegative,A811Component2TargetPackedLeaves.L272.packedPositive,A811Component2TargetPackedLeaves.L272.packedNegative,A811Component2TargetPackedLeaves.L273.packedPositive,A811Component2TargetPackedLeaves.L273.packedNegative,A811Component2TargetPackedLeaves.L305.packedPositive,A811Component2TargetPackedLeaves.L305.packedNegative,A811Component2TargetPackedLeaves.L323.packedPositive,A811Component2TargetPackedLeaves.L323.packedNegative,A811Component2TargetPackedLeaves.L324.packedPositive,A811Component2TargetPackedLeaves.L324.packedNegative,A811Component2TargetPackedLeaves.L356.packedPositive,A811Component2TargetPackedLeaves.L356.packedNegative,A811Component2TargetPackedLeaves.L374.packedPositive,A811Component2TargetPackedLeaves.L374.packedNegative,A811Component2TargetPackedLeaves.L375.packedPositive,A811Component2TargetPackedLeaves.L375.packedNegative,A811Component2TargetPackedLeaves.L407.packedPositive,A811Component2TargetPackedLeaves.L407.packedNegative,A811Component2TargetPackedLeaves.L425.packedPositive,A811Component2TargetPackedLeaves.L425.packedNegative,A811Component2TargetPackedLeaves.L426.packedPositive,A811Component2TargetPackedLeaves.L426.packedNegative,A811Component2TargetPackedLeaves.L458.packedPositive,A811Component2TargetPackedLeaves.L458.packedNegative,A811Component2TargetPackedLeaves.L476.packedPositive,A811Component2TargetPackedLeaves.L476.packedNegative,A811Component2TargetPackedLeaves.L477.packedPositive,A811Component2TargetPackedLeaves.L477.packedNegative,A811Component2TargetPackedLeaves.L509.packedPositive,A811Component2TargetPackedLeaves.L509.packedNegative,A811Component2TargetPackedLeaves.L527.packedPositive,A811Component2TargetPackedLeaves.L527.packedNegative,A811Component2TargetPackedLeaves.L528.packedPositive,A811Component2TargetPackedLeaves.L528.packedNegative,A811Component2TargetPackedLeaves.L560.packedPositive,A811Component2TargetPackedLeaves.L560.packedNegative,A811Component2TargetPackedLeaves.L578.packedPositive,A811Component2TargetPackedLeaves.L578.packedNegative,A811Component2TargetPackedLeaves.L579.packedPositive,A811Component2TargetPackedLeaves.L579.packedNegative,A811Component2TargetPackedLeaves.L611.packedPositive,A811Component2TargetPackedLeaves.L611.packedNegative,A811Component2TargetPackedLeaves.L629.packedPositive,A811Component2TargetPackedLeaves.L629.packedNegative,A811Component2TargetPackedLeaves.L630.packedPositive,A811Component2TargetPackedLeaves.L630.packedNegative,A811Component2TargetPackedLeaves.L662.packedPositive,A811Component2TargetPackedLeaves.L662.packedNegative,A811Component2TargetPackedLeaves.L680.packedPositive,A811Component2TargetPackedLeaves.L680.packedNegative,A811Component2TargetPackedLeaves.L681.packedPositive,A811Component2TargetPackedLeaves.L681.packedNegative,A811Component2TargetPackedLeaves.L713.packedPositive,A811Component2TargetPackedLeaves.L713.packedNegative,A811Component2TargetPackedLeaves.L731.packedPositive,A811Component2TargetPackedLeaves.L731.packedNegative,A811Component2TargetPackedLeaves.L732.packedPositive,A811Component2TargetPackedLeaves.L732.packedNegative,A811Component2TargetPackedLeaves.L764.packedPositive,A811Component2TargetPackedLeaves.L764.packedNegative]
def masses : Fin 94 → ℕ := ![2210378005665743781884,2210378005665743781884,1,0,4096,4096,2,2,6,6,249745844524560627065660,249745844524560627065660,1,1,2048,2048,6,6,2,2,2,2,9293064011396412503717526,9293064011396412503717526,2048,2048,380,380,171241555570843447790952179,171241555570843447790952179,2048,2048,11430,11430,1491428906064758973886230580,1491428906064758973886230580,2048,2048,544070,544070,5331060356139515994973786715,5331060356139515994973786715,2048,2048,29686060,29686060,5845633078544389022159308612,5845633078544389022159308612,2048,2048,1685515833,1685515833,5845633078544389022159308612,5845633078544389022159308612,2048,2048,97372067139,97372067139,5331060356139515994973786715,5331060356139515994973786715,2048,2048,5678225209138,5678225209138,1491428906064758973886230580,1491428906064758973886230580,2048,2048,332948302491704,332948302491704,171241555570843447790952179,171241555570843447790952179,2048,2048,19590961930024847,19590961930024847,9293064011396412503717526,9293064011396412503717526,2048,2048,1155451224169249633,1155451224169249633,249745844524560627065660,249745844524560627065660,2048,2048,68250416078245335589,68250416078245335589,2210378005665743781884,2210378005665743781884,2048,2048,4035657512041037010152,4035657512041037010152]
def signedGroups : Fin 47 → List (ℕ × List (ℕ × ℤ)) := ![A811Component2TargetLeaves.L0.groups,A811Component2TargetLeaves.L1.groups,A811Component2TargetLeaves.L2.groups,A811Component2TargetLeaves.L35.groups,A811Component2TargetLeaves.L46.groups,A811Component2TargetLeaves.L79.groups,A811Component2TargetLeaves.L80.groups,A811Component2TargetLeaves.L81.groups,A811Component2TargetLeaves.L135.groups,A811Component2TargetLeaves.L136.groups,A811Component2TargetLeaves.L155.groups,A811Component2TargetLeaves.L168.groups,A811Component2TargetLeaves.L169.groups,A811Component2TargetLeaves.L203.groups,A811Component2TargetLeaves.L221.groups,A811Component2TargetLeaves.L222.groups,A811Component2TargetLeaves.L254.groups,A811Component2TargetLeaves.L272.groups,A811Component2TargetLeaves.L273.groups,A811Component2TargetLeaves.L305.groups,A811Component2TargetLeaves.L323.groups,A811Component2TargetLeaves.L324.groups,A811Component2TargetLeaves.L356.groups,A811Component2TargetLeaves.L374.groups,A811Component2TargetLeaves.L375.groups,A811Component2TargetLeaves.L407.groups,A811Component2TargetLeaves.L425.groups,A811Component2TargetLeaves.L426.groups,A811Component2TargetLeaves.L458.groups,A811Component2TargetLeaves.L476.groups,A811Component2TargetLeaves.L477.groups,A811Component2TargetLeaves.L509.groups,A811Component2TargetLeaves.L527.groups,A811Component2TargetLeaves.L528.groups,A811Component2TargetLeaves.L560.groups,A811Component2TargetLeaves.L578.groups,A811Component2TargetLeaves.L579.groups,A811Component2TargetLeaves.L611.groups,A811Component2TargetLeaves.L629.groups,A811Component2TargetLeaves.L630.groups,A811Component2TargetLeaves.L662.groups,A811Component2TargetLeaves.L680.groups,A811Component2TargetLeaves.L681.groups,A811Component2TargetLeaves.L713.groups,A811Component2TargetLeaves.L731.groups,A811Component2TargetLeaves.L732.groups,A811Component2TargetLeaves.L764.groups]
def degreeBoxes : Fin 47 → Fin 2 → ℕ := ![![926,108],![0,0],![373,66],![11,6],![4,3],![944,116],![1,1],![360,58],![4,3],![12,8],![11,8],![968,124],![339,50],![22,11],![1000,132],![310,42],![47,19],![1020,135],![280,36],![80,27],![1041,138],![245,30],![121,35],![1064,141],![205,24],![170,43],![1068,141],![181,21],![227,51],![1048,138],![155,18],![292,59],![1024,135],![126,15],![365,67],![996,132],![94,12],![446,75],![910,124],![92,12],![535,83],![814,116],![91,12],![632,91],![710,108],![90,12],![737,99]]
def expandedCircuit : Expr 94 := (.add (.add (.add (.mul (.mul (.add (.var 0) (.mul (.int (-1)) (.var 1))) (.add (.var 2) (.mul (.int (-1)) (.var 3)))) (.mul (.add (.var 4) (.mul (.int (-1)) (.var 5))) (.mul (.add (.var 8) (.mul (.int (-1)) (.var 9))) (.add (.var 6) (.mul (.int (-1)) (.var 7)))))) (.add (.mul (.mul (.add (.var 10) (.mul (.int (-1)) (.var 11))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 14) (.mul (.int (-1)) (.var 15))) (.mul (.add (.var 16) (.mul (.int (-1)) (.var 17))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 22) (.mul (.int (-1)) (.var 23))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 24) (.mul (.int (-1)) (.var 25))) (.mul (.add (.var 26) (.mul (.int (-1)) (.var 27))) (.add (.var 20) (.mul (.int (-1)) (.var 21)))))))) (.add (.add (.mul (.mul (.add (.var 28) (.mul (.int (-1)) (.var 29))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 30) (.mul (.int (-1)) (.var 31))) (.mul (.add (.var 32) (.mul (.int (-1)) (.var 33))) (.add (.var 20) (.mul (.int (-1)) (.var 21)))))) (.mul (.mul (.add (.var 34) (.mul (.int (-1)) (.var 35))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 36) (.mul (.int (-1)) (.var 37))) (.mul (.add (.var 38) (.mul (.int (-1)) (.var 39))) (.add (.var 20) (.mul (.int (-1)) (.var 21))))))) (.add (.mul (.mul (.add (.var 40) (.mul (.int (-1)) (.var 41))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 42) (.mul (.int (-1)) (.var 43))) (.mul (.add (.var 44) (.mul (.int (-1)) (.var 45))) (.add (.var 20) (.mul (.int (-1)) (.var 21)))))) (.mul (.mul (.add (.var 46) (.mul (.int (-1)) (.var 47))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 48) (.mul (.int (-1)) (.var 49))) (.mul (.add (.var 50) (.mul (.int (-1)) (.var 51))) (.add (.var 20) (.mul (.int (-1)) (.var 21))))))))) (.add (.add (.mul (.mul (.add (.var 52) (.mul (.int (-1)) (.var 53))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 54) (.mul (.int (-1)) (.var 55))) (.mul (.add (.var 56) (.mul (.int (-1)) (.var 57))) (.add (.var 20) (.mul (.int (-1)) (.var 21)))))) (.add (.mul (.mul (.add (.var 58) (.mul (.int (-1)) (.var 59))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 60) (.mul (.int (-1)) (.var 61))) (.mul (.add (.var 62) (.mul (.int (-1)) (.var 63))) (.add (.var 20) (.mul (.int (-1)) (.var 21)))))) (.mul (.mul (.add (.var 64) (.mul (.int (-1)) (.var 65))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 66) (.mul (.int (-1)) (.var 67))) (.mul (.add (.var 68) (.mul (.int (-1)) (.var 69))) (.add (.var 20) (.mul (.int (-1)) (.var 21)))))))) (.add (.add (.mul (.mul (.add (.var 70) (.mul (.int (-1)) (.var 71))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 72) (.mul (.int (-1)) (.var 73))) (.mul (.add (.var 74) (.mul (.int (-1)) (.var 75))) (.add (.var 20) (.mul (.int (-1)) (.var 21)))))) (.mul (.mul (.add (.var 76) (.mul (.int (-1)) (.var 77))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 78) (.mul (.int (-1)) (.var 79))) (.mul (.add (.var 80) (.mul (.int (-1)) (.var 81))) (.add (.var 20) (.mul (.int (-1)) (.var 21))))))) (.add (.mul (.mul (.add (.var 82) (.mul (.int (-1)) (.var 83))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 84) (.mul (.int (-1)) (.var 85))) (.mul (.add (.var 86) (.mul (.int (-1)) (.var 87))) (.add (.var 20) (.mul (.int (-1)) (.var 21)))))) (.mul (.mul (.add (.var 88) (.mul (.int (-1)) (.var 89))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 90) (.mul (.int (-1)) (.var 91))) (.mul (.add (.var 92) (.mul (.int (-1)) (.var 93))) (.add (.var 20) (.mul (.int (-1)) (.var 21))))))))))
def signedCircuit : Expr 47 := (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 4) (.var 3)))) (.add (.mul (.mul (.var 5) (.var 6)) (.mul (.var 7) (.mul (.var 8) (.var 9)))) (.mul (.mul (.var 11) (.var 6)) (.mul (.var 12) (.mul (.var 13) (.var 10)))))) (.add (.add (.mul (.mul (.var 14) (.var 6)) (.mul (.var 15) (.mul (.var 16) (.var 10)))) (.mul (.mul (.var 17) (.var 6)) (.mul (.var 18) (.mul (.var 19) (.var 10))))) (.add (.mul (.mul (.var 20) (.var 6)) (.mul (.var 21) (.mul (.var 22) (.var 10)))) (.mul (.mul (.var 23) (.var 6)) (.mul (.var 24) (.mul (.var 25) (.var 10))))))) (.add (.add (.mul (.mul (.var 26) (.var 6)) (.mul (.var 27) (.mul (.var 28) (.var 10)))) (.add (.mul (.mul (.var 29) (.var 6)) (.mul (.var 30) (.mul (.var 31) (.var 10)))) (.mul (.mul (.var 32) (.var 6)) (.mul (.var 33) (.mul (.var 34) (.var 10)))))) (.add (.add (.mul (.mul (.var 35) (.var 6)) (.mul (.var 36) (.mul (.var 37) (.var 10)))) (.mul (.mul (.var 38) (.var 6)) (.mul (.var 39) (.mul (.var 40) (.var 10))))) (.add (.mul (.mul (.var 41) (.var 6)) (.mul (.var 42) (.mul (.var 43) (.var 10)))) (.mul (.mul (.var 44) (.var 6)) (.mul (.var 45) (.mul (.var 46) (.var 10))))))))

theorem packed_bindings : ∀ j, packedValues j = (unsignedPolynomials j).eval (2^167) := by
  intro j
  fin_cases j
  · exact A811Component2TargetPackedLeaves.L0.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L0.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L1.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L1.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L2.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L2.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L35.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L35.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L46.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L46.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L79.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L79.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L80.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L80.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L81.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L81.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L135.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L135.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L136.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L136.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L155.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L155.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L168.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L168.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L169.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L169.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L203.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L203.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L221.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L221.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L222.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L222.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L254.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L254.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L272.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L272.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L273.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L273.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L305.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L305.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L323.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L323.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L324.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L324.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L356.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L356.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L374.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L374.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L375.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L375.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L407.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L407.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L425.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L425.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L426.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L426.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L458.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L458.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L476.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L476.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L477.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L477.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L509.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L509.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L527.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L527.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L528.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L528.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L560.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L560.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L578.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L578.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L579.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L579.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L611.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L611.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L629.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L629.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L630.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L630.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L662.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L662.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L680.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L680.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L681.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L681.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L713.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L713.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L731.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L731.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L732.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L732.packedNegative_binding
  · exact A811Component2TargetPackedLeaves.L764.packedPositive_binding
  · exact A811Component2TargetPackedLeaves.L764.packedNegative_binding

theorem mass_bindings : ∀ j, (unsignedPolynomials j).eval 1 = masses j := by
  intro j
  fin_cases j
  · exact A811Component2TargetLeaves.L0.massPositive
  · exact A811Component2TargetLeaves.L0.massNegative
  · exact A811Component2TargetLeaves.L1.massPositive
  · exact A811Component2TargetLeaves.L1.massNegative
  · exact A811Component2TargetLeaves.L2.massPositive
  · exact A811Component2TargetLeaves.L2.massNegative
  · exact A811Component2TargetLeaves.L35.massPositive
  · exact A811Component2TargetLeaves.L35.massNegative
  · exact A811Component2TargetLeaves.L46.massPositive
  · exact A811Component2TargetLeaves.L46.massNegative
  · exact A811Component2TargetLeaves.L79.massPositive
  · exact A811Component2TargetLeaves.L79.massNegative
  · exact A811Component2TargetLeaves.L80.massPositive
  · exact A811Component2TargetLeaves.L80.massNegative
  · exact A811Component2TargetLeaves.L81.massPositive
  · exact A811Component2TargetLeaves.L81.massNegative
  · exact A811Component2TargetLeaves.L135.massPositive
  · exact A811Component2TargetLeaves.L135.massNegative
  · exact A811Component2TargetLeaves.L136.massPositive
  · exact A811Component2TargetLeaves.L136.massNegative
  · exact A811Component2TargetLeaves.L155.massPositive
  · exact A811Component2TargetLeaves.L155.massNegative
  · exact A811Component2TargetLeaves.L168.massPositive
  · exact A811Component2TargetLeaves.L168.massNegative
  · exact A811Component2TargetLeaves.L169.massPositive
  · exact A811Component2TargetLeaves.L169.massNegative
  · exact A811Component2TargetLeaves.L203.massPositive
  · exact A811Component2TargetLeaves.L203.massNegative
  · exact A811Component2TargetLeaves.L221.massPositive
  · exact A811Component2TargetLeaves.L221.massNegative
  · exact A811Component2TargetLeaves.L222.massPositive
  · exact A811Component2TargetLeaves.L222.massNegative
  · exact A811Component2TargetLeaves.L254.massPositive
  · exact A811Component2TargetLeaves.L254.massNegative
  · exact A811Component2TargetLeaves.L272.massPositive
  · exact A811Component2TargetLeaves.L272.massNegative
  · exact A811Component2TargetLeaves.L273.massPositive
  · exact A811Component2TargetLeaves.L273.massNegative
  · exact A811Component2TargetLeaves.L305.massPositive
  · exact A811Component2TargetLeaves.L305.massNegative
  · exact A811Component2TargetLeaves.L323.massPositive
  · exact A811Component2TargetLeaves.L323.massNegative
  · exact A811Component2TargetLeaves.L324.massPositive
  · exact A811Component2TargetLeaves.L324.massNegative
  · exact A811Component2TargetLeaves.L356.massPositive
  · exact A811Component2TargetLeaves.L356.massNegative
  · exact A811Component2TargetLeaves.L374.massPositive
  · exact A811Component2TargetLeaves.L374.massNegative
  · exact A811Component2TargetLeaves.L375.massPositive
  · exact A811Component2TargetLeaves.L375.massNegative
  · exact A811Component2TargetLeaves.L407.massPositive
  · exact A811Component2TargetLeaves.L407.massNegative
  · exact A811Component2TargetLeaves.L425.massPositive
  · exact A811Component2TargetLeaves.L425.massNegative
  · exact A811Component2TargetLeaves.L426.massPositive
  · exact A811Component2TargetLeaves.L426.massNegative
  · exact A811Component2TargetLeaves.L458.massPositive
  · exact A811Component2TargetLeaves.L458.massNegative
  · exact A811Component2TargetLeaves.L476.massPositive
  · exact A811Component2TargetLeaves.L476.massNegative
  · exact A811Component2TargetLeaves.L477.massPositive
  · exact A811Component2TargetLeaves.L477.massNegative
  · exact A811Component2TargetLeaves.L509.massPositive
  · exact A811Component2TargetLeaves.L509.massNegative
  · exact A811Component2TargetLeaves.L527.massPositive
  · exact A811Component2TargetLeaves.L527.massNegative
  · exact A811Component2TargetLeaves.L528.massPositive
  · exact A811Component2TargetLeaves.L528.massNegative
  · exact A811Component2TargetLeaves.L560.massPositive
  · exact A811Component2TargetLeaves.L560.massNegative
  · exact A811Component2TargetLeaves.L578.massPositive
  · exact A811Component2TargetLeaves.L578.massNegative
  · exact A811Component2TargetLeaves.L579.massPositive
  · exact A811Component2TargetLeaves.L579.massNegative
  · exact A811Component2TargetLeaves.L611.massPositive
  · exact A811Component2TargetLeaves.L611.massNegative
  · exact A811Component2TargetLeaves.L629.massPositive
  · exact A811Component2TargetLeaves.L629.massNegative
  · exact A811Component2TargetLeaves.L630.massPositive
  · exact A811Component2TargetLeaves.L630.massNegative
  · exact A811Component2TargetLeaves.L662.massPositive
  · exact A811Component2TargetLeaves.L662.massNegative
  · exact A811Component2TargetLeaves.L680.massPositive
  · exact A811Component2TargetLeaves.L680.massNegative
  · exact A811Component2TargetLeaves.L681.massPositive
  · exact A811Component2TargetLeaves.L681.massNegative
  · exact A811Component2TargetLeaves.L713.massPositive
  · exact A811Component2TargetLeaves.L713.massNegative
  · exact A811Component2TargetLeaves.L731.massPositive
  · exact A811Component2TargetLeaves.L731.massNegative
  · exact A811Component2TargetLeaves.L732.massPositive
  · exact A811Component2TargetLeaves.L732.massNegative
  · exact A811Component2TargetLeaves.L764.massPositive
  · exact A811Component2TargetLeaves.L764.massNegative

theorem coefficient_budget : bound (fun j => (unsignedPolynomials j).eval 1) expandedCircuit ≤ 5319619285762619208037755042814430823997655875584 := by
  rw [funext mass_bindings]
  decide

theorem packed_check : digitsCheck (2^167) (2^167) 0
    (fastParts packedValues expandedCircuit).1 (fastParts packedValues expandedCircuit).2 = true := by decide

theorem expanded_polynomial_zero :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit = 0 :=
  zero_of_supplied_checks unsignedPolynomials expandedCircuit (2^167) 5319619285762619208037755042814430823997655875584
    packedValues packed_bindings coefficient_budget (by decide) [2^167]
    (by simp) (by decide) 0 (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact packed_check)

theorem signed_binding :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit =
      eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1553 (signedGroups j)) signedCircuit := by
  change ((((((A811Component2TargetLeaves.L0.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L0.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L1.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L1.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L2.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L2.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L46.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L46.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L35.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L35.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811Component2TargetLeaves.L79.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L79.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L81.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L81.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L135.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L135.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L136.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L136.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L168.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L168.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L169.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L169.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L203.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L203.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811Component2TargetLeaves.L221.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L221.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L222.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L222.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L254.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L254.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L272.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L272.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L273.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L273.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L305.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L305.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811Component2TargetLeaves.L323.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L323.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L324.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L324.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L356.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L356.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L374.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L374.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L375.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L375.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L407.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L407.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ)))))))) + (((((A811Component2TargetLeaves.L425.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L425.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L426.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L426.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L458.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L458.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811Component2TargetLeaves.L476.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L476.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L477.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L477.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L509.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L509.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L527.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L527.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L528.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L528.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L560.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L560.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811Component2TargetLeaves.L578.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L578.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L579.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L579.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L611.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L611.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L629.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L629.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L630.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L630.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L662.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L662.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811Component2TargetLeaves.L680.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L680.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L681.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L681.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L713.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L713.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811Component2TargetLeaves.L731.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L731.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L80.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L80.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811Component2TargetLeaves.L732.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L732.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811Component2TargetLeaves.L764.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L764.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811Component2TargetLeaves.L155.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811Component2TargetLeaves.L155.polynomialNegative.map (Nat.castRingHom ℤ))))))))) = ((((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L0.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L1.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L2.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L46.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L35.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L79.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L81.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L135.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L136.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L168.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L169.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L203.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L221.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L222.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L254.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L272.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L273.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L305.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L323.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L324.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L356.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L374.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L375.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L407.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups))))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L425.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L426.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L458.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L476.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L477.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L509.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L527.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L528.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L560.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L578.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L579.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L611.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L629.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L630.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L662.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L680.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L681.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L713.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L731.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L80.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L732.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L764.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1553 A811Component2TargetLeaves.L155.groups))))))))
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, ← A811Component2TargetLeaves.L0.signed_binding, ← A811Component2TargetLeaves.L1.signed_binding, ← A811Component2TargetLeaves.L2.signed_binding, ← A811Component2TargetLeaves.L35.signed_binding, ← A811Component2TargetLeaves.L46.signed_binding, ← A811Component2TargetLeaves.L79.signed_binding, ← A811Component2TargetLeaves.L80.signed_binding, ← A811Component2TargetLeaves.L81.signed_binding, ← A811Component2TargetLeaves.L135.signed_binding, ← A811Component2TargetLeaves.L136.signed_binding, ← A811Component2TargetLeaves.L155.signed_binding, ← A811Component2TargetLeaves.L168.signed_binding, ← A811Component2TargetLeaves.L169.signed_binding, ← A811Component2TargetLeaves.L203.signed_binding, ← A811Component2TargetLeaves.L221.signed_binding, ← A811Component2TargetLeaves.L222.signed_binding, ← A811Component2TargetLeaves.L254.signed_binding, ← A811Component2TargetLeaves.L272.signed_binding, ← A811Component2TargetLeaves.L273.signed_binding, ← A811Component2TargetLeaves.L305.signed_binding, ← A811Component2TargetLeaves.L323.signed_binding, ← A811Component2TargetLeaves.L324.signed_binding, ← A811Component2TargetLeaves.L356.signed_binding, ← A811Component2TargetLeaves.L374.signed_binding, ← A811Component2TargetLeaves.L375.signed_binding, ← A811Component2TargetLeaves.L407.signed_binding, ← A811Component2TargetLeaves.L425.signed_binding, ← A811Component2TargetLeaves.L426.signed_binding, ← A811Component2TargetLeaves.L458.signed_binding, ← A811Component2TargetLeaves.L476.signed_binding, ← A811Component2TargetLeaves.L477.signed_binding, ← A811Component2TargetLeaves.L509.signed_binding, ← A811Component2TargetLeaves.L527.signed_binding, ← A811Component2TargetLeaves.L528.signed_binding, ← A811Component2TargetLeaves.L560.signed_binding, ← A811Component2TargetLeaves.L578.signed_binding, ← A811Component2TargetLeaves.L579.signed_binding, ← A811Component2TargetLeaves.L611.signed_binding, ← A811Component2TargetLeaves.L629.signed_binding, ← A811Component2TargetLeaves.L630.signed_binding, ← A811Component2TargetLeaves.L662.signed_binding, ← A811Component2TargetLeaves.L680.signed_binding, ← A811Component2TargetLeaves.L681.signed_binding, ← A811Component2TargetLeaves.L713.signed_binding, ← A811Component2TargetLeaves.L731.signed_binding, ← A811Component2TargetLeaves.L732.signed_binding, ← A811Component2TargetLeaves.L764.signed_binding]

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
    · exact A811Component2TargetLeaves.L35.degreeW
    · exact A811Component2TargetLeaves.L35.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L46.degreeW
    · exact A811Component2TargetLeaves.L46.degreeH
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
    · exact A811Component2TargetLeaves.L135.degreeW
    · exact A811Component2TargetLeaves.L135.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L136.degreeW
    · exact A811Component2TargetLeaves.L136.degreeH
  · intro i
    fin_cases i
    · exact A811Component2TargetLeaves.L155.degreeW
    · exact A811Component2TargetLeaves.L155.degreeH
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
    · exact A811Component2TargetLeaves.L203.degreeW
    · exact A811Component2TargetLeaves.L203.degreeH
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
    · exact A811Component2TargetLeaves.L254.degreeW
    · exact A811Component2TargetLeaves.L254.degreeH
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
    · exact A811Component2TargetLeaves.L305.degreeW
    · exact A811Component2TargetLeaves.L305.degreeH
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
    · exact A811Component2TargetLeaves.L356.degreeW
    · exact A811Component2TargetLeaves.L356.degreeH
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
    · exact A811Component2TargetLeaves.L407.degreeW
    · exact A811Component2TargetLeaves.L407.degreeH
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
    · exact A811Component2TargetLeaves.L458.degreeW
    · exact A811Component2TargetLeaves.L458.degreeH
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
    · exact A811Component2TargetLeaves.L509.degreeW
    · exact A811Component2TargetLeaves.L509.degreeH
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
    · exact A811Component2TargetLeaves.L560.degreeW
    · exact A811Component2TargetLeaves.L560.degreeH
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
    · exact A811Component2TargetLeaves.L611.degreeW
    · exact A811Component2TargetLeaves.L611.degreeH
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
    · exact A811Component2TargetLeaves.L662.degreeW
    · exact A811Component2TargetLeaves.L662.degreeH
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
    · exact A811Component2TargetLeaves.L713.degreeW
    · exact A811Component2TargetLeaves.L713.degreeH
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
    · exact A811Component2TargetLeaves.L764.degreeW
    · exact A811Component2TargetLeaves.L764.degreeH

theorem symbolic_zero :
    eval (fun j => Recon.SparseBivariateCircuit.denote (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.zero_of_packed signedGroups signedCircuit 1552
    (by decide) degreeBoxes leaf_degrees (by decide) signed_packed_zero

theorem symbolic_value_zero {R : Type*} [CommRing R] (W H : R) :
    eval (fun j => Recon.SparseBivariateCircuit.value W H (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.value_zero_of_symbolic_zero signedGroups signedCircuit symbolic_zero W H

#print axioms symbolic_zero
#print axioms symbolic_value_zero
end JonesRec.Ore.Check.Ann.A811Component2TargetPackedCondition38
