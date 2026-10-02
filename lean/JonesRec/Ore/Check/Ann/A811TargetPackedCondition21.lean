import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L0
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L1
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L2
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B13
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B29
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L52
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L53
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L54
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B89
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L110
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L111
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B140
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L159
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L160
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B184
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L198
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L199
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B219
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L232
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L233
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B254
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L268
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L269
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B289
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L302
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L303
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B324
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L336
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L337
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B359
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L370
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L371
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B394
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L405
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L406
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B421
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L439
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L440
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B456
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L473
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L474
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B491
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L507
import JonesRec.Ore.Check.Ann.A811TargetPackedLeaves.L508
import JonesRec.Ore.Check.Ann.A811TargetPackedBatches.B526
import JonesRec.Recon.SuppliedPolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Scalar target condition 21, using the exact signed coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
This certifies one cleared symbolic scalar condition, not source-reduction
provenance, denominator regularity, full-state matching or Jones AnnAll. -/
namespace JonesRec.Ore.Check.Ann.A811TargetPackedCondition21
open Recon.PolynomialCircuit Recon.SuppliedPolynomialCircuit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def unsignedPolynomials : Fin 96 → Polynomial ℕ := ![A811TargetLeaves.L0.polynomialPositive,A811TargetLeaves.L0.polynomialNegative,A811TargetLeaves.L1.polynomialPositive,A811TargetLeaves.L1.polynomialNegative,A811TargetLeaves.L2.polynomialPositive,A811TargetLeaves.L2.polynomialNegative,A811TargetLeaves.L19.polynomialPositive,A811TargetLeaves.L19.polynomialNegative,A811TargetLeaves.L34.polynomialPositive,A811TargetLeaves.L34.polynomialNegative,A811TargetLeaves.L52.polynomialPositive,A811TargetLeaves.L52.polynomialNegative,A811TargetLeaves.L53.polynomialPositive,A811TargetLeaves.L53.polynomialNegative,A811TargetLeaves.L54.polynomialPositive,A811TargetLeaves.L54.polynomialNegative,A811TargetLeaves.L92.polynomialPositive,A811TargetLeaves.L92.polynomialNegative,A811TargetLeaves.L93.polynomialPositive,A811TargetLeaves.L93.polynomialNegative,A811TargetLeaves.L110.polynomialPositive,A811TargetLeaves.L110.polynomialNegative,A811TargetLeaves.L111.polynomialPositive,A811TargetLeaves.L111.polynomialNegative,A811TargetLeaves.L143.polynomialPositive,A811TargetLeaves.L143.polynomialNegative,A811TargetLeaves.L144.polynomialPositive,A811TargetLeaves.L144.polynomialNegative,A811TargetLeaves.L159.polynomialPositive,A811TargetLeaves.L159.polynomialNegative,A811TargetLeaves.L160.polynomialPositive,A811TargetLeaves.L160.polynomialNegative,A811TargetLeaves.L184.polynomialPositive,A811TargetLeaves.L184.polynomialNegative,A811TargetLeaves.L185.polynomialPositive,A811TargetLeaves.L185.polynomialNegative,A811TargetLeaves.L198.polynomialPositive,A811TargetLeaves.L198.polynomialNegative,A811TargetLeaves.L199.polynomialPositive,A811TargetLeaves.L199.polynomialNegative,A811TargetLeaves.L221.polynomialPositive,A811TargetLeaves.L221.polynomialNegative,A811TargetLeaves.L232.polynomialPositive,A811TargetLeaves.L232.polynomialNegative,A811TargetLeaves.L233.polynomialPositive,A811TargetLeaves.L233.polynomialNegative,A811TargetLeaves.L257.polynomialPositive,A811TargetLeaves.L257.polynomialNegative,A811TargetLeaves.L268.polynomialPositive,A811TargetLeaves.L268.polynomialNegative,A811TargetLeaves.L269.polynomialPositive,A811TargetLeaves.L269.polynomialNegative,A811TargetLeaves.L291.polynomialPositive,A811TargetLeaves.L291.polynomialNegative,A811TargetLeaves.L302.polynomialPositive,A811TargetLeaves.L302.polynomialNegative,A811TargetLeaves.L303.polynomialPositive,A811TargetLeaves.L303.polynomialNegative,A811TargetLeaves.L325.polynomialPositive,A811TargetLeaves.L325.polynomialNegative,A811TargetLeaves.L336.polynomialPositive,A811TargetLeaves.L336.polynomialNegative,A811TargetLeaves.L337.polynomialPositive,A811TargetLeaves.L337.polynomialNegative,A811TargetLeaves.L359.polynomialPositive,A811TargetLeaves.L359.polynomialNegative,A811TargetLeaves.L370.polynomialPositive,A811TargetLeaves.L370.polynomialNegative,A811TargetLeaves.L371.polynomialPositive,A811TargetLeaves.L371.polynomialNegative,A811TargetLeaves.L394.polynomialPositive,A811TargetLeaves.L394.polynomialNegative,A811TargetLeaves.L405.polynomialPositive,A811TargetLeaves.L405.polynomialNegative,A811TargetLeaves.L406.polynomialPositive,A811TargetLeaves.L406.polynomialNegative,A811TargetLeaves.L428.polynomialPositive,A811TargetLeaves.L428.polynomialNegative,A811TargetLeaves.L439.polynomialPositive,A811TargetLeaves.L439.polynomialNegative,A811TargetLeaves.L440.polynomialPositive,A811TargetLeaves.L440.polynomialNegative,A811TargetLeaves.L462.polynomialPositive,A811TargetLeaves.L462.polynomialNegative,A811TargetLeaves.L473.polynomialPositive,A811TargetLeaves.L473.polynomialNegative,A811TargetLeaves.L474.polynomialPositive,A811TargetLeaves.L474.polynomialNegative,A811TargetLeaves.L496.polynomialPositive,A811TargetLeaves.L496.polynomialNegative,A811TargetLeaves.L507.polynomialPositive,A811TargetLeaves.L507.polynomialNegative,A811TargetLeaves.L508.polynomialPositive,A811TargetLeaves.L508.polynomialNegative,A811TargetLeaves.L530.polynomialPositive,A811TargetLeaves.L530.polynomialNegative]
noncomputable def packedValues : Fin 96 → ℕ := ![A811TargetPackedLeaves.L0.packedPositive,A811TargetPackedLeaves.L0.packedNegative,A811TargetPackedLeaves.L1.packedPositive,A811TargetPackedLeaves.L1.packedNegative,A811TargetPackedLeaves.L2.packedPositive,A811TargetPackedLeaves.L2.packedNegative,A811TargetPackedLeaves.L19.packedPositive,A811TargetPackedLeaves.L19.packedNegative,A811TargetPackedLeaves.L34.packedPositive,A811TargetPackedLeaves.L34.packedNegative,A811TargetPackedLeaves.L52.packedPositive,A811TargetPackedLeaves.L52.packedNegative,A811TargetPackedLeaves.L53.packedPositive,A811TargetPackedLeaves.L53.packedNegative,A811TargetPackedLeaves.L54.packedPositive,A811TargetPackedLeaves.L54.packedNegative,A811TargetPackedLeaves.L92.packedPositive,A811TargetPackedLeaves.L92.packedNegative,A811TargetPackedLeaves.L93.packedPositive,A811TargetPackedLeaves.L93.packedNegative,A811TargetPackedLeaves.L110.packedPositive,A811TargetPackedLeaves.L110.packedNegative,A811TargetPackedLeaves.L111.packedPositive,A811TargetPackedLeaves.L111.packedNegative,A811TargetPackedLeaves.L143.packedPositive,A811TargetPackedLeaves.L143.packedNegative,A811TargetPackedLeaves.L144.packedPositive,A811TargetPackedLeaves.L144.packedNegative,A811TargetPackedLeaves.L159.packedPositive,A811TargetPackedLeaves.L159.packedNegative,A811TargetPackedLeaves.L160.packedPositive,A811TargetPackedLeaves.L160.packedNegative,A811TargetPackedLeaves.L184.packedPositive,A811TargetPackedLeaves.L184.packedNegative,A811TargetPackedLeaves.L185.packedPositive,A811TargetPackedLeaves.L185.packedNegative,A811TargetPackedLeaves.L198.packedPositive,A811TargetPackedLeaves.L198.packedNegative,A811TargetPackedLeaves.L199.packedPositive,A811TargetPackedLeaves.L199.packedNegative,A811TargetPackedLeaves.L221.packedPositive,A811TargetPackedLeaves.L221.packedNegative,A811TargetPackedLeaves.L232.packedPositive,A811TargetPackedLeaves.L232.packedNegative,A811TargetPackedLeaves.L233.packedPositive,A811TargetPackedLeaves.L233.packedNegative,A811TargetPackedLeaves.L257.packedPositive,A811TargetPackedLeaves.L257.packedNegative,A811TargetPackedLeaves.L268.packedPositive,A811TargetPackedLeaves.L268.packedNegative,A811TargetPackedLeaves.L269.packedPositive,A811TargetPackedLeaves.L269.packedNegative,A811TargetPackedLeaves.L291.packedPositive,A811TargetPackedLeaves.L291.packedNegative,A811TargetPackedLeaves.L302.packedPositive,A811TargetPackedLeaves.L302.packedNegative,A811TargetPackedLeaves.L303.packedPositive,A811TargetPackedLeaves.L303.packedNegative,A811TargetPackedLeaves.L325.packedPositive,A811TargetPackedLeaves.L325.packedNegative,A811TargetPackedLeaves.L336.packedPositive,A811TargetPackedLeaves.L336.packedNegative,A811TargetPackedLeaves.L337.packedPositive,A811TargetPackedLeaves.L337.packedNegative,A811TargetPackedLeaves.L359.packedPositive,A811TargetPackedLeaves.L359.packedNegative,A811TargetPackedLeaves.L370.packedPositive,A811TargetPackedLeaves.L370.packedNegative,A811TargetPackedLeaves.L371.packedPositive,A811TargetPackedLeaves.L371.packedNegative,A811TargetPackedLeaves.L394.packedPositive,A811TargetPackedLeaves.L394.packedNegative,A811TargetPackedLeaves.L405.packedPositive,A811TargetPackedLeaves.L405.packedNegative,A811TargetPackedLeaves.L406.packedPositive,A811TargetPackedLeaves.L406.packedNegative,A811TargetPackedLeaves.L428.packedPositive,A811TargetPackedLeaves.L428.packedNegative,A811TargetPackedLeaves.L439.packedPositive,A811TargetPackedLeaves.L439.packedNegative,A811TargetPackedLeaves.L440.packedPositive,A811TargetPackedLeaves.L440.packedNegative,A811TargetPackedLeaves.L462.packedPositive,A811TargetPackedLeaves.L462.packedNegative,A811TargetPackedLeaves.L473.packedPositive,A811TargetPackedLeaves.L473.packedNegative,A811TargetPackedLeaves.L474.packedPositive,A811TargetPackedLeaves.L474.packedNegative,A811TargetPackedLeaves.L496.packedPositive,A811TargetPackedLeaves.L496.packedNegative,A811TargetPackedLeaves.L507.packedPositive,A811TargetPackedLeaves.L507.packedNegative,A811TargetPackedLeaves.L508.packedPositive,A811TargetPackedLeaves.L508.packedNegative,A811TargetPackedLeaves.L530.packedPositive,A811TargetPackedLeaves.L530.packedNegative]
def masses : Fin 96 → ℕ := ![2210378005665743781884,2210378005665743781884,1,0,4096,4096,0,1,8,8,249745844524560627065660,249745844524560627065660,1,1,2048,2048,9,9,1,0,9293064011396412503717526,9293064011396412503717526,2048,2048,476,476,1,0,171241555570843447790952179,171241555570843447790952179,2048,2048,16256,16256,0,1,1491428906064758973886230580,1491428906064758973886230580,2048,2048,838535,838535,5331060356139515994973786715,5331060356139515994973786715,2048,2048,47354521,47354521,5845633078544389022159308612,5845633078544389022159308612,2048,2048,2763605835,2763605835,5845633078544389022159308612,5845633078544389022159308612,2048,2048,162847700039,162847700039,5331060356139515994973786715,5331060356139515994973786715,2048,2048,9634998236951,9634998236951,1491428906064758973886230580,1491428906064758973886230580,2048,2048,571271289768752,571271289768752,171241555570843447790952179,171241555570843447790952179,2048,2048,33926584025042463,33926584025042463,9293064011396412503717526,9293064011396412503717526,2048,2048,2015499482792592144,2015499482792592144,249745844524560627065660,249745844524560627065660,2048,2048,119768565775376227563,119768565775376227563,2210378005665743781884,2210378005665743781884,2048,2048,7120197581302928239464,7120197581302928239464]
def signedGroups : Fin 48 → List (ℕ × List (ℕ × ℤ)) := ![A811TargetLeaves.L0.groups,A811TargetLeaves.L1.groups,A811TargetLeaves.L2.groups,A811TargetLeaves.L19.groups,A811TargetLeaves.L34.groups,A811TargetLeaves.L52.groups,A811TargetLeaves.L53.groups,A811TargetLeaves.L54.groups,A811TargetLeaves.L92.groups,A811TargetLeaves.L93.groups,A811TargetLeaves.L110.groups,A811TargetLeaves.L111.groups,A811TargetLeaves.L143.groups,A811TargetLeaves.L144.groups,A811TargetLeaves.L159.groups,A811TargetLeaves.L160.groups,A811TargetLeaves.L184.groups,A811TargetLeaves.L185.groups,A811TargetLeaves.L198.groups,A811TargetLeaves.L199.groups,A811TargetLeaves.L221.groups,A811TargetLeaves.L232.groups,A811TargetLeaves.L233.groups,A811TargetLeaves.L257.groups,A811TargetLeaves.L268.groups,A811TargetLeaves.L269.groups,A811TargetLeaves.L291.groups,A811TargetLeaves.L302.groups,A811TargetLeaves.L303.groups,A811TargetLeaves.L325.groups,A811TargetLeaves.L336.groups,A811TargetLeaves.L337.groups,A811TargetLeaves.L359.groups,A811TargetLeaves.L370.groups,A811TargetLeaves.L371.groups,A811TargetLeaves.L394.groups,A811TargetLeaves.L405.groups,A811TargetLeaves.L406.groups,A811TargetLeaves.L428.groups,A811TargetLeaves.L439.groups,A811TargetLeaves.L440.groups,A811TargetLeaves.L462.groups,A811TargetLeaves.L473.groups,A811TargetLeaves.L474.groups,A811TargetLeaves.L496.groups,A811TargetLeaves.L507.groups,A811TargetLeaves.L508.groups,A811TargetLeaves.L530.groups]
def degreeBoxes : Fin 48 → Fin 2 → ℕ := ![![926,108],![0,0],![373,66],![4,2],![3,3],![944,116],![1,1],![360,58],![7,5],![5,4],![968,124],![339,50],![25,13],![4,4],![1000,132],![310,42],![50,21],![4,4],![1020,135],![280,36],![83,29],![1041,138],![245,30],![124,37],![1064,141],![205,24],![173,45],![1068,141],![181,21],![230,53],![1048,138],![155,18],![295,61],![1024,135],![126,15],![368,69],![996,132],![94,12],![449,77],![910,124],![92,12],![538,85],![814,116],![91,12],![635,93],![710,108],![90,12],![740,101]]
def expandedCircuit : Expr 96 := (.add (.add (.add (.mul (.mul (.add (.var 0) (.mul (.int (-1)) (.var 1))) (.add (.var 2) (.mul (.int (-1)) (.var 3)))) (.mul (.add (.var 4) (.mul (.int (-1)) (.var 5))) (.mul (.add (.var 8) (.mul (.int (-1)) (.var 9))) (.add (.var 6) (.mul (.int (-1)) (.var 7)))))) (.add (.mul (.mul (.add (.var 10) (.mul (.int (-1)) (.var 11))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 14) (.mul (.int (-1)) (.var 15))) (.mul (.add (.var 16) (.mul (.int (-1)) (.var 17))) (.add (.var 18) (.mul (.int (-1)) (.var 19)))))) (.mul (.mul (.add (.var 20) (.mul (.int (-1)) (.var 21))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 22) (.mul (.int (-1)) (.var 23))) (.mul (.add (.var 24) (.mul (.int (-1)) (.var 25))) (.add (.var 26) (.mul (.int (-1)) (.var 27)))))))) (.add (.add (.mul (.mul (.add (.var 28) (.mul (.int (-1)) (.var 29))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 30) (.mul (.int (-1)) (.var 31))) (.mul (.add (.var 32) (.mul (.int (-1)) (.var 33))) (.add (.var 34) (.mul (.int (-1)) (.var 35)))))) (.mul (.mul (.add (.var 36) (.mul (.int (-1)) (.var 37))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 38) (.mul (.int (-1)) (.var 39))) (.mul (.add (.var 40) (.mul (.int (-1)) (.var 41))) (.add (.var 26) (.mul (.int (-1)) (.var 27))))))) (.add (.mul (.mul (.add (.var 42) (.mul (.int (-1)) (.var 43))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 44) (.mul (.int (-1)) (.var 45))) (.mul (.add (.var 46) (.mul (.int (-1)) (.var 47))) (.add (.var 26) (.mul (.int (-1)) (.var 27)))))) (.mul (.mul (.add (.var 48) (.mul (.int (-1)) (.var 49))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 50) (.mul (.int (-1)) (.var 51))) (.mul (.add (.var 52) (.mul (.int (-1)) (.var 53))) (.add (.var 26) (.mul (.int (-1)) (.var 27))))))))) (.add (.add (.mul (.mul (.add (.var 54) (.mul (.int (-1)) (.var 55))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 56) (.mul (.int (-1)) (.var 57))) (.mul (.add (.var 58) (.mul (.int (-1)) (.var 59))) (.add (.var 34) (.mul (.int (-1)) (.var 35)))))) (.add (.mul (.mul (.add (.var 60) (.mul (.int (-1)) (.var 61))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 62) (.mul (.int (-1)) (.var 63))) (.mul (.add (.var 64) (.mul (.int (-1)) (.var 65))) (.add (.var 34) (.mul (.int (-1)) (.var 35)))))) (.mul (.mul (.add (.var 66) (.mul (.int (-1)) (.var 67))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 68) (.mul (.int (-1)) (.var 69))) (.mul (.add (.var 70) (.mul (.int (-1)) (.var 71))) (.add (.var 26) (.mul (.int (-1)) (.var 27)))))))) (.add (.add (.mul (.mul (.add (.var 72) (.mul (.int (-1)) (.var 73))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 74) (.mul (.int (-1)) (.var 75))) (.mul (.add (.var 76) (.mul (.int (-1)) (.var 77))) (.add (.var 34) (.mul (.int (-1)) (.var 35)))))) (.mul (.mul (.add (.var 78) (.mul (.int (-1)) (.var 79))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 80) (.mul (.int (-1)) (.var 81))) (.mul (.add (.var 82) (.mul (.int (-1)) (.var 83))) (.add (.var 34) (.mul (.int (-1)) (.var 35))))))) (.add (.mul (.mul (.add (.var 84) (.mul (.int (-1)) (.var 85))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 86) (.mul (.int (-1)) (.var 87))) (.mul (.add (.var 88) (.mul (.int (-1)) (.var 89))) (.add (.var 26) (.mul (.int (-1)) (.var 27)))))) (.mul (.mul (.add (.var 90) (.mul (.int (-1)) (.var 91))) (.add (.var 12) (.mul (.int (-1)) (.var 13)))) (.mul (.add (.var 92) (.mul (.int (-1)) (.var 93))) (.mul (.add (.var 94) (.mul (.int (-1)) (.var 95))) (.add (.var 34) (.mul (.int (-1)) (.var 35))))))))))
def signedCircuit : Expr 48 := (.add (.add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 4) (.var 3)))) (.add (.mul (.mul (.var 5) (.var 6)) (.mul (.var 7) (.mul (.var 8) (.var 9)))) (.mul (.mul (.var 10) (.var 6)) (.mul (.var 11) (.mul (.var 12) (.var 13)))))) (.add (.add (.mul (.mul (.var 14) (.var 6)) (.mul (.var 15) (.mul (.var 16) (.var 17)))) (.mul (.mul (.var 18) (.var 6)) (.mul (.var 19) (.mul (.var 20) (.var 13))))) (.add (.mul (.mul (.var 21) (.var 6)) (.mul (.var 22) (.mul (.var 23) (.var 13)))) (.mul (.mul (.var 24) (.var 6)) (.mul (.var 25) (.mul (.var 26) (.var 13))))))) (.add (.add (.mul (.mul (.var 27) (.var 6)) (.mul (.var 28) (.mul (.var 29) (.var 17)))) (.add (.mul (.mul (.var 30) (.var 6)) (.mul (.var 31) (.mul (.var 32) (.var 17)))) (.mul (.mul (.var 33) (.var 6)) (.mul (.var 34) (.mul (.var 35) (.var 13)))))) (.add (.add (.mul (.mul (.var 36) (.var 6)) (.mul (.var 37) (.mul (.var 38) (.var 17)))) (.mul (.mul (.var 39) (.var 6)) (.mul (.var 40) (.mul (.var 41) (.var 17))))) (.add (.mul (.mul (.var 42) (.var 6)) (.mul (.var 43) (.mul (.var 44) (.var 13)))) (.mul (.mul (.var 45) (.var 6)) (.mul (.var 46) (.mul (.var 47) (.var 17))))))))

theorem packed_bindings : ∀ j, packedValues j = (unsignedPolynomials j).eval (2^166) := by
  intro j
  fin_cases j
  · exact A811TargetPackedLeaves.L0.packedPositive_binding
  · exact A811TargetPackedLeaves.L0.packedNegative_binding
  · exact A811TargetPackedLeaves.L1.packedPositive_binding
  · exact A811TargetPackedLeaves.L1.packedNegative_binding
  · exact A811TargetPackedLeaves.L2.packedPositive_binding
  · exact A811TargetPackedLeaves.L2.packedNegative_binding
  · exact A811TargetPackedLeaves.L19.packedPositive_binding
  · exact A811TargetPackedLeaves.L19.packedNegative_binding
  · exact A811TargetPackedLeaves.L34.packedPositive_binding
  · exact A811TargetPackedLeaves.L34.packedNegative_binding
  · exact A811TargetPackedLeaves.L52.packedPositive_binding
  · exact A811TargetPackedLeaves.L52.packedNegative_binding
  · exact A811TargetPackedLeaves.L53.packedPositive_binding
  · exact A811TargetPackedLeaves.L53.packedNegative_binding
  · exact A811TargetPackedLeaves.L54.packedPositive_binding
  · exact A811TargetPackedLeaves.L54.packedNegative_binding
  · exact A811TargetPackedLeaves.L92.packedPositive_binding
  · exact A811TargetPackedLeaves.L92.packedNegative_binding
  · exact A811TargetPackedLeaves.L93.packedPositive_binding
  · exact A811TargetPackedLeaves.L93.packedNegative_binding
  · exact A811TargetPackedLeaves.L110.packedPositive_binding
  · exact A811TargetPackedLeaves.L110.packedNegative_binding
  · exact A811TargetPackedLeaves.L111.packedPositive_binding
  · exact A811TargetPackedLeaves.L111.packedNegative_binding
  · exact A811TargetPackedLeaves.L143.packedPositive_binding
  · exact A811TargetPackedLeaves.L143.packedNegative_binding
  · exact A811TargetPackedLeaves.L144.packedPositive_binding
  · exact A811TargetPackedLeaves.L144.packedNegative_binding
  · exact A811TargetPackedLeaves.L159.packedPositive_binding
  · exact A811TargetPackedLeaves.L159.packedNegative_binding
  · exact A811TargetPackedLeaves.L160.packedPositive_binding
  · exact A811TargetPackedLeaves.L160.packedNegative_binding
  · exact A811TargetPackedLeaves.L184.packedPositive_binding
  · exact A811TargetPackedLeaves.L184.packedNegative_binding
  · exact A811TargetPackedLeaves.L185.packedPositive_binding
  · exact A811TargetPackedLeaves.L185.packedNegative_binding
  · exact A811TargetPackedLeaves.L198.packedPositive_binding
  · exact A811TargetPackedLeaves.L198.packedNegative_binding
  · exact A811TargetPackedLeaves.L199.packedPositive_binding
  · exact A811TargetPackedLeaves.L199.packedNegative_binding
  · exact A811TargetPackedLeaves.L221.packedPositive_binding
  · exact A811TargetPackedLeaves.L221.packedNegative_binding
  · exact A811TargetPackedLeaves.L232.packedPositive_binding
  · exact A811TargetPackedLeaves.L232.packedNegative_binding
  · exact A811TargetPackedLeaves.L233.packedPositive_binding
  · exact A811TargetPackedLeaves.L233.packedNegative_binding
  · exact A811TargetPackedLeaves.L257.packedPositive_binding
  · exact A811TargetPackedLeaves.L257.packedNegative_binding
  · exact A811TargetPackedLeaves.L268.packedPositive_binding
  · exact A811TargetPackedLeaves.L268.packedNegative_binding
  · exact A811TargetPackedLeaves.L269.packedPositive_binding
  · exact A811TargetPackedLeaves.L269.packedNegative_binding
  · exact A811TargetPackedLeaves.L291.packedPositive_binding
  · exact A811TargetPackedLeaves.L291.packedNegative_binding
  · exact A811TargetPackedLeaves.L302.packedPositive_binding
  · exact A811TargetPackedLeaves.L302.packedNegative_binding
  · exact A811TargetPackedLeaves.L303.packedPositive_binding
  · exact A811TargetPackedLeaves.L303.packedNegative_binding
  · exact A811TargetPackedLeaves.L325.packedPositive_binding
  · exact A811TargetPackedLeaves.L325.packedNegative_binding
  · exact A811TargetPackedLeaves.L336.packedPositive_binding
  · exact A811TargetPackedLeaves.L336.packedNegative_binding
  · exact A811TargetPackedLeaves.L337.packedPositive_binding
  · exact A811TargetPackedLeaves.L337.packedNegative_binding
  · exact A811TargetPackedLeaves.L359.packedPositive_binding
  · exact A811TargetPackedLeaves.L359.packedNegative_binding
  · exact A811TargetPackedLeaves.L370.packedPositive_binding
  · exact A811TargetPackedLeaves.L370.packedNegative_binding
  · exact A811TargetPackedLeaves.L371.packedPositive_binding
  · exact A811TargetPackedLeaves.L371.packedNegative_binding
  · exact A811TargetPackedLeaves.L394.packedPositive_binding
  · exact A811TargetPackedLeaves.L394.packedNegative_binding
  · exact A811TargetPackedLeaves.L405.packedPositive_binding
  · exact A811TargetPackedLeaves.L405.packedNegative_binding
  · exact A811TargetPackedLeaves.L406.packedPositive_binding
  · exact A811TargetPackedLeaves.L406.packedNegative_binding
  · exact A811TargetPackedLeaves.L428.packedPositive_binding
  · exact A811TargetPackedLeaves.L428.packedNegative_binding
  · exact A811TargetPackedLeaves.L439.packedPositive_binding
  · exact A811TargetPackedLeaves.L439.packedNegative_binding
  · exact A811TargetPackedLeaves.L440.packedPositive_binding
  · exact A811TargetPackedLeaves.L440.packedNegative_binding
  · exact A811TargetPackedLeaves.L462.packedPositive_binding
  · exact A811TargetPackedLeaves.L462.packedNegative_binding
  · exact A811TargetPackedLeaves.L473.packedPositive_binding
  · exact A811TargetPackedLeaves.L473.packedNegative_binding
  · exact A811TargetPackedLeaves.L474.packedPositive_binding
  · exact A811TargetPackedLeaves.L474.packedNegative_binding
  · exact A811TargetPackedLeaves.L496.packedPositive_binding
  · exact A811TargetPackedLeaves.L496.packedNegative_binding
  · exact A811TargetPackedLeaves.L507.packedPositive_binding
  · exact A811TargetPackedLeaves.L507.packedNegative_binding
  · exact A811TargetPackedLeaves.L508.packedPositive_binding
  · exact A811TargetPackedLeaves.L508.packedNegative_binding
  · exact A811TargetPackedLeaves.L530.packedPositive_binding
  · exact A811TargetPackedLeaves.L530.packedNegative_binding

theorem mass_bindings : ∀ j, (unsignedPolynomials j).eval 1 = masses j := by
  intro j
  fin_cases j
  · exact A811TargetLeaves.L0.massPositive
  · exact A811TargetLeaves.L0.massNegative
  · exact A811TargetLeaves.L1.massPositive
  · exact A811TargetLeaves.L1.massNegative
  · exact A811TargetLeaves.L2.massPositive
  · exact A811TargetLeaves.L2.massNegative
  · exact A811TargetLeaves.L19.massPositive
  · exact A811TargetLeaves.L19.massNegative
  · exact A811TargetLeaves.L34.massPositive
  · exact A811TargetLeaves.L34.massNegative
  · exact A811TargetLeaves.L52.massPositive
  · exact A811TargetLeaves.L52.massNegative
  · exact A811TargetLeaves.L53.massPositive
  · exact A811TargetLeaves.L53.massNegative
  · exact A811TargetLeaves.L54.massPositive
  · exact A811TargetLeaves.L54.massNegative
  · exact A811TargetLeaves.L92.massPositive
  · exact A811TargetLeaves.L92.massNegative
  · exact A811TargetLeaves.L93.massPositive
  · exact A811TargetLeaves.L93.massNegative
  · exact A811TargetLeaves.L110.massPositive
  · exact A811TargetLeaves.L110.massNegative
  · exact A811TargetLeaves.L111.massPositive
  · exact A811TargetLeaves.L111.massNegative
  · exact A811TargetLeaves.L143.massPositive
  · exact A811TargetLeaves.L143.massNegative
  · exact A811TargetLeaves.L144.massPositive
  · exact A811TargetLeaves.L144.massNegative
  · exact A811TargetLeaves.L159.massPositive
  · exact A811TargetLeaves.L159.massNegative
  · exact A811TargetLeaves.L160.massPositive
  · exact A811TargetLeaves.L160.massNegative
  · exact A811TargetLeaves.L184.massPositive
  · exact A811TargetLeaves.L184.massNegative
  · exact A811TargetLeaves.L185.massPositive
  · exact A811TargetLeaves.L185.massNegative
  · exact A811TargetLeaves.L198.massPositive
  · exact A811TargetLeaves.L198.massNegative
  · exact A811TargetLeaves.L199.massPositive
  · exact A811TargetLeaves.L199.massNegative
  · exact A811TargetLeaves.L221.massPositive
  · exact A811TargetLeaves.L221.massNegative
  · exact A811TargetLeaves.L232.massPositive
  · exact A811TargetLeaves.L232.massNegative
  · exact A811TargetLeaves.L233.massPositive
  · exact A811TargetLeaves.L233.massNegative
  · exact A811TargetLeaves.L257.massPositive
  · exact A811TargetLeaves.L257.massNegative
  · exact A811TargetLeaves.L268.massPositive
  · exact A811TargetLeaves.L268.massNegative
  · exact A811TargetLeaves.L269.massPositive
  · exact A811TargetLeaves.L269.massNegative
  · exact A811TargetLeaves.L291.massPositive
  · exact A811TargetLeaves.L291.massNegative
  · exact A811TargetLeaves.L302.massPositive
  · exact A811TargetLeaves.L302.massNegative
  · exact A811TargetLeaves.L303.massPositive
  · exact A811TargetLeaves.L303.massNegative
  · exact A811TargetLeaves.L325.massPositive
  · exact A811TargetLeaves.L325.massNegative
  · exact A811TargetLeaves.L336.massPositive
  · exact A811TargetLeaves.L336.massNegative
  · exact A811TargetLeaves.L337.massPositive
  · exact A811TargetLeaves.L337.massNegative
  · exact A811TargetLeaves.L359.massPositive
  · exact A811TargetLeaves.L359.massNegative
  · exact A811TargetLeaves.L370.massPositive
  · exact A811TargetLeaves.L370.massNegative
  · exact A811TargetLeaves.L371.massPositive
  · exact A811TargetLeaves.L371.massNegative
  · exact A811TargetLeaves.L394.massPositive
  · exact A811TargetLeaves.L394.massNegative
  · exact A811TargetLeaves.L405.massPositive
  · exact A811TargetLeaves.L405.massNegative
  · exact A811TargetLeaves.L406.massPositive
  · exact A811TargetLeaves.L406.massNegative
  · exact A811TargetLeaves.L428.massPositive
  · exact A811TargetLeaves.L428.massNegative
  · exact A811TargetLeaves.L439.massPositive
  · exact A811TargetLeaves.L439.massNegative
  · exact A811TargetLeaves.L440.massPositive
  · exact A811TargetLeaves.L440.massNegative
  · exact A811TargetLeaves.L462.massPositive
  · exact A811TargetLeaves.L462.massNegative
  · exact A811TargetLeaves.L473.massPositive
  · exact A811TargetLeaves.L473.massNegative
  · exact A811TargetLeaves.L474.massPositive
  · exact A811TargetLeaves.L474.massNegative
  · exact A811TargetLeaves.L496.massPositive
  · exact A811TargetLeaves.L496.massNegative
  · exact A811TargetLeaves.L507.massPositive
  · exact A811TargetLeaves.L507.massNegative
  · exact A811TargetLeaves.L508.massPositive
  · exact A811TargetLeaves.L508.massNegative
  · exact A811TargetLeaves.L530.massPositive
  · exact A811TargetLeaves.L530.massNegative

theorem coefficient_budget : bound (fun j => (unsignedPolynomials j).eval 1) expandedCircuit ≤ 2329614093434348218978687307315552637992220000256 := by
  rw [funext mass_bindings]
  decide

theorem packed_check : digitsCheck (2^166) (2^166) 0
    (fastParts packedValues expandedCircuit).1 (fastParts packedValues expandedCircuit).2 = true := by decide

theorem expanded_polynomial_zero :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit = 0 :=
  zero_of_supplied_checks unsignedPolynomials expandedCircuit (2^166) 2329614093434348218978687307315552637992220000256
    packedValues packed_bindings coefficient_budget (by decide) [2^166]
    (by simp) (by decide) 0 (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact packed_check)

theorem signed_binding :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit =
      eval (fun j => Recon.SparseHornerPolynomial.nestedDenote 1548 (signedGroups j)) signedCircuit := by
  change ((((((A811TargetLeaves.L0.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L0.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L1.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L1.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L2.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L2.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L34.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L34.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L19.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L19.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811TargetLeaves.L52.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L52.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L54.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L54.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L92.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L92.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L93.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L93.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L110.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L110.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L111.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L111.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L143.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L143.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L144.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L144.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811TargetLeaves.L159.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L159.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L160.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L160.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L184.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L184.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L185.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L185.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L198.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L198.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L199.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L199.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L221.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L221.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L144.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L144.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811TargetLeaves.L232.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L232.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L233.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L233.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L257.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L257.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L144.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L144.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L268.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L268.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L269.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L269.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L291.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L291.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L144.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L144.polynomialNegative.map (Nat.castRingHom ℤ)))))))) + (((((A811TargetLeaves.L302.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L302.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L303.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L303.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L325.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L325.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L185.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L185.polynomialNegative.map (Nat.castRingHom ℤ))))) + ((((A811TargetLeaves.L336.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L336.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L337.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L337.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L359.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L359.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L185.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L185.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L370.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L370.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L371.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L371.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L394.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L394.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L144.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L144.polynomialNegative.map (Nat.castRingHom ℤ))))))) + (((((A811TargetLeaves.L405.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L405.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L406.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L406.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L428.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L428.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L185.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L185.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L439.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L439.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L440.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L440.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L462.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L462.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L185.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L185.polynomialNegative.map (Nat.castRingHom ℤ)))))) + ((((A811TargetLeaves.L473.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L473.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L474.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L474.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L496.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L496.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L144.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L144.polynomialNegative.map (Nat.castRingHom ℤ))))) + (((A811TargetLeaves.L507.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L507.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L53.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L53.polynomialNegative.map (Nat.castRingHom ℤ))) * ((A811TargetLeaves.L508.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L508.polynomialNegative.map (Nat.castRingHom ℤ)) * ((A811TargetLeaves.L530.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L530.polynomialNegative.map (Nat.castRingHom ℤ)) * (A811TargetLeaves.L185.polynomialPositive.map (Nat.castRingHom ℤ) + ((-1 : ℤ) : Polynomial ℤ) * A811TargetLeaves.L185.polynomialNegative.map (Nat.castRingHom ℤ))))))))) = ((((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L0.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L1.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L2.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L34.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L19.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L52.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L54.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L92.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L93.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L110.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L111.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L143.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L144.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L159.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L160.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L184.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L185.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L198.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L199.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L221.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L144.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L232.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L233.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L257.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L144.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L268.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L269.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L291.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L144.groups))))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L302.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L303.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L325.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L185.groups)))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L336.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L337.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L359.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L185.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L370.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L371.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L394.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L144.groups)))))) + (((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L405.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L406.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L428.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L185.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L439.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L440.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L462.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L185.groups))))) + ((((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L473.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L474.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L496.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L144.groups)))) + (((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L507.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L53.groups)) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L508.groups) * ((Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L530.groups) * (Recon.SparseHornerPolynomial.nestedDenote 1548 A811TargetLeaves.L185.groups))))))))
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, ← A811TargetLeaves.L0.signed_binding, ← A811TargetLeaves.L1.signed_binding, ← A811TargetLeaves.L2.signed_binding, ← A811TargetLeaves.L19.signed_binding, ← A811TargetLeaves.L34.signed_binding, ← A811TargetLeaves.L52.signed_binding, ← A811TargetLeaves.L53.signed_binding, ← A811TargetLeaves.L54.signed_binding, ← A811TargetLeaves.L92.signed_binding, ← A811TargetLeaves.L93.signed_binding, ← A811TargetLeaves.L110.signed_binding, ← A811TargetLeaves.L111.signed_binding, ← A811TargetLeaves.L143.signed_binding, ← A811TargetLeaves.L144.signed_binding, ← A811TargetLeaves.L159.signed_binding, ← A811TargetLeaves.L160.signed_binding, ← A811TargetLeaves.L184.signed_binding, ← A811TargetLeaves.L185.signed_binding, ← A811TargetLeaves.L198.signed_binding, ← A811TargetLeaves.L199.signed_binding, ← A811TargetLeaves.L221.signed_binding, ← A811TargetLeaves.L232.signed_binding, ← A811TargetLeaves.L233.signed_binding, ← A811TargetLeaves.L257.signed_binding, ← A811TargetLeaves.L268.signed_binding, ← A811TargetLeaves.L269.signed_binding, ← A811TargetLeaves.L291.signed_binding, ← A811TargetLeaves.L302.signed_binding, ← A811TargetLeaves.L303.signed_binding, ← A811TargetLeaves.L325.signed_binding, ← A811TargetLeaves.L336.signed_binding, ← A811TargetLeaves.L337.signed_binding, ← A811TargetLeaves.L359.signed_binding, ← A811TargetLeaves.L370.signed_binding, ← A811TargetLeaves.L371.signed_binding, ← A811TargetLeaves.L394.signed_binding, ← A811TargetLeaves.L405.signed_binding, ← A811TargetLeaves.L406.signed_binding, ← A811TargetLeaves.L428.signed_binding, ← A811TargetLeaves.L439.signed_binding, ← A811TargetLeaves.L440.signed_binding, ← A811TargetLeaves.L462.signed_binding, ← A811TargetLeaves.L473.signed_binding, ← A811TargetLeaves.L474.signed_binding, ← A811TargetLeaves.L496.signed_binding, ← A811TargetLeaves.L507.signed_binding, ← A811TargetLeaves.L508.signed_binding, ← A811TargetLeaves.L530.signed_binding]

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
    · exact A811TargetLeaves.L19.degreeW
    · exact A811TargetLeaves.L19.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L34.degreeW
    · exact A811TargetLeaves.L34.degreeH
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
    · exact A811TargetLeaves.L92.degreeW
    · exact A811TargetLeaves.L92.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L93.degreeW
    · exact A811TargetLeaves.L93.degreeH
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
    · exact A811TargetLeaves.L143.degreeW
    · exact A811TargetLeaves.L143.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L144.degreeW
    · exact A811TargetLeaves.L144.degreeH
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
    · exact A811TargetLeaves.L184.degreeW
    · exact A811TargetLeaves.L184.degreeH
  · intro i
    fin_cases i
    · exact A811TargetLeaves.L185.degreeW
    · exact A811TargetLeaves.L185.degreeH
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
    · exact A811TargetLeaves.L221.degreeW
    · exact A811TargetLeaves.L221.degreeH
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
    · exact A811TargetLeaves.L257.degreeW
    · exact A811TargetLeaves.L257.degreeH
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
    · exact A811TargetLeaves.L291.degreeW
    · exact A811TargetLeaves.L291.degreeH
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
    · exact A811TargetLeaves.L325.degreeW
    · exact A811TargetLeaves.L325.degreeH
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
    · exact A811TargetLeaves.L359.degreeW
    · exact A811TargetLeaves.L359.degreeH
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
    · exact A811TargetLeaves.L394.degreeW
    · exact A811TargetLeaves.L394.degreeH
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
    · exact A811TargetLeaves.L428.degreeW
    · exact A811TargetLeaves.L428.degreeH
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
    · exact A811TargetLeaves.L462.degreeW
    · exact A811TargetLeaves.L462.degreeH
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
    · exact A811TargetLeaves.L496.degreeW
    · exact A811TargetLeaves.L496.degreeH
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
    · exact A811TargetLeaves.L530.degreeW
    · exact A811TargetLeaves.L530.degreeH

theorem symbolic_zero :
    eval (fun j => Recon.SparseBivariateCircuit.denote (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.zero_of_packed signedGroups signedCircuit 1547
    (by decide) degreeBoxes leaf_degrees (by decide) signed_packed_zero

theorem symbolic_value_zero {R : Type*} [CommRing R] (W H : R) :
    eval (fun j => Recon.SparseBivariateCircuit.value W H (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.value_zero_of_symbolic_zero signedGroups signedCircuit symbolic_zero W H

#print axioms symbolic_zero
#print axioms symbolic_value_zero
end JonesRec.Ore.Check.Ann.A811TargetPackedCondition21
