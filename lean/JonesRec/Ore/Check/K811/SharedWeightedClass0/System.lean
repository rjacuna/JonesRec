import JonesRec.Ore.Native.WitFast
import JonesRec.Ore.Sys.SystemPacked
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.Dec
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! Untrusted specialized class data; no source binding or minimality claim. -/
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
def c : SysCert := { g := 2, n := 12, k := 2, roots0 := [{ gamma := 6, factor := [(-8192 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 6, factor := [(-2048 / 1 : ℚ), (1 / 1 : ℚ)], mult := 2 },
{ gamma := 3, factor := [(128 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 3, factor := [(64 / 1 : ℚ), (1 / 1 : ℚ)], mult := 3 },
{ gamma := 0, factor := [(-8 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 0, factor := [(-4 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := (-2), factor := [(-1 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := (-2), factor := [(-1 / 2 : ℚ), (1 / 1 : ℚ)], mult := 2 }], rootsoo := [{ gamma := (-2), factor := [(-1 / 64 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := (-2), factor := [(-1 / 32 : ℚ), (1 / 1 : ℚ)], mult := 2 },
{ gamma := 0, factor := [(-1 / 4 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 0, factor := [(-1 / 8 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 3, factor := [(4 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 3, factor := [(8 / 1 : ℚ), (1 / 1 : ℚ)], mult := 3 },
{ gamma := 6, factor := [(-32 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 6, factor := [(-128 / 1 : ℚ), (1 / 1 : ℚ)], mult := 2 }], orbits := [{ can := [(1 / 1 : ℚ), (1 / 1 : ℚ)], a := (-12), b := (-2), pts := [((-12), 1, 0), ((-11), 1, 0), ((-10), 1, 0), ((-9), 1, 0), ((-8), 1, 0), ((-6), 0, 1), ((-5), 0, 1), ((-4), 0, 1), ((-3), 0, 1), ((-2), 0, 1)], unimodular := true },
{ can := [(-1 / 1 : ℚ), (1 / 1 : ℚ)], a := (-13), b := (-1), pts := [((-13), 0, 1), ((-12), 1, 0), ((-11), 1, 0), ((-10), 1, 0), ((-9), 1, 0), ((-8), 1, 0), ((-6), 0, 1), ((-5), 0, 1), ((-4), 0, 1), ((-3), 0, 1), ((-2), 0, 1), ((-1), 1, 0)], unimodular := true },
{ can := [(-2 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ)], a := (-13), b := (-2), pts := [((-13), 1, 0), ((-12), 1, 0), ((-11), 1, 0), ((-10), 1, 0), ((-9), 1, 0), ((-8), 1, 0), ((-7), 0, 1), ((-6), 0, 1), ((-5), 0, 1), ((-4), 0, 1), ((-3), 0, 1), ((-2), 0, 1)], unimodular := true },
{ can := [(8589934592 / 1 : ℚ), (-61537217675264 / 55 : ℚ), (4220446861950976 / 55 : ℚ), (-178866362690568192 / 55 : ℚ), (5044456619303043072 / 55 : ℚ), (-19786910004499693568 / 11 : ℚ), (1376569171991646377472 / 55 : ℚ), (-2702035397045564514672 / 11 : ℚ), (89488630926118278580379 / 55 : ℚ), (-287348074637779966065053 / 44 : ℚ), (133899041409579901798619033 / 7040 : ℚ), (-8495747425376121105691009957 / 28160 : ℚ), (2619427968677553683353997579213 / 450560 : ℚ), (-11082311098116586018579754267413 / 163840 : ℚ), (15725522569326401932732621088714767 / 28835840 : ℚ), (-191115406613825632369212727966768007 / 57671680 : ℚ), (29258402716106739580836760747144879319 / 1845493760 : ℚ), (-56451980663630955643426721510003296041 / 922746880 : ℚ), (11408873888591454840054553239737483711443 / 59055800320 : ℚ), (-59552324135596617603280888287824808299761 / 118111600640 : ℚ), (2075250820062326228910326445485102919511199 / 1889785610240 : ℚ), (-7650935239034302219108550094399482862247067 / 3779571220480 : ℚ), (24446839086412730249053182900180879215149197 / 7559142440960 : ℚ), (-139811809877908079974816846639262736099957759 / 30236569763840 : ℚ), (2907507363877759735924724311164988504375646361 / 483785116221440 : ℚ), (-1611062270831634150495587939030308676442503757 / 241892558110720 : ℚ), (8611877124928191076055314293287650635460452497 / 1935140464885760 : ℚ), (64287617449875672059788933179209142729634780879 / 15481123719086080 : ℚ), (-1351445272254075056484557819285798948596835885563 / 61924494876344320 : ℚ), (1155210384475771565831458470558666081754592075163 / 24769797950537728 : ℚ), (-17485900071797586359519170213089896245439308216279 / 247697979505377280 : ℚ), (10333909649649234749083852211156571859722368177883 / 123848989752688640 : ℚ), (-19721144312242644607375087266215605556384529069547 / 247697979505377280 : ℚ), (123133228488540497472347998680467048329600310917253 / 1981583836043018240 : ℚ), (-19721144312242644607375087266215605556384529069547 / 495395959010754560 : ℚ), (10333909649649234749083852211156571859722368177883 / 495395959010754560 : ℚ), (-17485900071797586359519170213089896245439308216279 / 1981583836043018240 : ℚ), (1155210384475771565831458470558666081754592075163 / 396316767208603648 : ℚ), (-1351445272254075056484557819285798948596835885563 / 1981583836043018240 : ℚ), (64287617449875672059788933179209142729634780879 / 990791918021509120 : ℚ), (8611877124928191076055314293287650635460452497 / 247697979505377280 : ℚ), (-1611062270831634150495587939030308676442503757 / 61924494876344320 : ℚ), (2907507363877759735924724311164988504375646361 / 247697979505377280 : ℚ), (-139811809877908079974816846639262736099957759 / 30962247438172160 : ℚ), (24446839086412730249053182900180879215149197 / 15481123719086080 : ℚ), (-7650935239034302219108550094399482862247067 / 15481123719086080 : ℚ), (2075250820062326228910326445485102919511199 / 15481123719086080 : ℚ), (-59552324135596617603280888287824808299761 / 1935140464885760 : ℚ), (11408873888591454840054553239737483711443 / 1935140464885760 : ℚ), (-56451980663630955643426721510003296041 / 60473139527680 : ℚ), (29258402716106739580836760747144879319 / 241892558110720 : ℚ), (-191115406613825632369212727966768007 / 15118284881920 : ℚ), (15725522569326401932732621088714767 / 15118284881920 : ℚ), (-11082311098116586018579754267413 / 171798691840 : ℚ), (2619427968677553683353997579213 / 944892805120 : ℚ), (-8495747425376121105691009957 / 118111600640 : ℚ), (133899041409579901798619033 / 59055800320 : ℚ), (-287348074637779966065053 / 738197504 : ℚ), (89488630926118278580379 / 1845493760 : ℚ), (-168877212315347782167 / 46137344 : ℚ), (2688611664046184331 / 14417920 : ℚ), (-1207697143829327 / 180224 : ℚ), (76972299488877 / 450560 : ℚ), (-170580256167 / 56320 : ℚ), (62889559 / 1760 : ℚ), (-57311 / 220 : ℚ), (1 / 1 : ℚ)], a := (-8), b := (-7), pts := [((-8), 1, 0), ((-7), 0, 1)], unimodular := true }], classes := [{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 0, 0, 2], d := 44 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 0, 1, 1], d := 43 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 1, 0, 1], d := 44 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 1, 1, 0], d := 43 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 1, 0, 0, 1], d := 43 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 1, 0, 1, 0], d := 42 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 1, 1, 0, 0], d := 2 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 1, 0, 0, 0, 1], d := 100 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 1, 0, 0, 1, 0], d := 99 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 1, 0, 1, 0, 0], d := 65 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 1, 1, 0, 0, 0], d := 64 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 2, 0, 0, 0, 0], d := 122 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 1, 0, 0, 0, 0, 1], d := 99 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 1, 0, 0, 0, 1, 0], d := 98 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 1, 0, 0, 1, 0, 0], d := 64 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 1, 0, 1, 0, 0, 0], d := 63 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 1, 1, 0, 0, 0, 0], d := 121 },
{ growth := [0, 0, 0, 0], S0 := [0, 1, 0, 0, 0, 0, 0, 1], d := 156 },
{ growth := [0, 0, 0, 0], S0 := [0, 1, 0, 0, 0, 0, 1, 0], d := 155 },
{ growth := [0, 0, 0, 0], S0 := [0, 1, 0, 0, 0, 1, 0, 0], d := 124 },
{ growth := [0, 0, 0, 0], S0 := [0, 1, 0, 0, 1, 0, 0, 0], d := 123 },
{ growth := [0, 0, 0, 0], S0 := [0, 1, 0, 1, 0, 0, 0, 0], d := 125 },
{ growth := [0, 0, 0, 0], S0 := [0, 1, 1, 0, 0, 0, 0, 0], d := 124 },
{ growth := [0, 0, 0, 0], S0 := [0, 2, 0, 0, 0, 0, 0, 0], d := 124 },
{ growth := [0, 0, 0, 0], S0 := [1, 0, 0, 0, 0, 0, 0, 1], d := 154 },
{ growth := [0, 0, 0, 0], S0 := [1, 0, 0, 0, 0, 0, 1, 0], d := 153 },
{ growth := [0, 0, 0, 0], S0 := [1, 0, 0, 0, 0, 1, 0, 0], d := 122 },
{ growth := [0, 0, 0, 0], S0 := [1, 0, 0, 0, 1, 0, 0, 0], d := 121 },
{ growth := [0, 0, 0, 0], S0 := [1, 0, 0, 1, 0, 0, 0, 0], d := 123 },
{ growth := [0, 0, 0, 0], S0 := [1, 0, 1, 0, 0, 0, 0, 0], d := 122 },
{ growth := [0, 0, 0, 0], S0 := [1, 1, 0, 0, 0, 0, 0, 0], d := 122 }] }
def w0 : WitHint := { t0 := [0, 0, 0, 0, 0, 0, 0, 2], d := 44, phi := (1 / 17592186044416 : ℚ), gam := (-4), p := 1074134489, x0 := 777276031, B := [] }
def w1 : WitHint := { t0 := [0, 0, 0, 0, 0, 0, 1, 1], d := 43, phi := (1 / 8796093022208 : ℚ), gam := (-4), p := 1074417257, x0 := 432323142, B := [] }
def w2 : WitHint := { t0 := [0, 0, 0, 0, 0, 1, 0, 1], d := 44, phi := (1 / 549755813888 : ℚ), gam := (-2), p := 1079874427, x0 := 477170186, B := [] }
def w3 : WitHint := { t0 := [0, 0, 0, 0, 0, 1, 1, 0], d := 43, phi := (1 / 274877906944 : ℚ), gam := (-2), p := 1074176497, x0 := 948151979, B := [] }
def w4 : WitHint := { t0 := [0, 0, 0, 0, 1, 0, 0, 1], d := 43, phi := (1 / 274877906944 : ℚ), gam := (-2), p := 1075310759, x0 := 692832126, B := [] }
def w5 : WitHint := { t0 := [0, 0, 0, 0, 1, 0, 1, 0], d := 42, phi := (1 / 137438953472 : ℚ), gam := (-2), p := 1075185427, x0 := 777276031, B := [] }
def w6 : WitHint := { t0 := [0, 0, 0, 0, 1, 1, 0, 0], d := 2, phi := (32 / 1 : ℚ), gam := 0, p := 1074192257, x0 := 416701049, B := [] }
def w7 : WitHint := { t0 := [0, 0, 0, 1, 0, 0, 0, 1], d := 100, phi := (-1 / 4294967296 : ℚ), gam := 1, p := 1075744433, x0 := 145445364, B := [] }
def w8 : WitHint := { t0 := [0, 0, 0, 1, 0, 0, 1, 0], d := 99, phi := (-1 / 2147483648 : ℚ), gam := 1, p := 1078838213, x0 := 1881553, B := [] }
def w9 : WitHint := { t0 := [0, 0, 0, 1, 0, 1, 0, 0], d := 65, phi := (-256 / 1 : ℚ), gam := 3, p := 1083251329, x0 := 409338415, B := [] }
def w10 : WitHint := { t0 := [0, 0, 0, 1, 1, 0, 0, 0], d := 64, phi := (-512 / 1 : ℚ), gam := 3, p := 1082883569, x0 := 38979486, B := [] }
def w11 : WitHint := { t0 := [0, 0, 0, 2, 0, 0, 0, 0], d := 122, phi := (32768 / 1 : ℚ), gam := 6, p := 1074361921, x0 := 303034653, B := [] }
def w12 : WitHint := { t0 := [0, 0, 1, 0, 0, 0, 0, 1], d := 99, phi := (-1 / 2147483648 : ℚ), gam := 1, p := 1079364551, x0 := 322026387, B := [] }
def w13 : WitHint := { t0 := [0, 0, 1, 0, 0, 0, 1, 0], d := 98, phi := (-1 / 1073741824 : ℚ), gam := 1, p := 1078776467, x0 := 1078583, B := [] }
def w14 : WitHint := { t0 := [0, 0, 1, 0, 0, 1, 0, 0], d := 64, phi := (-512 / 1 : ℚ), gam := 3, p := 1082572741, x0 := 806439044, B := [] }
def w15 : WitHint := { t0 := [0, 0, 1, 0, 1, 0, 0, 0], d := 63, phi := (-1024 / 1 : ℚ), gam := 3, p := 1080116171, x0 := 589430721, B := [] }
def w16 : WitHint := { t0 := [0, 0, 1, 1, 0, 0, 0, 0], d := 121, phi := (65536 / 1 : ℚ), gam := 6, p := 1082361677, x0 := 806942683, B := [] }
def w17 : WitHint := { t0 := [0, 1, 0, 0, 0, 0, 0, 1], d := 156, phi := (1 / 16777216 : ℚ), gam := 4, p := 1080329053, x0 := 579563322, B := [] }
def w18 : WitHint := { t0 := [0, 1, 0, 0, 0, 0, 1, 0], d := 155, phi := (1 / 8388608 : ℚ), gam := 4, p := 1076639831, x0 := 754066396, B := [] }
def w19 : WitHint := { t0 := [0, 1, 0, 0, 0, 1, 0, 0], d := 124, phi := (8192 / 1 : ℚ), gam := 6, p := 1076796073, x0 := 68122973, B := [] }
def w20 : WitHint := { t0 := [0, 1, 0, 0, 1, 0, 0, 0], d := 123, phi := (16384 / 1 : ℚ), gam := 6, p := 1083286747, x0 := 872384763, B := [] }
def w21 : WitHint := { t0 := [0, 1, 0, 1, 0, 0, 0, 0], d := 125, phi := (-1048576 / 1 : ℚ), gam := 9, p := 1079433787, x0 := 258898548, B := [] }
def w22 : WitHint := { t0 := [0, 1, 1, 0, 0, 0, 0, 0], d := 124, phi := (-2097152 / 1 : ℚ), gam := 9, p := 1082621173, x0 := 485643170, B := [] }
def w23 : WitHint := { t0 := [0, 2, 0, 0, 0, 0, 0, 0], d := 124, phi := (268435456 / 1 : ℚ), gam := 12, p := 1083014633, x0 := 999090259, B := [] }
def w24 : WitHint := { t0 := [1, 0, 0, 0, 0, 0, 0, 1], d := 154, phi := (1 / 4194304 : ℚ), gam := 4, p := 1081126331, x0 := 1014440556, B := [] }
def w25 : WitHint := { t0 := [1, 0, 0, 0, 0, 0, 1, 0], d := 153, phi := (1 / 2097152 : ℚ), gam := 4, p := 1074038437, x0 := 1027482022, B := [] }
def w26 : WitHint := { t0 := [1, 0, 0, 0, 0, 1, 0, 0], d := 122, phi := (32768 / 1 : ℚ), gam := 6, p := 1075238783, x0 := 374496241, B := [] }
def w27 : WitHint := { t0 := [1, 0, 0, 0, 1, 0, 0, 0], d := 121, phi := (65536 / 1 : ℚ), gam := 6, p := 1075970939, x0 := 306125188, B := [] }
def w28 : WitHint := { t0 := [1, 0, 0, 1, 0, 0, 0, 0], d := 123, phi := (-4194304 / 1 : ℚ), gam := 9, p := 1082990137, x0 := 849712109, B := [] }
def w29 : WitHint := { t0 := [1, 0, 1, 0, 0, 0, 0, 0], d := 122, phi := (-8388608 / 1 : ℚ), gam := 9, p := 1079052059, x0 := 493958071, B := [] }
def w30 : WitHint := { t0 := [1, 1, 0, 0, 0, 0, 0, 0], d := 122, phi := (1073741824 / 1 : ℚ), gam := 12, p := 1079301407, x0 := 490304665, B := [] }
noncomputable def sourceRows : ℕ → List ℤ := JonesRec.Ore.Check.K811.Rl
theorem edge_ok : c.EdgeOK := by unfold SysCert.EdgeOK; decide +kernel
theorem canonical_ok : c.CanOK := by unfold SysCert.CanOK; decide +kernel
theorem side_0_0 : c.dcl (List.replicate c.orbits.length 0) w0.t0 = w0.d := by decide +kernel
#print axioms side_0_0
theorem side_0_1 : c.classConst w0.t0 = w0.phi := by decide +kernel
#print axioms side_0_1
theorem side_0_2 : gammaOf c.roots0 w0.t0 = w0.gam := by decide +kernel
#print axioms side_0_2
theorem side_0_3 : 2 < w0.p := by decide +kernel
#print axioms side_0_3
theorem side_0_4 : w0.p < 2 ^ 64 := by decide +kernel
#print axioms side_0_4
theorem side_0_5 : ((w0.x0 : ℕ) : ZMod w0.p) ≠ 0 := by decide +kernel
#print axioms side_0_5
theorem side_0_6 : ((c.g : ℤ) : ZMod w0.p) ≠ 0 := by decide +kernel
#print axioms side_0_6
theorem side_0_7 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w0.p) ((c.g : ℤ) : ZMod w0.p) w0.d, y ≠ 1 := by decide +kernel
#print axioms side_0_7
theorem point_0_0 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (777276031 : ZMod w0.p) ≠ 0 ∧ w0.numv (777276031 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (777276031 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_1 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (480417573 : ZMod w0.p) ≠ 0 ∧ w0.numv (480417573 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (480417573 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_2 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (960835146 : ZMod w0.p) ≠ 0 ∧ w0.numv (960835146 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (960835146 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_3 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (847535803 : ZMod w0.p) ≠ 0 ∧ w0.numv (847535803 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (847535803 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_4 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (620937117 : ZMod w0.p) ≠ 0 ∧ w0.numv (620937117 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (620937117 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_5 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (167739745 : ZMod w0.p) ≠ 0 ∧ w0.numv (167739745 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (167739745 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_6 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (335479490 : ZMod w0.p) ≠ 0 ∧ w0.numv (335479490 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (335479490 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_7 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (670958980 : ZMod w0.p) ≠ 0 ∧ w0.numv (670958980 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (670958980 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_8 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (267783471 : ZMod w0.p) ≠ 0 ∧ w0.numv (267783471 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (267783471 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_9 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (535566942 : ZMod w0.p) ≠ 0 ∧ w0.numv (535566942 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (535566942 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_10 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1071133884 : ZMod w0.p) ≠ 0 ∧ w0.numv (1071133884 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1071133884 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_11 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1068133279 : ZMod w0.p) ≠ 0 ∧ w0.numv (1068133279 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1068133279 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_12 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1062132069 : ZMod w0.p) ≠ 0 ∧ w0.numv (1062132069 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1062132069 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_13 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1050129649 : ZMod w0.p) ≠ 0 ∧ w0.numv (1050129649 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1050129649 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_14 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1026124809 : ZMod w0.p) ≠ 0 ∧ w0.numv (1026124809 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1026124809 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_15 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (978115129 : ZMod w0.p) ≠ 0 ∧ w0.numv (978115129 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (978115129 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_16 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (882095769 : ZMod w0.p) ≠ 0 ∧ w0.numv (882095769 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (882095769 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_17 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (690057049 : ZMod w0.p) ≠ 0 ∧ w0.numv (690057049 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (690057049 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_18 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (305979609 : ZMod w0.p) ≠ 0 ∧ w0.numv (305979609 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (305979609 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_19 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (611959218 : ZMod w0.p) ≠ 0 ∧ w0.numv (611959218 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (611959218 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_20 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (149783947 : ZMod w0.p) ≠ 0 ∧ w0.numv (149783947 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (149783947 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_21 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (299567894 : ZMod w0.p) ≠ 0 ∧ w0.numv (299567894 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (299567894 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_22 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (599135788 : ZMod w0.p) ≠ 0 ∧ w0.numv (599135788 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (599135788 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_23 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (124137087 : ZMod w0.p) ≠ 0 ∧ w0.numv (124137087 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (124137087 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_24 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (248274174 : ZMod w0.p) ≠ 0 ∧ w0.numv (248274174 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (248274174 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_25 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (496548348 : ZMod w0.p) ≠ 0 ∧ w0.numv (496548348 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (496548348 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_26 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (993096696 : ZMod w0.p) ≠ 0 ∧ w0.numv (993096696 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (993096696 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_27 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (912058903 : ZMod w0.p) ≠ 0 ∧ w0.numv (912058903 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (912058903 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_28 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (749983317 : ZMod w0.p) ≠ 0 ∧ w0.numv (749983317 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (749983317 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_29 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (425832145 : ZMod w0.p) ≠ 0 ∧ w0.numv (425832145 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (425832145 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_30 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (851664290 : ZMod w0.p) ≠ 0 ∧ w0.numv (851664290 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (851664290 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_31 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (629194091 : ZMod w0.p) ≠ 0 ∧ w0.numv (629194091 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (629194091 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_32 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (184253693 : ZMod w0.p) ≠ 0 ∧ w0.numv (184253693 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (184253693 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_33 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (368507386 : ZMod w0.p) ≠ 0 ∧ w0.numv (368507386 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (368507386 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_34 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (737014772 : ZMod w0.p) ≠ 0 ∧ w0.numv (737014772 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (737014772 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_35 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (399895055 : ZMod w0.p) ≠ 0 ∧ w0.numv (399895055 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (399895055 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_36 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (799790110 : ZMod w0.p) ≠ 0 ∧ w0.numv (799790110 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (799790110 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_37 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (525445731 : ZMod w0.p) ≠ 0 ∧ w0.numv (525445731 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (525445731 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_38 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1050891462 : ZMod w0.p) ≠ 0 ∧ w0.numv (1050891462 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1050891462 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_39 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1027648435 : ZMod w0.p) ≠ 0 ∧ w0.numv (1027648435 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1027648435 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_40 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (981162381 : ZMod w0.p) ≠ 0 ∧ w0.numv (981162381 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (981162381 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_41 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (888190273 : ZMod w0.p) ≠ 0 ∧ w0.numv (888190273 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (888190273 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_42 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (702246057 : ZMod w0.p) ≠ 0 ∧ w0.numv (702246057 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (702246057 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_43 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (330357625 : ZMod w0.p) ≠ 0 ∧ w0.numv (330357625 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (330357625 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_44 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (660715250 : ZMod w0.p) ≠ 0 ∧ w0.numv (660715250 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (660715250 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_list_0 : ptsL ((c.g : ℤ) : ZMod w0.p) ((w0.x0 : ℕ) : ZMod w0.p) (w0.d + 1) = ([777276031, 480417573, 960835146, 847535803, 620937117, 167739745, 335479490, 670958980, 267783471, 535566942, 1071133884, 1068133279, 1062132069, 1050129649, 1026124809, 978115129, 882095769, 690057049, 305979609, 611959218, 149783947, 299567894, 599135788, 124137087, 248274174, 496548348, 993096696, 912058903, 749983317, 425832145, 851664290, 629194091, 184253693, 368507386, 737014772, 399895055, 799790110, 525445731, 1050891462, 1027648435, 981162381, 888190273, 702246057, 330357625, 660715250] : List (ZMod w0.p)) := by decide +kernel
theorem side_0_8 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w0.p) ((w0.x0 : ℕ) : ZMod w0.p) (w0.d + 1), JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) y ≠ 0 ∧ w0.numv y ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0 := by
  rw [point_list_0]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨point_0_0, point_0_1, point_0_2, point_0_3, point_0_4, point_0_5, point_0_6, point_0_7, point_0_8, point_0_9, point_0_10, point_0_11, point_0_12, point_0_13, point_0_14, point_0_15, point_0_16, point_0_17, point_0_18, point_0_19, point_0_20, point_0_21, point_0_22, point_0_23, point_0_24, point_0_25, point_0_26, point_0_27, point_0_28, point_0_29, point_0_30, point_0_31, point_0_32, point_0_33, point_0_34, point_0_35, point_0_36, point_0_37, point_0_38, point_0_39, point_0_40, point_0_41, point_0_42, point_0_43, point_0_44⟩
theorem side_check_0 : WitSideCheck c sourceRows w0 := by
  unfold WitSideCheck
  exact ⟨side_0_0, side_0_1, side_0_2, side_0_3, side_0_4, side_0_5, side_0_6, side_0_7, side_0_8⟩
#print axioms side_check_0
end JonesRec.Ore.Sys.K811Q2Order3Class0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
