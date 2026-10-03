import JonesRec.Ore.Native.WitFast
import JonesRec.Ore.Sys.SystemPacked
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.Dec
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! Untrusted specialized class data; no source binding or minimality claim. -/
namespace JonesRec.Ore.Sys.K811Q2Order12Class0
def c : SysCert := { g := 2, n := 12, k := 11, roots0 := [{ gamma := 6, factor := [(-8192 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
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
{ can := [(8589934592 / 1 : ℚ), (-61537217675264 / 55 : ℚ), (4220446861950976 / 55 : ℚ), (-178866362690568192 / 55 : ℚ), (5044456619303043072 / 55 : ℚ), (-19786910004499693568 / 11 : ℚ), (1376569171991646377472 / 55 : ℚ), (-2702035397045564514672 / 11 : ℚ), (89488630926118278580379 / 55 : ℚ), (-287348074637779966065053 / 44 : ℚ), (133899041409579901798619033 / 7040 : ℚ), (-8495747425376121105691009957 / 28160 : ℚ), (2619427968677553683353997579213 / 450560 : ℚ), (-11082311098116586018579754267413 / 163840 : ℚ), (15725522569326401932732621088714767 / 28835840 : ℚ), (-191115406613825632369212727966768007 / 57671680 : ℚ), (29258402716106739580836760747144879319 / 1845493760 : ℚ), (-56451980663630955643426721510003296041 / 922746880 : ℚ), (11408873888591454840054553239737483711443 / 59055800320 : ℚ), (-59552324135596617603280888287824808299761 / 118111600640 : ℚ), (2075250820062326228910326445485102919511199 / 1889785610240 : ℚ), (-7650935239034302219108550094399482862247067 / 3779571220480 : ℚ), (24446839086412730249053182900180879215149197 / 7559142440960 : ℚ), (-139811809877908079974816846639262736099957759 / 30236569763840 : ℚ), (2907507363877759735924724311164988504375646361 / 483785116221440 : ℚ), (-1611062270831634150495587939030308676442503757 / 241892558110720 : ℚ), (8611877124928191076055314293287650635460452497 / 1935140464885760 : ℚ), (64287617449875672059788933179209142729634780879 / 15481123719086080 : ℚ), (-1351445272254075056484557819285798948596835885563 / 61924494876344320 : ℚ), (1155210384475771565831458470558666081754592075163 / 24769797950537728 : ℚ), (-17485900071797586359519170213089896245439308216279 / 247697979505377280 : ℚ), (10333909649649234749083852211156571859722368177883 / 123848989752688640 : ℚ), (-19721144312242644607375087266215605556384529069547 / 247697979505377280 : ℚ), (123133228488540497472347998680467048329600310917253 / 1981583836043018240 : ℚ), (-19721144312242644607375087266215605556384529069547 / 495395959010754560 : ℚ), (10333909649649234749083852211156571859722368177883 / 495395959010754560 : ℚ), (-17485900071797586359519170213089896245439308216279 / 1981583836043018240 : ℚ), (1155210384475771565831458470558666081754592075163 / 396316767208603648 : ℚ), (-1351445272254075056484557819285798948596835885563 / 1981583836043018240 : ℚ), (64287617449875672059788933179209142729634780879 / 990791918021509120 : ℚ), (8611877124928191076055314293287650635460452497 / 247697979505377280 : ℚ), (-1611062270831634150495587939030308676442503757 / 61924494876344320 : ℚ), (2907507363877759735924724311164988504375646361 / 247697979505377280 : ℚ), (-139811809877908079974816846639262736099957759 / 30962247438172160 : ℚ), (24446839086412730249053182900180879215149197 / 15481123719086080 : ℚ), (-7650935239034302219108550094399482862247067 / 15481123719086080 : ℚ), (2075250820062326228910326445485102919511199 / 15481123719086080 : ℚ), (-59552324135596617603280888287824808299761 / 1935140464885760 : ℚ), (11408873888591454840054553239737483711443 / 1935140464885760 : ℚ), (-56451980663630955643426721510003296041 / 60473139527680 : ℚ), (29258402716106739580836760747144879319 / 241892558110720 : ℚ), (-191115406613825632369212727966768007 / 15118284881920 : ℚ), (15725522569326401932732621088714767 / 15118284881920 : ℚ), (-11082311098116586018579754267413 / 171798691840 : ℚ), (2619427968677553683353997579213 / 944892805120 : ℚ), (-8495747425376121105691009957 / 118111600640 : ℚ), (133899041409579901798619033 / 59055800320 : ℚ), (-287348074637779966065053 / 738197504 : ℚ), (89488630926118278580379 / 1845493760 : ℚ), (-168877212315347782167 / 46137344 : ℚ), (2688611664046184331 / 14417920 : ℚ), (-1207697143829327 / 180224 : ℚ), (76972299488877 / 450560 : ℚ), (-170580256167 / 56320 : ℚ), (62889559 / 1760 : ℚ), (-57311 / 220 : ℚ), (1 / 1 : ℚ)], a := (-8), b := (-7), pts := [((-8), 1, 0), ((-7), 0, 1)], unimodular := true }], classes := [{ growth := [0, 0, 0, 0], S0 := [0, 2, 1, 3, 1, 1, 1, 2], d := 188 },
{ growth := [0, 0, 0, 0], S0 := [1, 1, 1, 3, 1, 1, 1, 2], d := 186 },
{ growth := [0, 0, 0, 0], S0 := [1, 2, 0, 3, 1, 1, 1, 2], d := 206 },
{ growth := [0, 0, 0, 0], S0 := [1, 2, 1, 2, 1, 1, 1, 2], d := 205 },
{ growth := [0, 0, 0, 0], S0 := [1, 2, 1, 3, 0, 1, 1, 2], d := 204 },
{ growth := [0, 0, 0, 0], S0 := [1, 2, 1, 3, 1, 0, 1, 2], d := 203 },
{ growth := [0, 0, 0, 0], S0 := [1, 2, 1, 3, 1, 1, 0, 2], d := 190 },
{ growth := [0, 0, 0, 0], S0 := [1, 2, 1, 3, 1, 1, 1, 1], d := 189 }] }
def w0 : WitHint := { t0 := [0, 2, 1, 3, 1, 1, 1, 2], d := 188, phi := (274877906944 / 1 : ℚ), gam := 18, p := 1074134489, x0 := 835956452, B := [] }
def w1 : WitHint := { t0 := [1, 1, 1, 3, 1, 1, 1, 2], d := 186, phi := (1099511627776 / 1 : ℚ), gam := 18, p := 1074373849, x0 := 712307275, B := [] }
def w2 : WitHint := { t0 := [1, 2, 0, 3, 1, 1, 1, 2], d := 206, phi := (-1125899906842624 / 1 : ℚ), gam := 21, p := 1075413043, x0 := 253485079, B := [] }
def w3 : WitHint := { t0 := [1, 2, 1, 2, 1, 1, 1, 2], d := 205, phi := (-2251799813685248 / 1 : ℚ), gam := 21, p := 1081710571, x0 := 758550242, B := [] }
def w4 : WitHint := { t0 := [1, 2, 1, 3, 0, 1, 1, 2], d := 204, phi := (4722366482869645213696 / 1 : ℚ), gam := 24, p := 1082842933, x0 := 492527685, B := [] }
def w5 : WitHint := { t0 := [1, 2, 1, 3, 1, 0, 1, 2], d := 203, phi := (9444732965739290427392 / 1 : ℚ), gam := 24, p := 1082450921, x0 := 230467889, B := [] }
def w6 : WitHint := { t0 := [1, 2, 1, 3, 1, 1, 0, 2], d := 190, phi := (9903520314283042199192993792 / 1 : ℚ), gam := 26, p := 1074208217, x0 := 702637050, B := [] }
def w7 : WitHint := { t0 := [1, 2, 1, 3, 1, 1, 1, 1], d := 189, phi := (19807040628566084398385987584 / 1 : ℚ), gam := 26, p := 1077782977, x0 := 919157760, B := [] }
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
theorem point_0_0 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (835956452 : ZMod w0.p) ≠ 0 ∧ w0.numv (835956452 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (835956452 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_1 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (597778415 : ZMod w0.p) ≠ 0 ∧ w0.numv (597778415 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (597778415 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_2 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (121422341 : ZMod w0.p) ≠ 0 ∧ w0.numv (121422341 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (121422341 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_3 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (242844682 : ZMod w0.p) ≠ 0 ∧ w0.numv (242844682 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (242844682 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_4 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (485689364 : ZMod w0.p) ≠ 0 ∧ w0.numv (485689364 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (485689364 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_5 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (971378728 : ZMod w0.p) ≠ 0 ∧ w0.numv (971378728 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (971378728 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_6 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (868622967 : ZMod w0.p) ≠ 0 ∧ w0.numv (868622967 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (868622967 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_7 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (663111445 : ZMod w0.p) ≠ 0 ∧ w0.numv (663111445 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (663111445 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_8 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (252088401 : ZMod w0.p) ≠ 0 ∧ w0.numv (252088401 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (252088401 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_9 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (504176802 : ZMod w0.p) ≠ 0 ∧ w0.numv (504176802 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (504176802 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_10 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1008353604 : ZMod w0.p) ≠ 0 ∧ w0.numv (1008353604 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1008353604 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_11 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (942572719 : ZMod w0.p) ≠ 0 ∧ w0.numv (942572719 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (942572719 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_12 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (811010949 : ZMod w0.p) ≠ 0 ∧ w0.numv (811010949 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (811010949 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_13 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (547887409 : ZMod w0.p) ≠ 0 ∧ w0.numv (547887409 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (547887409 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_14 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (21640329 : ZMod w0.p) ≠ 0 ∧ w0.numv (21640329 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (21640329 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_15 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (43280658 : ZMod w0.p) ≠ 0 ∧ w0.numv (43280658 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (43280658 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_16 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (86561316 : ZMod w0.p) ≠ 0 ∧ w0.numv (86561316 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (86561316 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_17 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (173122632 : ZMod w0.p) ≠ 0 ∧ w0.numv (173122632 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (173122632 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_18 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (346245264 : ZMod w0.p) ≠ 0 ∧ w0.numv (346245264 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (346245264 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_19 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (692490528 : ZMod w0.p) ≠ 0 ∧ w0.numv (692490528 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (692490528 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_20 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (310846567 : ZMod w0.p) ≠ 0 ∧ w0.numv (310846567 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (310846567 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_21 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (621693134 : ZMod w0.p) ≠ 0 ∧ w0.numv (621693134 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (621693134 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_22 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (169251779 : ZMod w0.p) ≠ 0 ∧ w0.numv (169251779 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (169251779 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_23 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (338503558 : ZMod w0.p) ≠ 0 ∧ w0.numv (338503558 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (338503558 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_24 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (677007116 : ZMod w0.p) ≠ 0 ∧ w0.numv (677007116 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (677007116 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_25 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (279879743 : ZMod w0.p) ≠ 0 ∧ w0.numv (279879743 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (279879743 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_26 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (559759486 : ZMod w0.p) ≠ 0 ∧ w0.numv (559759486 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (559759486 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_27 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (45384483 : ZMod w0.p) ≠ 0 ∧ w0.numv (45384483 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (45384483 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_28 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (90768966 : ZMod w0.p) ≠ 0 ∧ w0.numv (90768966 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (90768966 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_29 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (181537932 : ZMod w0.p) ≠ 0 ∧ w0.numv (181537932 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (181537932 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_30 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (363075864 : ZMod w0.p) ≠ 0 ∧ w0.numv (363075864 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (363075864 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_31 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (726151728 : ZMod w0.p) ≠ 0 ∧ w0.numv (726151728 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (726151728 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_32 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (378168967 : ZMod w0.p) ≠ 0 ∧ w0.numv (378168967 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (378168967 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_33 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (756337934 : ZMod w0.p) ≠ 0 ∧ w0.numv (756337934 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (756337934 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_34 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (438541379 : ZMod w0.p) ≠ 0 ∧ w0.numv (438541379 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (438541379 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_35 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (877082758 : ZMod w0.p) ≠ 0 ∧ w0.numv (877082758 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (877082758 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_36 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (680031027 : ZMod w0.p) ≠ 0 ∧ w0.numv (680031027 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (680031027 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_37 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (285927565 : ZMod w0.p) ≠ 0 ∧ w0.numv (285927565 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (285927565 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_38 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (571855130 : ZMod w0.p) ≠ 0 ∧ w0.numv (571855130 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (571855130 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_39 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (69575771 : ZMod w0.p) ≠ 0 ∧ w0.numv (69575771 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (69575771 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_40 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (139151542 : ZMod w0.p) ≠ 0 ∧ w0.numv (139151542 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (139151542 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_41 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (278303084 : ZMod w0.p) ≠ 0 ∧ w0.numv (278303084 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (278303084 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_42 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (556606168 : ZMod w0.p) ≠ 0 ∧ w0.numv (556606168 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (556606168 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_43 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (39077847 : ZMod w0.p) ≠ 0 ∧ w0.numv (39077847 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (39077847 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_44 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (78155694 : ZMod w0.p) ≠ 0 ∧ w0.numv (78155694 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (78155694 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_45 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (156311388 : ZMod w0.p) ≠ 0 ∧ w0.numv (156311388 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (156311388 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_46 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (312622776 : ZMod w0.p) ≠ 0 ∧ w0.numv (312622776 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (312622776 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_47 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (625245552 : ZMod w0.p) ≠ 0 ∧ w0.numv (625245552 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (625245552 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_48 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (176356615 : ZMod w0.p) ≠ 0 ∧ w0.numv (176356615 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (176356615 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_49 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (352713230 : ZMod w0.p) ≠ 0 ∧ w0.numv (352713230 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (352713230 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_50 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (705426460 : ZMod w0.p) ≠ 0 ∧ w0.numv (705426460 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (705426460 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_51 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (336718431 : ZMod w0.p) ≠ 0 ∧ w0.numv (336718431 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (336718431 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_52 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (673436862 : ZMod w0.p) ≠ 0 ∧ w0.numv (673436862 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (673436862 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_53 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (272739235 : ZMod w0.p) ≠ 0 ∧ w0.numv (272739235 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (272739235 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_54 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (545478470 : ZMod w0.p) ≠ 0 ∧ w0.numv (545478470 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (545478470 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_55 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (16822451 : ZMod w0.p) ≠ 0 ∧ w0.numv (16822451 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (16822451 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_56 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (33644902 : ZMod w0.p) ≠ 0 ∧ w0.numv (33644902 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (33644902 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_57 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (67289804 : ZMod w0.p) ≠ 0 ∧ w0.numv (67289804 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (67289804 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_58 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (134579608 : ZMod w0.p) ≠ 0 ∧ w0.numv (134579608 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (134579608 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_59 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (269159216 : ZMod w0.p) ≠ 0 ∧ w0.numv (269159216 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (269159216 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_60 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (538318432 : ZMod w0.p) ≠ 0 ∧ w0.numv (538318432 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (538318432 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_61 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (2502375 : ZMod w0.p) ≠ 0 ∧ w0.numv (2502375 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (2502375 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_62 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (5004750 : ZMod w0.p) ≠ 0 ∧ w0.numv (5004750 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (5004750 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_63 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (10009500 : ZMod w0.p) ≠ 0 ∧ w0.numv (10009500 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (10009500 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_64 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (20019000 : ZMod w0.p) ≠ 0 ∧ w0.numv (20019000 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (20019000 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_65 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (40038000 : ZMod w0.p) ≠ 0 ∧ w0.numv (40038000 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (40038000 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_66 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (80076000 : ZMod w0.p) ≠ 0 ∧ w0.numv (80076000 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (80076000 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_67 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (160152000 : ZMod w0.p) ≠ 0 ∧ w0.numv (160152000 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (160152000 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_68 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (320304000 : ZMod w0.p) ≠ 0 ∧ w0.numv (320304000 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (320304000 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_69 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (640608000 : ZMod w0.p) ≠ 0 ∧ w0.numv (640608000 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (640608000 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_70 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (207081511 : ZMod w0.p) ≠ 0 ∧ w0.numv (207081511 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (207081511 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_71 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (414163022 : ZMod w0.p) ≠ 0 ∧ w0.numv (414163022 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (414163022 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_72 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (828326044 : ZMod w0.p) ≠ 0 ∧ w0.numv (828326044 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (828326044 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_73 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (582517599 : ZMod w0.p) ≠ 0 ∧ w0.numv (582517599 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (582517599 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_74 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (90900709 : ZMod w0.p) ≠ 0 ∧ w0.numv (90900709 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (90900709 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_75 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (181801418 : ZMod w0.p) ≠ 0 ∧ w0.numv (181801418 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (181801418 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_76 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (363602836 : ZMod w0.p) ≠ 0 ∧ w0.numv (363602836 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (363602836 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_77 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (727205672 : ZMod w0.p) ≠ 0 ∧ w0.numv (727205672 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (727205672 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_78 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (380276855 : ZMod w0.p) ≠ 0 ∧ w0.numv (380276855 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (380276855 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_79 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (760553710 : ZMod w0.p) ≠ 0 ∧ w0.numv (760553710 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (760553710 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_80 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (446972931 : ZMod w0.p) ≠ 0 ∧ w0.numv (446972931 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (446972931 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_81 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (893945862 : ZMod w0.p) ≠ 0 ∧ w0.numv (893945862 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (893945862 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_82 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (713757235 : ZMod w0.p) ≠ 0 ∧ w0.numv (713757235 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (713757235 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_83 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (353379981 : ZMod w0.p) ≠ 0 ∧ w0.numv (353379981 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (353379981 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_84 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (706759962 : ZMod w0.p) ≠ 0 ∧ w0.numv (706759962 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (706759962 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_85 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (339385435 : ZMod w0.p) ≠ 0 ∧ w0.numv (339385435 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (339385435 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_86 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (678770870 : ZMod w0.p) ≠ 0 ∧ w0.numv (678770870 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (678770870 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_87 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (283407251 : ZMod w0.p) ≠ 0 ∧ w0.numv (283407251 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (283407251 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_88 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (566814502 : ZMod w0.p) ≠ 0 ∧ w0.numv (566814502 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (566814502 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_89 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (59494515 : ZMod w0.p) ≠ 0 ∧ w0.numv (59494515 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (59494515 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_90 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (118989030 : ZMod w0.p) ≠ 0 ∧ w0.numv (118989030 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (118989030 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_91 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (237978060 : ZMod w0.p) ≠ 0 ∧ w0.numv (237978060 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (237978060 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_92 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (475956120 : ZMod w0.p) ≠ 0 ∧ w0.numv (475956120 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (475956120 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_93 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (951912240 : ZMod w0.p) ≠ 0 ∧ w0.numv (951912240 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (951912240 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_94 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (829689991 : ZMod w0.p) ≠ 0 ∧ w0.numv (829689991 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (829689991 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_95 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (585245493 : ZMod w0.p) ≠ 0 ∧ w0.numv (585245493 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (585245493 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_96 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (96356497 : ZMod w0.p) ≠ 0 ∧ w0.numv (96356497 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (96356497 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_97 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (192712994 : ZMod w0.p) ≠ 0 ∧ w0.numv (192712994 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (192712994 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_98 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (385425988 : ZMod w0.p) ≠ 0 ∧ w0.numv (385425988 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (385425988 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_99 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (770851976 : ZMod w0.p) ≠ 0 ∧ w0.numv (770851976 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (770851976 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_100 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (467569463 : ZMod w0.p) ≠ 0 ∧ w0.numv (467569463 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (467569463 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_101 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (935138926 : ZMod w0.p) ≠ 0 ∧ w0.numv (935138926 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (935138926 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_102 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (796143363 : ZMod w0.p) ≠ 0 ∧ w0.numv (796143363 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (796143363 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_103 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (518152237 : ZMod w0.p) ≠ 0 ∧ w0.numv (518152237 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (518152237 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_104 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1036304474 : ZMod w0.p) ≠ 0 ∧ w0.numv (1036304474 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1036304474 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_105 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (998474459 : ZMod w0.p) ≠ 0 ∧ w0.numv (998474459 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (998474459 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_106 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (922814429 : ZMod w0.p) ≠ 0 ∧ w0.numv (922814429 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (922814429 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_107 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (771494369 : ZMod w0.p) ≠ 0 ∧ w0.numv (771494369 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (771494369 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_108 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (468854249 : ZMod w0.p) ≠ 0 ∧ w0.numv (468854249 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (468854249 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_109 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (937708498 : ZMod w0.p) ≠ 0 ∧ w0.numv (937708498 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (937708498 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_110 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (801282507 : ZMod w0.p) ≠ 0 ∧ w0.numv (801282507 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (801282507 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_111 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (528430525 : ZMod w0.p) ≠ 0 ∧ w0.numv (528430525 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (528430525 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_112 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1056861050 : ZMod w0.p) ≠ 0 ∧ w0.numv (1056861050 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1056861050 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_113 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1039587611 : ZMod w0.p) ≠ 0 ∧ w0.numv (1039587611 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1039587611 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_114 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1005040733 : ZMod w0.p) ≠ 0 ∧ w0.numv (1005040733 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1005040733 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_115 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (935946977 : ZMod w0.p) ≠ 0 ∧ w0.numv (935946977 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (935946977 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_116 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (797759465 : ZMod w0.p) ≠ 0 ∧ w0.numv (797759465 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (797759465 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_117 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (521384441 : ZMod w0.p) ≠ 0 ∧ w0.numv (521384441 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (521384441 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_118 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1042768882 : ZMod w0.p) ≠ 0 ∧ w0.numv (1042768882 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1042768882 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_119 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1011403275 : ZMod w0.p) ≠ 0 ∧ w0.numv (1011403275 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1011403275 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_120 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (948672061 : ZMod w0.p) ≠ 0 ∧ w0.numv (948672061 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (948672061 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_121 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (823209633 : ZMod w0.p) ≠ 0 ∧ w0.numv (823209633 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (823209633 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_122 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (572284777 : ZMod w0.p) ≠ 0 ∧ w0.numv (572284777 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (572284777 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_123 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (70435065 : ZMod w0.p) ≠ 0 ∧ w0.numv (70435065 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (70435065 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_124 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (140870130 : ZMod w0.p) ≠ 0 ∧ w0.numv (140870130 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (140870130 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_125 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (281740260 : ZMod w0.p) ≠ 0 ∧ w0.numv (281740260 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (281740260 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_126 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (563480520 : ZMod w0.p) ≠ 0 ∧ w0.numv (563480520 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (563480520 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_127 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (52826551 : ZMod w0.p) ≠ 0 ∧ w0.numv (52826551 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (52826551 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_128 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (105653102 : ZMod w0.p) ≠ 0 ∧ w0.numv (105653102 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (105653102 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_129 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (211306204 : ZMod w0.p) ≠ 0 ∧ w0.numv (211306204 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (211306204 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_130 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (422612408 : ZMod w0.p) ≠ 0 ∧ w0.numv (422612408 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (422612408 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_131 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (845224816 : ZMod w0.p) ≠ 0 ∧ w0.numv (845224816 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (845224816 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_132 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (616315143 : ZMod w0.p) ≠ 0 ∧ w0.numv (616315143 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (616315143 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_133 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (158495797 : ZMod w0.p) ≠ 0 ∧ w0.numv (158495797 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (158495797 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_134 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (316991594 : ZMod w0.p) ≠ 0 ∧ w0.numv (316991594 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (316991594 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_135 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (633983188 : ZMod w0.p) ≠ 0 ∧ w0.numv (633983188 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (633983188 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_136 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (193831887 : ZMod w0.p) ≠ 0 ∧ w0.numv (193831887 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (193831887 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_137 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (387663774 : ZMod w0.p) ≠ 0 ∧ w0.numv (387663774 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (387663774 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_138 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (775327548 : ZMod w0.p) ≠ 0 ∧ w0.numv (775327548 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (775327548 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_139 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (476520607 : ZMod w0.p) ≠ 0 ∧ w0.numv (476520607 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (476520607 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_140 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (953041214 : ZMod w0.p) ≠ 0 ∧ w0.numv (953041214 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (953041214 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_141 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (831947939 : ZMod w0.p) ≠ 0 ∧ w0.numv (831947939 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (831947939 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_142 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (589761389 : ZMod w0.p) ≠ 0 ∧ w0.numv (589761389 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (589761389 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_143 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (105388289 : ZMod w0.p) ≠ 0 ∧ w0.numv (105388289 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (105388289 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_144 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (210776578 : ZMod w0.p) ≠ 0 ∧ w0.numv (210776578 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (210776578 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_145 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (421553156 : ZMod w0.p) ≠ 0 ∧ w0.numv (421553156 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (421553156 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_146 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (843106312 : ZMod w0.p) ≠ 0 ∧ w0.numv (843106312 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (843106312 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_147 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (612078135 : ZMod w0.p) ≠ 0 ∧ w0.numv (612078135 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (612078135 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_148 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (150021781 : ZMod w0.p) ≠ 0 ∧ w0.numv (150021781 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (150021781 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_149 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (300043562 : ZMod w0.p) ≠ 0 ∧ w0.numv (300043562 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (300043562 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_150 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (600087124 : ZMod w0.p) ≠ 0 ∧ w0.numv (600087124 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (600087124 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_151 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (126039759 : ZMod w0.p) ≠ 0 ∧ w0.numv (126039759 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (126039759 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_152 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (252079518 : ZMod w0.p) ≠ 0 ∧ w0.numv (252079518 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (252079518 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_153 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (504159036 : ZMod w0.p) ≠ 0 ∧ w0.numv (504159036 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (504159036 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_154 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1008318072 : ZMod w0.p) ≠ 0 ∧ w0.numv (1008318072 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1008318072 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_155 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (942501655 : ZMod w0.p) ≠ 0 ∧ w0.numv (942501655 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (942501655 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_156 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (810868821 : ZMod w0.p) ≠ 0 ∧ w0.numv (810868821 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (810868821 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_157 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (547603153 : ZMod w0.p) ≠ 0 ∧ w0.numv (547603153 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (547603153 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_158 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (21071817 : ZMod w0.p) ≠ 0 ∧ w0.numv (21071817 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (21071817 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_159 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (42143634 : ZMod w0.p) ≠ 0 ∧ w0.numv (42143634 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (42143634 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_160 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (84287268 : ZMod w0.p) ≠ 0 ∧ w0.numv (84287268 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (84287268 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_161 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (168574536 : ZMod w0.p) ≠ 0 ∧ w0.numv (168574536 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (168574536 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_162 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (337149072 : ZMod w0.p) ≠ 0 ∧ w0.numv (337149072 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (337149072 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_163 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (674298144 : ZMod w0.p) ≠ 0 ∧ w0.numv (674298144 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (674298144 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_164 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (274461799 : ZMod w0.p) ≠ 0 ∧ w0.numv (274461799 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (274461799 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_165 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (548923598 : ZMod w0.p) ≠ 0 ∧ w0.numv (548923598 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (548923598 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_166 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (23712707 : ZMod w0.p) ≠ 0 ∧ w0.numv (23712707 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (23712707 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_167 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (47425414 : ZMod w0.p) ≠ 0 ∧ w0.numv (47425414 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (47425414 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_168 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (94850828 : ZMod w0.p) ≠ 0 ∧ w0.numv (94850828 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (94850828 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_169 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (189701656 : ZMod w0.p) ≠ 0 ∧ w0.numv (189701656 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (189701656 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_170 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (379403312 : ZMod w0.p) ≠ 0 ∧ w0.numv (379403312 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (379403312 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_171 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (758806624 : ZMod w0.p) ≠ 0 ∧ w0.numv (758806624 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (758806624 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_172 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (443478759 : ZMod w0.p) ≠ 0 ∧ w0.numv (443478759 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (443478759 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_173 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (886957518 : ZMod w0.p) ≠ 0 ∧ w0.numv (886957518 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (886957518 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_174 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (699780547 : ZMod w0.p) ≠ 0 ∧ w0.numv (699780547 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (699780547 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_175 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (325426605 : ZMod w0.p) ≠ 0 ∧ w0.numv (325426605 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (325426605 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_176 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (650853210 : ZMod w0.p) ≠ 0 ∧ w0.numv (650853210 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (650853210 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_177 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (227571931 : ZMod w0.p) ≠ 0 ∧ w0.numv (227571931 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (227571931 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_178 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (455143862 : ZMod w0.p) ≠ 0 ∧ w0.numv (455143862 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (455143862 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_179 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (910287724 : ZMod w0.p) ≠ 0 ∧ w0.numv (910287724 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (910287724 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_180 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (746440959 : ZMod w0.p) ≠ 0 ∧ w0.numv (746440959 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (746440959 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_181 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (418747429 : ZMod w0.p) ≠ 0 ∧ w0.numv (418747429 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (418747429 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_182 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (837494858 : ZMod w0.p) ≠ 0 ∧ w0.numv (837494858 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (837494858 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_183 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (600855227 : ZMod w0.p) ≠ 0 ∧ w0.numv (600855227 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (600855227 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_184 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (127575965 : ZMod w0.p) ≠ 0 ∧ w0.numv (127575965 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (127575965 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_185 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (255151930 : ZMod w0.p) ≠ 0 ∧ w0.numv (255151930 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (255151930 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_186 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (510303860 : ZMod w0.p) ≠ 0 ∧ w0.numv (510303860 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (510303860 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_187 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1020607720 : ZMod w0.p) ≠ 0 ∧ w0.numv (1020607720 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1020607720 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_188 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (967080951 : ZMod w0.p) ≠ 0 ∧ w0.numv (967080951 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (967080951 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_list_0 : ptsL ((c.g : ℤ) : ZMod w0.p) ((w0.x0 : ℕ) : ZMod w0.p) (w0.d + 1) = ([835956452, 597778415, 121422341, 242844682, 485689364, 971378728, 868622967, 663111445, 252088401, 504176802, 1008353604, 942572719, 811010949, 547887409, 21640329, 43280658, 86561316, 173122632, 346245264, 692490528, 310846567, 621693134, 169251779, 338503558, 677007116, 279879743, 559759486, 45384483, 90768966, 181537932, 363075864, 726151728, 378168967, 756337934, 438541379, 877082758, 680031027, 285927565, 571855130, 69575771, 139151542, 278303084, 556606168, 39077847, 78155694, 156311388, 312622776, 625245552, 176356615, 352713230, 705426460, 336718431, 673436862, 272739235, 545478470, 16822451, 33644902, 67289804, 134579608, 269159216, 538318432, 2502375, 5004750, 10009500, 20019000, 40038000, 80076000, 160152000, 320304000, 640608000, 207081511, 414163022, 828326044, 582517599, 90900709, 181801418, 363602836, 727205672, 380276855, 760553710, 446972931, 893945862, 713757235, 353379981, 706759962, 339385435, 678770870, 283407251, 566814502, 59494515, 118989030, 237978060, 475956120, 951912240, 829689991, 585245493, 96356497, 192712994, 385425988, 770851976, 467569463, 935138926, 796143363, 518152237, 1036304474, 998474459, 922814429, 771494369, 468854249, 937708498, 801282507, 528430525, 1056861050, 1039587611, 1005040733, 935946977, 797759465, 521384441, 1042768882, 1011403275, 948672061, 823209633, 572284777, 70435065, 140870130, 281740260, 563480520, 52826551, 105653102, 211306204, 422612408, 845224816, 616315143, 158495797, 316991594, 633983188, 193831887, 387663774, 775327548, 476520607, 953041214, 831947939, 589761389, 105388289, 210776578, 421553156, 843106312, 612078135, 150021781, 300043562, 600087124, 126039759, 252079518, 504159036, 1008318072, 942501655, 810868821, 547603153, 21071817, 42143634, 84287268, 168574536, 337149072, 674298144, 274461799, 548923598, 23712707, 47425414, 94850828, 189701656, 379403312, 758806624, 443478759, 886957518, 699780547, 325426605, 650853210, 227571931, 455143862, 910287724, 746440959, 418747429, 837494858, 600855227, 127575965, 255151930, 510303860, 1020607720, 967080951] : List (ZMod w0.p)) := by decide +kernel
theorem side_0_8 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w0.p) ((w0.x0 : ℕ) : ZMod w0.p) (w0.d + 1), JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) y ≠ 0 ∧ w0.numv y ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0 := by
  rw [point_list_0]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨point_0_0, point_0_1, point_0_2, point_0_3, point_0_4, point_0_5, point_0_6, point_0_7, point_0_8, point_0_9, point_0_10, point_0_11, point_0_12, point_0_13, point_0_14, point_0_15, point_0_16, point_0_17, point_0_18, point_0_19, point_0_20, point_0_21, point_0_22, point_0_23, point_0_24, point_0_25, point_0_26, point_0_27, point_0_28, point_0_29, point_0_30, point_0_31, point_0_32, point_0_33, point_0_34, point_0_35, point_0_36, point_0_37, point_0_38, point_0_39, point_0_40, point_0_41, point_0_42, point_0_43, point_0_44, point_0_45, point_0_46, point_0_47, point_0_48, point_0_49, point_0_50, point_0_51, point_0_52, point_0_53, point_0_54, point_0_55, point_0_56, point_0_57, point_0_58, point_0_59, point_0_60, point_0_61, point_0_62, point_0_63, point_0_64, point_0_65, point_0_66, point_0_67, point_0_68, point_0_69, point_0_70, point_0_71, point_0_72, point_0_73, point_0_74, point_0_75, point_0_76, point_0_77, point_0_78, point_0_79, point_0_80, point_0_81, point_0_82, point_0_83, point_0_84, point_0_85, point_0_86, point_0_87, point_0_88, point_0_89, point_0_90, point_0_91, point_0_92, point_0_93, point_0_94, point_0_95, point_0_96, point_0_97, point_0_98, point_0_99, point_0_100, point_0_101, point_0_102, point_0_103, point_0_104, point_0_105, point_0_106, point_0_107, point_0_108, point_0_109, point_0_110, point_0_111, point_0_112, point_0_113, point_0_114, point_0_115, point_0_116, point_0_117, point_0_118, point_0_119, point_0_120, point_0_121, point_0_122, point_0_123, point_0_124, point_0_125, point_0_126, point_0_127, point_0_128, point_0_129, point_0_130, point_0_131, point_0_132, point_0_133, point_0_134, point_0_135, point_0_136, point_0_137, point_0_138, point_0_139, point_0_140, point_0_141, point_0_142, point_0_143, point_0_144, point_0_145, point_0_146, point_0_147, point_0_148, point_0_149, point_0_150, point_0_151, point_0_152, point_0_153, point_0_154, point_0_155, point_0_156, point_0_157, point_0_158, point_0_159, point_0_160, point_0_161, point_0_162, point_0_163, point_0_164, point_0_165, point_0_166, point_0_167, point_0_168, point_0_169, point_0_170, point_0_171, point_0_172, point_0_173, point_0_174, point_0_175, point_0_176, point_0_177, point_0_178, point_0_179, point_0_180, point_0_181, point_0_182, point_0_183, point_0_184, point_0_185, point_0_186, point_0_187, point_0_188⟩
theorem side_check_0 : WitSideCheck c sourceRows w0 := by
  unfold WitSideCheck
  exact ⟨side_0_0, side_0_1, side_0_2, side_0_3, side_0_4, side_0_5, side_0_6, side_0_7, side_0_8⟩
#print axioms side_check_0
end JonesRec.Ore.Sys.K811Q2Order12Class0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
