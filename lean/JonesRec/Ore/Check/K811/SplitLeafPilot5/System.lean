import JonesRec.Ore.Native.WitFast
import JonesRec.Ore.Sys.SystemPacked
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.Dec
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! Untrusted specialized class data; no source binding or minimality claim. -/
namespace JonesRec.Ore.Sys.K811Q2Order2Class5
def c : SysCert := { g := 2, n := 12, k := 1, roots0 := [{ gamma := 6, factor := [(-8192 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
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
{ can := [(8589934592 / 1 : ℚ), (-61537217675264 / 55 : ℚ), (4220446861950976 / 55 : ℚ), (-178866362690568192 / 55 : ℚ), (5044456619303043072 / 55 : ℚ), (-19786910004499693568 / 11 : ℚ), (1376569171991646377472 / 55 : ℚ), (-2702035397045564514672 / 11 : ℚ), (89488630926118278580379 / 55 : ℚ), (-287348074637779966065053 / 44 : ℚ), (133899041409579901798619033 / 7040 : ℚ), (-8495747425376121105691009957 / 28160 : ℚ), (2619427968677553683353997579213 / 450560 : ℚ), (-11082311098116586018579754267413 / 163840 : ℚ), (15725522569326401932732621088714767 / 28835840 : ℚ), (-191115406613825632369212727966768007 / 57671680 : ℚ), (29258402716106739580836760747144879319 / 1845493760 : ℚ), (-56451980663630955643426721510003296041 / 922746880 : ℚ), (11408873888591454840054553239737483711443 / 59055800320 : ℚ), (-59552324135596617603280888287824808299761 / 118111600640 : ℚ), (2075250820062326228910326445485102919511199 / 1889785610240 : ℚ), (-7650935239034302219108550094399482862247067 / 3779571220480 : ℚ), (24446839086412730249053182900180879215149197 / 7559142440960 : ℚ), (-139811809877908079974816846639262736099957759 / 30236569763840 : ℚ), (2907507363877759735924724311164988504375646361 / 483785116221440 : ℚ), (-1611062270831634150495587939030308676442503757 / 241892558110720 : ℚ), (8611877124928191076055314293287650635460452497 / 1935140464885760 : ℚ), (64287617449875672059788933179209142729634780879 / 15481123719086080 : ℚ), (-1351445272254075056484557819285798948596835885563 / 61924494876344320 : ℚ), (1155210384475771565831458470558666081754592075163 / 24769797950537728 : ℚ), (-17485900071797586359519170213089896245439308216279 / 247697979505377280 : ℚ), (10333909649649234749083852211156571859722368177883 / 123848989752688640 : ℚ), (-19721144312242644607375087266215605556384529069547 / 247697979505377280 : ℚ), (123133228488540497472347998680467048329600310917253 / 1981583836043018240 : ℚ), (-19721144312242644607375087266215605556384529069547 / 495395959010754560 : ℚ), (10333909649649234749083852211156571859722368177883 / 495395959010754560 : ℚ), (-17485900071797586359519170213089896245439308216279 / 1981583836043018240 : ℚ), (1155210384475771565831458470558666081754592075163 / 396316767208603648 : ℚ), (-1351445272254075056484557819285798948596835885563 / 1981583836043018240 : ℚ), (64287617449875672059788933179209142729634780879 / 990791918021509120 : ℚ), (8611877124928191076055314293287650635460452497 / 247697979505377280 : ℚ), (-1611062270831634150495587939030308676442503757 / 61924494876344320 : ℚ), (2907507363877759735924724311164988504375646361 / 247697979505377280 : ℚ), (-139811809877908079974816846639262736099957759 / 30962247438172160 : ℚ), (24446839086412730249053182900180879215149197 / 15481123719086080 : ℚ), (-7650935239034302219108550094399482862247067 / 15481123719086080 : ℚ), (2075250820062326228910326445485102919511199 / 15481123719086080 : ℚ), (-59552324135596617603280888287824808299761 / 1935140464885760 : ℚ), (11408873888591454840054553239737483711443 / 1935140464885760 : ℚ), (-56451980663630955643426721510003296041 / 60473139527680 : ℚ), (29258402716106739580836760747144879319 / 241892558110720 : ℚ), (-191115406613825632369212727966768007 / 15118284881920 : ℚ), (15725522569326401932732621088714767 / 15118284881920 : ℚ), (-11082311098116586018579754267413 / 171798691840 : ℚ), (2619427968677553683353997579213 / 944892805120 : ℚ), (-8495747425376121105691009957 / 118111600640 : ℚ), (133899041409579901798619033 / 59055800320 : ℚ), (-287348074637779966065053 / 738197504 : ℚ), (89488630926118278580379 / 1845493760 : ℚ), (-168877212315347782167 / 46137344 : ℚ), (2688611664046184331 / 14417920 : ℚ), (-1207697143829327 / 180224 : ℚ), (76972299488877 / 450560 : ℚ), (-170580256167 / 56320 : ℚ), (62889559 / 1760 : ℚ), (-57311 / 220 : ℚ), (1 / 1 : ℚ)], a := (-8), b := (-7), pts := [((-8), 1, 0), ((-7), 0, 1)], unimodular := true }], classes := [{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 0, 0, 1], d := 30 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 0, 1, 0], d := 29 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 1, 0, 0], d := 8 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 1, 0, 0, 0], d := 7 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 1, 0, 0, 0, 0], d := 42 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 1, 0, 0, 0, 0, 0], d := 41 },
{ growth := [0, 0, 0, 0], S0 := [0, 1, 0, 0, 0, 0, 0, 0], d := 74 },
{ growth := [0, 0, 0, 0], S0 := [1, 0, 0, 0, 0, 0, 0, 0], d := 72 }] }
def w0 : WitHint := { t0 := [0, 0, 0, 0, 0, 0, 0, 1], d := 30, phi := (1 / 8388608 : ℚ), gam := (-2), p := 1076737093, x0 := 121329602, B := [] }
def w1 : WitHint := { t0 := [0, 0, 0, 0, 0, 0, 1, 0], d := 29, phi := (1 / 4194304 : ℚ), gam := (-2), p := 1077030209, x0 := 809142970, B := [] }
def w2 : WitHint := { t0 := [0, 0, 0, 0, 0, 1, 0, 0], d := 8, phi := (4 / 1 : ℚ), gam := 0, p := 1074349307, x0 := 878344309, B := [] }
def w3 : WitHint := { t0 := [0, 0, 0, 0, 1, 0, 0, 0], d := 7, phi := (8 / 1 : ℚ), gam := 0, p := 1076559409, x0 := 570436881, B := [] }
def w4 : WitHint := { t0 := [0, 0, 0, 1, 0, 0, 0, 0], d := 42, phi := (-64 / 1 : ℚ), gam := 3, p := 1075401703, x0 := 911672387, B := [] }
def w5 : WitHint := { t0 := [0, 0, 1, 0, 0, 0, 0, 0], d := 41, phi := (-128 / 1 : ℚ), gam := 3, p := 1074134489, x0 := 979871519, B := [] }
def w6 : WitHint := { t0 := [0, 1, 0, 0, 0, 0, 0, 0], d := 74, phi := (2048 / 1 : ℚ), gam := 6, p := 1083476659, x0 := 705704550, B := [] }
def w7 : WitHint := { t0 := [1, 0, 0, 0, 0, 0, 0, 0], d := 72, phi := (8192 / 1 : ℚ), gam := 6, p := 1080127339, x0 := 7263911, B := [] }
noncomputable def sourceRows : ℕ → List ℤ := JonesRec.Ore.Check.K811.Rl
theorem edge_ok : c.EdgeOK := by unfold SysCert.EdgeOK; decide +kernel
theorem canonical_ok : c.CanOK := by unfold SysCert.CanOK; decide +kernel
theorem side_5_0 : c.dcl (List.replicate c.orbits.length 0) w5.t0 = w5.d := by decide +kernel
#print axioms side_5_0
theorem side_5_1 : c.classConst w5.t0 = w5.phi := by decide +kernel
#print axioms side_5_1
theorem side_5_2 : gammaOf c.roots0 w5.t0 = w5.gam := by decide +kernel
#print axioms side_5_2
theorem side_5_3 : 2 < w5.p := by decide +kernel
#print axioms side_5_3
theorem side_5_4 : w5.p < 2 ^ 64 := by decide +kernel
#print axioms side_5_4
theorem side_5_5 : ((w5.x0 : ℕ) : ZMod w5.p) ≠ 0 := by decide +kernel
#print axioms side_5_5
theorem side_5_6 : ((c.g : ℤ) : ZMod w5.p) ≠ 0 := by decide +kernel
#print axioms side_5_6
theorem side_5_7 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w5.p) ((c.g : ℤ) : ZMod w5.p) w5.d, y ≠ 1 := by decide +kernel
#print axioms side_5_7
theorem point_5_0 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (979871519 : ZMod w5.p) ≠ 0 ∧ w5.numv (979871519 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (979871519 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_1 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (885608549 : ZMod w5.p) ≠ 0 ∧ w5.numv (885608549 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (885608549 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_2 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (697082609 : ZMod w5.p) ≠ 0 ∧ w5.numv (697082609 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (697082609 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_3 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (320030729 : ZMod w5.p) ≠ 0 ∧ w5.numv (320030729 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (320030729 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_4 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (640061458 : ZMod w5.p) ≠ 0 ∧ w5.numv (640061458 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (640061458 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_5 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (205988427 : ZMod w5.p) ≠ 0 ∧ w5.numv (205988427 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (205988427 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_6 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (411976854 : ZMod w5.p) ≠ 0 ∧ w5.numv (411976854 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (411976854 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_7 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (823953708 : ZMod w5.p) ≠ 0 ∧ w5.numv (823953708 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (823953708 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_8 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (573772927 : ZMod w5.p) ≠ 0 ∧ w5.numv (573772927 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (573772927 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_9 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (73411365 : ZMod w5.p) ≠ 0 ∧ w5.numv (73411365 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (73411365 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_10 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (146822730 : ZMod w5.p) ≠ 0 ∧ w5.numv (146822730 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (146822730 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_11 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (293645460 : ZMod w5.p) ≠ 0 ∧ w5.numv (293645460 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (293645460 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_12 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (587290920 : ZMod w5.p) ≠ 0 ∧ w5.numv (587290920 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (587290920 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_13 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (100447351 : ZMod w5.p) ≠ 0 ∧ w5.numv (100447351 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (100447351 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_14 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (200894702 : ZMod w5.p) ≠ 0 ∧ w5.numv (200894702 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (200894702 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_15 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (401789404 : ZMod w5.p) ≠ 0 ∧ w5.numv (401789404 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (401789404 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_16 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (803578808 : ZMod w5.p) ≠ 0 ∧ w5.numv (803578808 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (803578808 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_17 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (533023127 : ZMod w5.p) ≠ 0 ∧ w5.numv (533023127 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (533023127 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_18 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1066046254 : ZMod w5.p) ≠ 0 ∧ w5.numv (1066046254 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (1066046254 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_19 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1057958019 : ZMod w5.p) ≠ 0 ∧ w5.numv (1057958019 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (1057958019 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_20 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1041781549 : ZMod w5.p) ≠ 0 ∧ w5.numv (1041781549 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (1041781549 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_21 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1009428609 : ZMod w5.p) ≠ 0 ∧ w5.numv (1009428609 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (1009428609 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_22 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (944722729 : ZMod w5.p) ≠ 0 ∧ w5.numv (944722729 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (944722729 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_23 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (815310969 : ZMod w5.p) ≠ 0 ∧ w5.numv (815310969 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (815310969 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_24 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (556487449 : ZMod w5.p) ≠ 0 ∧ w5.numv (556487449 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (556487449 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_25 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (38840409 : ZMod w5.p) ≠ 0 ∧ w5.numv (38840409 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (38840409 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_26 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (77680818 : ZMod w5.p) ≠ 0 ∧ w5.numv (77680818 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (77680818 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_27 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (155361636 : ZMod w5.p) ≠ 0 ∧ w5.numv (155361636 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (155361636 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_28 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (310723272 : ZMod w5.p) ≠ 0 ∧ w5.numv (310723272 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (310723272 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_29 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (621446544 : ZMod w5.p) ≠ 0 ∧ w5.numv (621446544 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (621446544 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_30 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (168758599 : ZMod w5.p) ≠ 0 ∧ w5.numv (168758599 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (168758599 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_31 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (337517198 : ZMod w5.p) ≠ 0 ∧ w5.numv (337517198 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (337517198 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_32 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (675034396 : ZMod w5.p) ≠ 0 ∧ w5.numv (675034396 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (675034396 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_33 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (275934303 : ZMod w5.p) ≠ 0 ∧ w5.numv (275934303 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (275934303 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_34 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (551868606 : ZMod w5.p) ≠ 0 ∧ w5.numv (551868606 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (551868606 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_35 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (29602723 : ZMod w5.p) ≠ 0 ∧ w5.numv (29602723 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (29602723 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_36 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (59205446 : ZMod w5.p) ≠ 0 ∧ w5.numv (59205446 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (59205446 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_37 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (118410892 : ZMod w5.p) ≠ 0 ∧ w5.numv (118410892 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (118410892 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_38 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (236821784 : ZMod w5.p) ≠ 0 ∧ w5.numv (236821784 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (236821784 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_39 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (473643568 : ZMod w5.p) ≠ 0 ∧ w5.numv (473643568 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (473643568 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_40 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (947287136 : ZMod w5.p) ≠ 0 ∧ w5.numv (947287136 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (947287136 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_5_41 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (820439783 : ZMod w5.p) ≠ 0 ∧ w5.numv (820439783 : ZMod w5.p) ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) (820439783 : ZMod w5.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_list_5 : ptsL ((c.g : ℤ) : ZMod w5.p) ((w5.x0 : ℕ) : ZMod w5.p) (w5.d + 1) = ([979871519, 885608549, 697082609, 320030729, 640061458, 205988427, 411976854, 823953708, 573772927, 73411365, 146822730, 293645460, 587290920, 100447351, 200894702, 401789404, 803578808, 533023127, 1066046254, 1057958019, 1041781549, 1009428609, 944722729, 815310969, 556487449, 38840409, 77680818, 155361636, 310723272, 621446544, 168758599, 337517198, 675034396, 275934303, 551868606, 29602723, 59205446, 118410892, 236821784, 473643568, 947287136, 820439783] : List (ZMod w5.p)) := by decide +kernel
theorem side_5_8 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w5.p) ((w5.x0 : ℕ) : ZMod w5.p) (w5.d + 1), JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) y ≠ 0 ∧ w5.numv y ≠ 0 ∧ DvOf w5.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0 := by
  rw [point_list_5]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨point_5_0, point_5_1, point_5_2, point_5_3, point_5_4, point_5_5, point_5_6, point_5_7, point_5_8, point_5_9, point_5_10, point_5_11, point_5_12, point_5_13, point_5_14, point_5_15, point_5_16, point_5_17, point_5_18, point_5_19, point_5_20, point_5_21, point_5_22, point_5_23, point_5_24, point_5_25, point_5_26, point_5_27, point_5_28, point_5_29, point_5_30, point_5_31, point_5_32, point_5_33, point_5_34, point_5_35, point_5_36, point_5_37, point_5_38, point_5_39, point_5_40, point_5_41⟩
theorem side_check_5 : WitSideCheck c sourceRows w5 := by
  unfold WitSideCheck
  exact ⟨side_5_0, side_5_1, side_5_2, side_5_3, side_5_4, side_5_5, side_5_6, side_5_7, side_5_8⟩
#print axioms side_check_5
end JonesRec.Ore.Sys.K811Q2Order2Class5

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
