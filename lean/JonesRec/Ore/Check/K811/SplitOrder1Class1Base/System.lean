import JonesRec.Ore.Native.WitFast
import JonesRec.Ore.Sys.SystemPacked
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.Dec
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! Untrusted specialized class data; no source binding or minimality claim. -/
namespace JonesRec.Ore.Sys.K811Q2Order1Class1
def c : SysCert := { g := 2, n := 13, k := 1, roots0 := [{ gamma := 6, factor := [(-8192 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 6, factor := [(-2048 / 1 : ℚ), (1 / 1 : ℚ)], mult := 2 },
{ gamma := 3, factor := [(128 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 3, factor := [(64 / 1 : ℚ), (1 / 1 : ℚ)], mult := 3 },
{ gamma := 0, factor := [(-16 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 0, factor := [(-8 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 0, factor := [(-4 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := (-2), factor := [(-1 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := (-2), factor := [(-1 / 2 : ℚ), (1 / 1 : ℚ)], mult := 2 }], rootsoo := [{ gamma := (-2), factor := [(-1 / 64 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := (-2), factor := [(-1 / 32 : ℚ), (1 / 1 : ℚ)], mult := 2 },
{ gamma := 0, factor := [(-1 / 4 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 0, factor := [(-1 / 8 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 0, factor := [(-1 / 16 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 3, factor := [(4 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 3, factor := [(8 / 1 : ℚ), (1 / 1 : ℚ)], mult := 3 },
{ gamma := 6, factor := [(-32 / 1 : ℚ), (1 / 1 : ℚ)], mult := 1 },
{ gamma := 6, factor := [(-128 / 1 : ℚ), (1 / 1 : ℚ)], mult := 2 }], orbits := [{ can := [(1 / 1 : ℚ), (1 / 1 : ℚ)], a := (-13), b := (-2), pts := [((-13), 1, 0), ((-12), 1, 0), ((-11), 1, 0), ((-10), 1, 0), ((-9), 1, 0), ((-8), 1, 0), ((-7), 0, 1), ((-6), 0, 1), ((-5), 0, 1), ((-4), 0, 1), ((-3), 0, 1), ((-2), 0, 1)], unimodular := true },
{ can := [(-1 / 1 : ℚ), (1 / 1 : ℚ)], a := (-14), b := (-1), pts := [((-14), 0, 1), ((-12), 1, 0), ((-11), 1, 0), ((-10), 1, 0), ((-9), 1, 0), ((-8), 1, 0), ((-7), 0, 1), ((-6), 0, 1), ((-5), 0, 1), ((-4), 0, 1), ((-3), 0, 1), ((-1), 1, 0)], unimodular := true },
{ can := [(-2 / 1 : ℚ), (0 / 1 : ℚ), (1 / 1 : ℚ)], a := (-14), b := (-2), pts := [((-14), 1, 0), ((-13), 1, 0), ((-12), 1, 0), ((-11), 1, 0), ((-10), 1, 0), ((-9), 1, 0), ((-7), 0, 1), ((-6), 0, 1), ((-5), 0, 1), ((-4), 0, 1), ((-3), 0, 1), ((-2), 0, 1)], unimodular := true },
{ can := [(1 / 1 : ℚ), (-4866129 / 17248 : ℚ), (1612164297 / 39424 : ℚ), (-2331225774351 / 630784 : ℚ), (31644631705180611 / 141295616 : ℚ), (-121903355503801401 / 12845056 : ℚ), (210998228164722729413 / 738197504 : ℚ), (-35795665549419563213817 / 5905580032 : ℚ), (73086949236753745861696803 / 841813590016 : ℚ), (-8581135987893406080641506083 / 10582799417344 : ℚ), (22367491570258758069083848949279 / 2370547069485056 : ℚ), (-312431761475805955558573225597823 / 862017116176384 : ℚ), (3797017175193148788173392700478837755 / 303430024894087168 : ℚ), (-712108005260213777344704840453909043027 / 2427440199152697344 : ℚ), (97910356256805450296469546651574669088187 / 19419521593221578752 : ℚ), (-1494620675655954534697235845464715635253429 / 22193738963681804288 : ℚ), (899742115652308523379239503826938282001619921 / 1242849381966181040128 : ℚ), (-63626730244501242300701624374925808924165733291 / 9942795055729448321024 : ℚ), (3751371350237582039512554470097580721175299863255 / 79542360445835586568192 : ℚ), (-186099912525232042803678621564269511687068899255021 / 636338883566684692545536 : ℚ), (1954304319991267037901518894512479726156641717893361 / 1272677767133369385091072 : ℚ), (-139689269184316005914495293477786582783079186090303273 / 20362844274133910161457152 : ℚ), (66672151760115244119875617604198249460246668273870987 / 2545355534266738770182144 : ℚ), (-56030831960215734744068944837310875847825808872775165357 / 651611016772285125166628864 : ℚ), (638044542973676736576289375616871264273285709045542691191 / 2606444067089140500666515456 : ℚ), (-227413871037532654463333077166242465925127278691407540411 / 372349152441305785809502208 : ℚ), (27928794643544057027026245523064351640453734735506490072541 / 20851552536713124005332123648 : ℚ), (-37867656976954110032889043989056127310965723188243979122377 / 15164765481245908367514271744 : ℚ), (2289373983524607814008468913295829079554768513598145096424979 / 667249681174819968170627956736 : ℚ), (-2273216946013239449438550227396009932400135319060480974740853 / 1334499362349639936341255913472 : ℚ), (-14063030095657349635260404285676197527947605593982048141438773 / 5337997449398559745365023653888 : ℚ), (-45522752181867657561404558750049709802704759986784814643016153 / 1525142128399588498675721043968 : ℚ), (26780046493848529232438477959577535512964008423355044131642960751 / 85407959190376955925840378462208 : ℚ), (-131507506060421454683741992721032501402797889065659066439432050997 / 85407959190376955925840378462208 : ℚ), (27992763679825259790852721722608757052414697068769923622547715963 / 5337997449398559745365023653888 : ℚ), (-9406120220871844792703793094254817860564510073922850661757482611717 / 683263673523015647406723027697664 : ℚ), (19936494958431289804721716097993100630703834688708679937580953906945 / 683263673523015647406723027697664 : ℚ), (-140305962022637625165381847538908360059386009513318822107934999595329 / 2733054694092062589626892110790656 : ℚ), (419114205666285807474251964907345973471826226579723621286989641510395 / 5466109388184125179253784221581312 : ℚ), (-271785835220228315708881219948698218055387422890631125712301630500071 / 2733054694092062589626892110790656 : ℚ), (78351597908458584478993745801014636969998013062382437878994746119189 / 683263673523015647406723027697664 : ℚ), (-327771629015265583519325587620640084599964321760998015286503922857711 / 2733054694092062589626892110790656 : ℚ), (78351597908458584478993745801014636969998013062382437878994746119189 / 683263673523015647406723027697664 : ℚ), (-271785835220228315708881219948698218055387422890631125712301630500071 / 2733054694092062589626892110790656 : ℚ), (419114205666285807474251964907345973471826226579723621286989641510395 / 5466109388184125179253784221581312 : ℚ), (-140305962022637625165381847538908360059386009513318822107934999595329 / 2733054694092062589626892110790656 : ℚ), (19936494958431289804721716097993100630703834688708679937580953906945 / 683263673523015647406723027697664 : ℚ), (-9406120220871844792703793094254817860564510073922850661757482611717 / 683263673523015647406723027697664 : ℚ), (27992763679825259790852721722608757052414697068769923622547715963 / 5337997449398559745365023653888 : ℚ), (-131507506060421454683741992721032501402797889065659066439432050997 / 85407959190376955925840378462208 : ℚ), (26780046493848529232438477959577535512964008423355044131642960751 / 85407959190376955925840378462208 : ℚ), (-45522752181867657561404558750049709802704759986784814643016153 / 1525142128399588498675721043968 : ℚ), (-14063030095657349635260404285676197527947605593982048141438773 / 5337997449398559745365023653888 : ℚ), (-2273216946013239449438550227396009932400135319060480974740853 / 1334499362349639936341255913472 : ℚ), (2289373983524607814008468913295829079554768513598145096424979 / 667249681174819968170627956736 : ℚ), (-37867656976954110032889043989056127310965723188243979122377 / 15164765481245908367514271744 : ℚ), (27928794643544057027026245523064351640453734735506490072541 / 20851552536713124005332123648 : ℚ), (-227413871037532654463333077166242465925127278691407540411 / 372349152441305785809502208 : ℚ), (638044542973676736576289375616871264273285709045542691191 / 2606444067089140500666515456 : ℚ), (-56030831960215734744068944837310875847825808872775165357 / 651611016772285125166628864 : ℚ), (66672151760115244119875617604198249460246668273870987 / 2545355534266738770182144 : ℚ), (-139689269184316005914495293477786582783079186090303273 / 20362844274133910161457152 : ℚ), (1954304319991267037901518894512479726156641717893361 / 1272677767133369385091072 : ℚ), (-186099912525232042803678621564269511687068899255021 / 636338883566684692545536 : ℚ), (3751371350237582039512554470097580721175299863255 / 79542360445835586568192 : ℚ), (-63626730244501242300701624374925808924165733291 / 9942795055729448321024 : ℚ), (899742115652308523379239503826938282001619921 / 1242849381966181040128 : ℚ), (-1494620675655954534697235845464715635253429 / 22193738963681804288 : ℚ), (97910356256805450296469546651574669088187 / 19419521593221578752 : ℚ), (-712108005260213777344704840453909043027 / 2427440199152697344 : ℚ), (3797017175193148788173392700478837755 / 303430024894087168 : ℚ), (-312431761475805955558573225597823 / 862017116176384 : ℚ), (22367491570258758069083848949279 / 2370547069485056 : ℚ), (-8581135987893406080641506083 / 10582799417344 : ℚ), (73086949236753745861696803 / 841813590016 : ℚ), (-35795665549419563213817 / 5905580032 : ℚ), (210998228164722729413 / 738197504 : ℚ), (-121903355503801401 / 12845056 : ℚ), (31644631705180611 / 141295616 : ℚ), (-2331225774351 / 630784 : ℚ), (1612164297 / 39424 : ℚ), (-4866129 / 17248 : ℚ), (1 / 1 : ℚ)], a := (-8), b := (-7), pts := [((-8), 1, 0), ((-7), 0, 1)], unimodular := true }], classes := [{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 0, 0, 0, 1], d := 33 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 0, 0, 1, 0], d := 32 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 0, 1, 0, 0], d := 9 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 0, 1, 0, 0, 0], d := 8 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 0, 1, 0, 0, 0, 0], d := 7 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 0, 1, 0, 0, 0, 0, 0], d := 46 },
{ growth := [0, 0, 0, 0], S0 := [0, 0, 1, 0, 0, 0, 0, 0, 0], d := 45 },
{ growth := [0, 0, 0, 0], S0 := [0, 1, 0, 0, 0, 0, 0, 0, 0], d := 81 },
{ growth := [0, 0, 0, 0], S0 := [1, 0, 0, 0, 0, 0, 0, 0, 0], d := 79 }] }
def w0 : WitHint := { t0 := [0, 0, 0, 0, 0, 0, 0, 0, 1], d := 33, phi := (1 / 33554432 : ℚ), gam := (-2), p := 1078351331, x0 := 131027520, B := [] }
def w1 : WitHint := { t0 := [0, 0, 0, 0, 0, 0, 0, 1, 0], d := 32, phi := (1 / 16777216 : ℚ), gam := (-2), p := 1075065127, x0 := 979089979, B := [] }
def w2 : WitHint := { t0 := [0, 0, 0, 0, 0, 0, 1, 0, 0], d := 9, phi := (4 / 1 : ℚ), gam := 0, p := 1083038393, x0 := 594892677, B := [] }
def w3 : WitHint := { t0 := [0, 0, 0, 0, 0, 1, 0, 0, 0], d := 8, phi := (8 / 1 : ℚ), gam := 0, p := 1079932739, x0 := 196222869, B := [] }
def w4 : WitHint := { t0 := [0, 0, 0, 0, 1, 0, 0, 0, 0], d := 7, phi := (16 / 1 : ℚ), gam := 0, p := 1081254193, x0 := 476843642, B := [] }
def w5 : WitHint := { t0 := [0, 0, 0, 1, 0, 0, 0, 0, 0], d := 46, phi := (-64 / 1 : ℚ), gam := 3, p := 1083680987, x0 := 92178229, B := [] }
def w6 : WitHint := { t0 := [0, 0, 1, 0, 0, 0, 0, 0, 0], d := 45, phi := (-128 / 1 : ℚ), gam := 3, p := 1077782513, x0 := 32129423, B := [] }
def w7 : WitHint := { t0 := [0, 1, 0, 0, 0, 0, 0, 0, 0], d := 81, phi := (2048 / 1 : ℚ), gam := 6, p := 1074792281, x0 := 663223682, B := [] }
def w8 : WitHint := { t0 := [1, 0, 0, 0, 0, 0, 0, 0, 0], d := 79, phi := (8192 / 1 : ℚ), gam := 6, p := 1076062747, x0 := 1035988311, B := [] }
noncomputable def sourceRows : ℕ → List ℤ := JonesRec.Ore.Check.K811.A2
theorem edge_ok : c.EdgeOK := by unfold SysCert.EdgeOK; decide +kernel
theorem canonical_ok : c.CanOK := by unfold SysCert.CanOK; decide +kernel
theorem side_1_0 : c.dcl (List.replicate c.orbits.length 0) w1.t0 = w1.d := by decide +kernel
#print axioms side_1_0
theorem side_1_1 : c.classConst w1.t0 = w1.phi := by decide +kernel
#print axioms side_1_1
theorem side_1_2 : gammaOf c.roots0 w1.t0 = w1.gam := by decide +kernel
#print axioms side_1_2
theorem side_1_3 : 2 < w1.p := by decide +kernel
#print axioms side_1_3
theorem side_1_4 : w1.p < 2 ^ 64 := by decide +kernel
#print axioms side_1_4
theorem side_1_5 : ((w1.x0 : ℕ) : ZMod w1.p) ≠ 0 := by decide +kernel
#print axioms side_1_5
theorem side_1_6 : ((c.g : ℤ) : ZMod w1.p) ≠ 0 := by decide +kernel
#print axioms side_1_6
theorem side_1_7 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w1.p) ((c.g : ℤ) : ZMod w1.p) w1.d, y ≠ 1 := by decide +kernel
#print axioms side_1_7
theorem point_1_0 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (979089979 : ZMod w1.p) ≠ 0 ∧ w1.numv (979089979 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (979089979 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_1 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (883114831 : ZMod w1.p) ≠ 0 ∧ w1.numv (883114831 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (883114831 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_2 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (691164535 : ZMod w1.p) ≠ 0 ∧ w1.numv (691164535 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (691164535 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_3 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (307263943 : ZMod w1.p) ≠ 0 ∧ w1.numv (307263943 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (307263943 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_4 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (614527886 : ZMod w1.p) ≠ 0 ∧ w1.numv (614527886 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (614527886 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_5 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (153990645 : ZMod w1.p) ≠ 0 ∧ w1.numv (153990645 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (153990645 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_6 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (307981290 : ZMod w1.p) ≠ 0 ∧ w1.numv (307981290 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (307981290 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_7 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (615962580 : ZMod w1.p) ≠ 0 ∧ w1.numv (615962580 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (615962580 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_8 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (156860033 : ZMod w1.p) ≠ 0 ∧ w1.numv (156860033 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (156860033 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_9 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (313720066 : ZMod w1.p) ≠ 0 ∧ w1.numv (313720066 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (313720066 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_10 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (627440132 : ZMod w1.p) ≠ 0 ∧ w1.numv (627440132 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (627440132 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_11 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (179815137 : ZMod w1.p) ≠ 0 ∧ w1.numv (179815137 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (179815137 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_12 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (359630274 : ZMod w1.p) ≠ 0 ∧ w1.numv (359630274 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (359630274 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_13 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (719260548 : ZMod w1.p) ≠ 0 ∧ w1.numv (719260548 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (719260548 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_14 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (363455969 : ZMod w1.p) ≠ 0 ∧ w1.numv (363455969 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (363455969 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_15 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (726911938 : ZMod w1.p) ≠ 0 ∧ w1.numv (726911938 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (726911938 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_16 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (378758749 : ZMod w1.p) ≠ 0 ∧ w1.numv (378758749 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (378758749 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_17 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (757517498 : ZMod w1.p) ≠ 0 ∧ w1.numv (757517498 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (757517498 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_18 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (439969869 : ZMod w1.p) ≠ 0 ∧ w1.numv (439969869 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (439969869 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_19 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (879939738 : ZMod w1.p) ≠ 0 ∧ w1.numv (879939738 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (879939738 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_20 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (684814349 : ZMod w1.p) ≠ 0 ∧ w1.numv (684814349 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (684814349 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_21 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (294563571 : ZMod w1.p) ≠ 0 ∧ w1.numv (294563571 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (294563571 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_22 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (589127142 : ZMod w1.p) ≠ 0 ∧ w1.numv (589127142 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (589127142 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_23 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (103189157 : ZMod w1.p) ≠ 0 ∧ w1.numv (103189157 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (103189157 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_24 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (206378314 : ZMod w1.p) ≠ 0 ∧ w1.numv (206378314 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (206378314 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_25 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (412756628 : ZMod w1.p) ≠ 0 ∧ w1.numv (412756628 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (412756628 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_26 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (825513256 : ZMod w1.p) ≠ 0 ∧ w1.numv (825513256 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (825513256 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_27 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (575961385 : ZMod w1.p) ≠ 0 ∧ w1.numv (575961385 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (575961385 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_28 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (76857643 : ZMod w1.p) ≠ 0 ∧ w1.numv (76857643 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (76857643 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_29 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (153715286 : ZMod w1.p) ≠ 0 ∧ w1.numv (153715286 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (153715286 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_30 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (307430572 : ZMod w1.p) ≠ 0 ∧ w1.numv (307430572 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (307430572 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_31 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (614861144 : ZMod w1.p) ≠ 0 ∧ w1.numv (614861144 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (614861144 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_1_32 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (154657161 : ZMod w1.p) ≠ 0 ∧ w1.numv (154657161 : ZMod w1.p) ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) (154657161 : ZMod w1.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_list_1 : ptsL ((c.g : ℤ) : ZMod w1.p) ((w1.x0 : ℕ) : ZMod w1.p) (w1.d + 1) = ([979089979, 883114831, 691164535, 307263943, 614527886, 153990645, 307981290, 615962580, 156860033, 313720066, 627440132, 179815137, 359630274, 719260548, 363455969, 726911938, 378758749, 757517498, 439969869, 879939738, 684814349, 294563571, 589127142, 103189157, 206378314, 412756628, 825513256, 575961385, 76857643, 153715286, 307430572, 614861144, 154657161] : List (ZMod w1.p)) := by decide +kernel
theorem side_1_8 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w1.p) ((w1.x0 : ℕ) : ZMod w1.p) (w1.d + 1), JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) y ≠ 0 ∧ w1.numv y ≠ 0 ∧ DvOf w1.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0 := by
  rw [point_list_1]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨point_1_0, point_1_1, point_1_2, point_1_3, point_1_4, point_1_5, point_1_6, point_1_7, point_1_8, point_1_9, point_1_10, point_1_11, point_1_12, point_1_13, point_1_14, point_1_15, point_1_16, point_1_17, point_1_18, point_1_19, point_1_20, point_1_21, point_1_22, point_1_23, point_1_24, point_1_25, point_1_26, point_1_27, point_1_28, point_1_29, point_1_30, point_1_31, point_1_32⟩
theorem side_check_1 : WitSideCheck c sourceRows w1 := by
  unfold WitSideCheck
  exact ⟨side_1_0, side_1_1, side_1_2, side_1_3, side_1_4, side_1_5, side_1_6, side_1_7, side_1_8⟩
#print axioms side_check_1
end JonesRec.Ore.Sys.K811Q2Order1Class1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
