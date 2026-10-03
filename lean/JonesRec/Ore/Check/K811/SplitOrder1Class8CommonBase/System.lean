import JonesRec.Ore.Native.WitFast
import JonesRec.Ore.Sys.SystemPacked
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.Dec
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! Untrusted specialized class data; no source binding or minimality claim. -/
namespace JonesRec.Ore.Sys.K811Q2Order1Class8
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
def w8 : WitHint := { t0 := [1, 0, 0, 0, 0, 0, 0, 0, 0], d := 79, phi := (8192 / 1 : ℚ), gam := 6, p := 1078351331, x0 := 1035988311, B := [] }
noncomputable def sourceRows : ℕ → List ℤ := JonesRec.Ore.Check.K811.A2
theorem edge_ok : c.EdgeOK := by unfold SysCert.EdgeOK; decide +kernel
theorem canonical_ok : c.CanOK := by unfold SysCert.CanOK; decide +kernel
theorem side_8_0 : c.dcl (List.replicate c.orbits.length 0) w8.t0 = w8.d := by decide +kernel
#print axioms side_8_0
theorem side_8_1 : c.classConst w8.t0 = w8.phi := by decide +kernel
#print axioms side_8_1
theorem side_8_2 : gammaOf c.roots0 w8.t0 = w8.gam := by decide +kernel
#print axioms side_8_2
theorem side_8_3 : 2 < w8.p := by decide +kernel
#print axioms side_8_3
theorem side_8_4 : w8.p < 2 ^ 64 := by decide +kernel
#print axioms side_8_4
theorem side_8_5 : ((w8.x0 : ℕ) : ZMod w8.p) ≠ 0 := by decide +kernel
#print axioms side_8_5
theorem side_8_6 : ((c.g : ℤ) : ZMod w8.p) ≠ 0 := by decide +kernel
#print axioms side_8_6
theorem side_8_7 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w8.p) ((c.g : ℤ) : ZMod w8.p) w8.d, y ≠ 1 := by decide +kernel
#print axioms side_8_7
theorem point_8_0 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1035988311 : ZMod w8.p) ≠ 0 ∧ w8.numv (1035988311 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (1035988311 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_1 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (993625291 : ZMod w8.p) ≠ 0 ∧ w8.numv (993625291 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (993625291 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_2 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (908899251 : ZMod w8.p) ≠ 0 ∧ w8.numv (908899251 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (908899251 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_3 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (739447171 : ZMod w8.p) ≠ 0 ∧ w8.numv (739447171 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (739447171 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_4 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (400543011 : ZMod w8.p) ≠ 0 ∧ w8.numv (400543011 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (400543011 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_5 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (801086022 : ZMod w8.p) ≠ 0 ∧ w8.numv (801086022 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (801086022 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_6 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (523820713 : ZMod w8.p) ≠ 0 ∧ w8.numv (523820713 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (523820713 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_7 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1047641426 : ZMod w8.p) ≠ 0 ∧ w8.numv (1047641426 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (1047641426 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_8 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1016931521 : ZMod w8.p) ≠ 0 ∧ w8.numv (1016931521 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (1016931521 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_9 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (955511711 : ZMod w8.p) ≠ 0 ∧ w8.numv (955511711 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (955511711 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_10 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (832672091 : ZMod w8.p) ≠ 0 ∧ w8.numv (832672091 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (832672091 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_11 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (586992851 : ZMod w8.p) ≠ 0 ∧ w8.numv (586992851 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (586992851 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_12 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (95634371 : ZMod w8.p) ≠ 0 ∧ w8.numv (95634371 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (95634371 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_13 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (191268742 : ZMod w8.p) ≠ 0 ∧ w8.numv (191268742 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (191268742 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_14 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (382537484 : ZMod w8.p) ≠ 0 ∧ w8.numv (382537484 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (382537484 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_15 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (765074968 : ZMod w8.p) ≠ 0 ∧ w8.numv (765074968 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (765074968 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_16 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (451798605 : ZMod w8.p) ≠ 0 ∧ w8.numv (451798605 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (451798605 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_17 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (903597210 : ZMod w8.p) ≠ 0 ∧ w8.numv (903597210 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (903597210 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_18 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (728843089 : ZMod w8.p) ≠ 0 ∧ w8.numv (728843089 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (728843089 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_19 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (379334847 : ZMod w8.p) ≠ 0 ∧ w8.numv (379334847 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (379334847 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_20 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (758669694 : ZMod w8.p) ≠ 0 ∧ w8.numv (758669694 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (758669694 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_21 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (438988057 : ZMod w8.p) ≠ 0 ∧ w8.numv (438988057 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (438988057 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_22 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (877976114 : ZMod w8.p) ≠ 0 ∧ w8.numv (877976114 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (877976114 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_23 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (677600897 : ZMod w8.p) ≠ 0 ∧ w8.numv (677600897 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (677600897 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_24 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (276850463 : ZMod w8.p) ≠ 0 ∧ w8.numv (276850463 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (276850463 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_25 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (553700926 : ZMod w8.p) ≠ 0 ∧ w8.numv (553700926 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (553700926 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_26 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (29050521 : ZMod w8.p) ≠ 0 ∧ w8.numv (29050521 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (29050521 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_27 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (58101042 : ZMod w8.p) ≠ 0 ∧ w8.numv (58101042 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (58101042 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_28 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (116202084 : ZMod w8.p) ≠ 0 ∧ w8.numv (116202084 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (116202084 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_29 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (232404168 : ZMod w8.p) ≠ 0 ∧ w8.numv (232404168 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (232404168 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_30 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (464808336 : ZMod w8.p) ≠ 0 ∧ w8.numv (464808336 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (464808336 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_31 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (929616672 : ZMod w8.p) ≠ 0 ∧ w8.numv (929616672 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (929616672 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_32 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (780882013 : ZMod w8.p) ≠ 0 ∧ w8.numv (780882013 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (780882013 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_33 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (483412695 : ZMod w8.p) ≠ 0 ∧ w8.numv (483412695 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (483412695 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_34 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (966825390 : ZMod w8.p) ≠ 0 ∧ w8.numv (966825390 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (966825390 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_35 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (855299449 : ZMod w8.p) ≠ 0 ∧ w8.numv (855299449 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (855299449 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_36 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (632247567 : ZMod w8.p) ≠ 0 ∧ w8.numv (632247567 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (632247567 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_37 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (186143803 : ZMod w8.p) ≠ 0 ∧ w8.numv (186143803 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (186143803 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_38 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (372287606 : ZMod w8.p) ≠ 0 ∧ w8.numv (372287606 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (372287606 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_39 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (744575212 : ZMod w8.p) ≠ 0 ∧ w8.numv (744575212 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (744575212 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_40 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (410799093 : ZMod w8.p) ≠ 0 ∧ w8.numv (410799093 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (410799093 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_41 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (821598186 : ZMod w8.p) ≠ 0 ∧ w8.numv (821598186 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (821598186 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_42 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (564845041 : ZMod w8.p) ≠ 0 ∧ w8.numv (564845041 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (564845041 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_43 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (51338751 : ZMod w8.p) ≠ 0 ∧ w8.numv (51338751 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (51338751 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_44 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (102677502 : ZMod w8.p) ≠ 0 ∧ w8.numv (102677502 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (102677502 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_45 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (205355004 : ZMod w8.p) ≠ 0 ∧ w8.numv (205355004 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (205355004 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_46 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (410710008 : ZMod w8.p) ≠ 0 ∧ w8.numv (410710008 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (410710008 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_47 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (821420016 : ZMod w8.p) ≠ 0 ∧ w8.numv (821420016 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (821420016 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_48 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (564488701 : ZMod w8.p) ≠ 0 ∧ w8.numv (564488701 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (564488701 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_49 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (50626071 : ZMod w8.p) ≠ 0 ∧ w8.numv (50626071 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (50626071 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_50 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (101252142 : ZMod w8.p) ≠ 0 ∧ w8.numv (101252142 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (101252142 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_51 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (202504284 : ZMod w8.p) ≠ 0 ∧ w8.numv (202504284 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (202504284 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_52 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (405008568 : ZMod w8.p) ≠ 0 ∧ w8.numv (405008568 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (405008568 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_53 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (810017136 : ZMod w8.p) ≠ 0 ∧ w8.numv (810017136 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (810017136 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_54 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (541682941 : ZMod w8.p) ≠ 0 ∧ w8.numv (541682941 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (541682941 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_55 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (5014551 : ZMod w8.p) ≠ 0 ∧ w8.numv (5014551 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (5014551 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_56 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (10029102 : ZMod w8.p) ≠ 0 ∧ w8.numv (10029102 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (10029102 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_57 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (20058204 : ZMod w8.p) ≠ 0 ∧ w8.numv (20058204 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (20058204 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_58 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (40116408 : ZMod w8.p) ≠ 0 ∧ w8.numv (40116408 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (40116408 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_59 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (80232816 : ZMod w8.p) ≠ 0 ∧ w8.numv (80232816 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (80232816 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_60 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (160465632 : ZMod w8.p) ≠ 0 ∧ w8.numv (160465632 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (160465632 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_61 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (320931264 : ZMod w8.p) ≠ 0 ∧ w8.numv (320931264 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (320931264 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_62 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (641862528 : ZMod w8.p) ≠ 0 ∧ w8.numv (641862528 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (641862528 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_63 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (205373725 : ZMod w8.p) ≠ 0 ∧ w8.numv (205373725 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (205373725 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_64 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (410747450 : ZMod w8.p) ≠ 0 ∧ w8.numv (410747450 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (410747450 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_65 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (821494900 : ZMod w8.p) ≠ 0 ∧ w8.numv (821494900 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (821494900 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_66 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (564638469 : ZMod w8.p) ≠ 0 ∧ w8.numv (564638469 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (564638469 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_67 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (50925607 : ZMod w8.p) ≠ 0 ∧ w8.numv (50925607 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (50925607 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_68 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (101851214 : ZMod w8.p) ≠ 0 ∧ w8.numv (101851214 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (101851214 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_69 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (203702428 : ZMod w8.p) ≠ 0 ∧ w8.numv (203702428 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (203702428 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_70 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (407404856 : ZMod w8.p) ≠ 0 ∧ w8.numv (407404856 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (407404856 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_71 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (814809712 : ZMod w8.p) ≠ 0 ∧ w8.numv (814809712 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (814809712 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_72 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (551268093 : ZMod w8.p) ≠ 0 ∧ w8.numv (551268093 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (551268093 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_73 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (24184855 : ZMod w8.p) ≠ 0 ∧ w8.numv (24184855 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (24184855 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_74 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (48369710 : ZMod w8.p) ≠ 0 ∧ w8.numv (48369710 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (48369710 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_75 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (96739420 : ZMod w8.p) ≠ 0 ∧ w8.numv (96739420 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (96739420 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_76 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (193478840 : ZMod w8.p) ≠ 0 ∧ w8.numv (193478840 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (193478840 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_77 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (386957680 : ZMod w8.p) ≠ 0 ∧ w8.numv (386957680 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (386957680 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_78 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (773915360 : ZMod w8.p) ≠ 0 ∧ w8.numv (773915360 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (773915360 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_8_79 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (469479389 : ZMod w8.p) ≠ 0 ∧ w8.numv (469479389 : ZMod w8.p) ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) (469479389 : ZMod w8.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_list_8 : ptsL ((c.g : ℤ) : ZMod w8.p) ((w8.x0 : ℕ) : ZMod w8.p) (w8.d + 1) = ([1035988311, 993625291, 908899251, 739447171, 400543011, 801086022, 523820713, 1047641426, 1016931521, 955511711, 832672091, 586992851, 95634371, 191268742, 382537484, 765074968, 451798605, 903597210, 728843089, 379334847, 758669694, 438988057, 877976114, 677600897, 276850463, 553700926, 29050521, 58101042, 116202084, 232404168, 464808336, 929616672, 780882013, 483412695, 966825390, 855299449, 632247567, 186143803, 372287606, 744575212, 410799093, 821598186, 564845041, 51338751, 102677502, 205355004, 410710008, 821420016, 564488701, 50626071, 101252142, 202504284, 405008568, 810017136, 541682941, 5014551, 10029102, 20058204, 40116408, 80232816, 160465632, 320931264, 641862528, 205373725, 410747450, 821494900, 564638469, 50925607, 101851214, 203702428, 407404856, 814809712, 551268093, 24184855, 48369710, 96739420, 193478840, 386957680, 773915360, 469479389] : List (ZMod w8.p)) := by decide +kernel
theorem side_8_8 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w8.p) ((w8.x0 : ℕ) : ZMod w8.p) (w8.d + 1), JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) y ≠ 0 ∧ w8.numv y ≠ 0 ∧ DvOf w8.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0 := by
  rw [point_list_8]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨point_8_0, point_8_1, point_8_2, point_8_3, point_8_4, point_8_5, point_8_6, point_8_7, point_8_8, point_8_9, point_8_10, point_8_11, point_8_12, point_8_13, point_8_14, point_8_15, point_8_16, point_8_17, point_8_18, point_8_19, point_8_20, point_8_21, point_8_22, point_8_23, point_8_24, point_8_25, point_8_26, point_8_27, point_8_28, point_8_29, point_8_30, point_8_31, point_8_32, point_8_33, point_8_34, point_8_35, point_8_36, point_8_37, point_8_38, point_8_39, point_8_40, point_8_41, point_8_42, point_8_43, point_8_44, point_8_45, point_8_46, point_8_47, point_8_48, point_8_49, point_8_50, point_8_51, point_8_52, point_8_53, point_8_54, point_8_55, point_8_56, point_8_57, point_8_58, point_8_59, point_8_60, point_8_61, point_8_62, point_8_63, point_8_64, point_8_65, point_8_66, point_8_67, point_8_68, point_8_69, point_8_70, point_8_71, point_8_72, point_8_73, point_8_74, point_8_75, point_8_76, point_8_77, point_8_78, point_8_79⟩
theorem side_check_8 : WitSideCheck c sourceRows w8 := by
  unfold WitSideCheck
  exact ⟨side_8_0, side_8_1, side_8_2, side_8_3, side_8_4, side_8_5, side_8_6, side_8_7, side_8_8⟩
#print axioms side_check_8
end JonesRec.Ore.Sys.K811Q2Order1Class8

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
