import JonesRec.Ore.Native.WitFast
import JonesRec.Ore.Sys.SystemPacked
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.Dec
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! Untrusted specialized class data; no source binding or minimality claim. -/
namespace JonesRec.Ore.Sys.K811Q2Order1Class7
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
def w7 : WitHint := { t0 := [0, 1, 0, 0, 0, 0, 0, 0, 0], d := 81, phi := (2048 / 1 : ℚ), gam := 6, p := 1078351331, x0 := 663223682, B := [] }
def w8 : WitHint := { t0 := [1, 0, 0, 0, 0, 0, 0, 0, 0], d := 79, phi := (8192 / 1 : ℚ), gam := 6, p := 1076062747, x0 := 1035988311, B := [] }
noncomputable def sourceRows : ℕ → List ℤ := JonesRec.Ore.Check.K811.A2
theorem edge_ok : c.EdgeOK := by unfold SysCert.EdgeOK; decide +kernel
theorem canonical_ok : c.CanOK := by unfold SysCert.CanOK; decide +kernel
theorem side_7_0 : c.dcl (List.replicate c.orbits.length 0) w7.t0 = w7.d := by decide +kernel
#print axioms side_7_0
theorem side_7_1 : c.classConst w7.t0 = w7.phi := by decide +kernel
#print axioms side_7_1
theorem side_7_2 : gammaOf c.roots0 w7.t0 = w7.gam := by decide +kernel
#print axioms side_7_2
theorem side_7_3 : 2 < w7.p := by decide +kernel
#print axioms side_7_3
theorem side_7_4 : w7.p < 2 ^ 64 := by decide +kernel
#print axioms side_7_4
theorem side_7_5 : ((w7.x0 : ℕ) : ZMod w7.p) ≠ 0 := by decide +kernel
#print axioms side_7_5
theorem side_7_6 : ((c.g : ℤ) : ZMod w7.p) ≠ 0 := by decide +kernel
#print axioms side_7_6
theorem side_7_7 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w7.p) ((c.g : ℤ) : ZMod w7.p) w7.d, y ≠ 1 := by decide +kernel
#print axioms side_7_7
theorem point_7_0 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (663223682 : ZMod w7.p) ≠ 0 ∧ w7.numv (663223682 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (663223682 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_1 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (248096033 : ZMod w7.p) ≠ 0 ∧ w7.numv (248096033 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (248096033 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_2 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (496192066 : ZMod w7.p) ≠ 0 ∧ w7.numv (496192066 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (496192066 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_3 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (992384132 : ZMod w7.p) ≠ 0 ∧ w7.numv (992384132 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (992384132 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_4 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (906416933 : ZMod w7.p) ≠ 0 ∧ w7.numv (906416933 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (906416933 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_5 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (734482535 : ZMod w7.p) ≠ 0 ∧ w7.numv (734482535 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (734482535 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_6 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (390613739 : ZMod w7.p) ≠ 0 ∧ w7.numv (390613739 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (390613739 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_7 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (781227478 : ZMod w7.p) ≠ 0 ∧ w7.numv (781227478 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (781227478 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_8 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (484103625 : ZMod w7.p) ≠ 0 ∧ w7.numv (484103625 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (484103625 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_9 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (968207250 : ZMod w7.p) ≠ 0 ∧ w7.numv (968207250 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (968207250 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_10 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (858063169 : ZMod w7.p) ≠ 0 ∧ w7.numv (858063169 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (858063169 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_11 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (637775007 : ZMod w7.p) ≠ 0 ∧ w7.numv (637775007 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (637775007 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_12 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (197198683 : ZMod w7.p) ≠ 0 ∧ w7.numv (197198683 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (197198683 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_13 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (394397366 : ZMod w7.p) ≠ 0 ∧ w7.numv (394397366 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (394397366 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_14 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (788794732 : ZMod w7.p) ≠ 0 ∧ w7.numv (788794732 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (788794732 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_15 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (499238133 : ZMod w7.p) ≠ 0 ∧ w7.numv (499238133 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (499238133 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_16 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (998476266 : ZMod w7.p) ≠ 0 ∧ w7.numv (998476266 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (998476266 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_17 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (918601201 : ZMod w7.p) ≠ 0 ∧ w7.numv (918601201 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (918601201 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_18 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (758851071 : ZMod w7.p) ≠ 0 ∧ w7.numv (758851071 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (758851071 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_19 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (439350811 : ZMod w7.p) ≠ 0 ∧ w7.numv (439350811 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (439350811 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_20 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (878701622 : ZMod w7.p) ≠ 0 ∧ w7.numv (878701622 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (878701622 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_21 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (679051913 : ZMod w7.p) ≠ 0 ∧ w7.numv (679051913 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (679051913 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_22 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (279752495 : ZMod w7.p) ≠ 0 ∧ w7.numv (279752495 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (279752495 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_23 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (559504990 : ZMod w7.p) ≠ 0 ∧ w7.numv (559504990 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (559504990 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_24 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (40658649 : ZMod w7.p) ≠ 0 ∧ w7.numv (40658649 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (40658649 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_25 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (81317298 : ZMod w7.p) ≠ 0 ∧ w7.numv (81317298 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (81317298 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_26 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (162634596 : ZMod w7.p) ≠ 0 ∧ w7.numv (162634596 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (162634596 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_27 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (325269192 : ZMod w7.p) ≠ 0 ∧ w7.numv (325269192 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (325269192 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_28 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (650538384 : ZMod w7.p) ≠ 0 ∧ w7.numv (650538384 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (650538384 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_29 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (222725437 : ZMod w7.p) ≠ 0 ∧ w7.numv (222725437 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (222725437 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_30 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (445450874 : ZMod w7.p) ≠ 0 ∧ w7.numv (445450874 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (445450874 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_31 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (890901748 : ZMod w7.p) ≠ 0 ∧ w7.numv (890901748 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (890901748 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_32 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (703452165 : ZMod w7.p) ≠ 0 ∧ w7.numv (703452165 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (703452165 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_33 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (328552999 : ZMod w7.p) ≠ 0 ∧ w7.numv (328552999 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (328552999 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_34 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (657105998 : ZMod w7.p) ≠ 0 ∧ w7.numv (657105998 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (657105998 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_35 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (235860665 : ZMod w7.p) ≠ 0 ∧ w7.numv (235860665 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (235860665 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_36 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (471721330 : ZMod w7.p) ≠ 0 ∧ w7.numv (471721330 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (471721330 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_37 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (943442660 : ZMod w7.p) ≠ 0 ∧ w7.numv (943442660 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (943442660 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_38 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (808533989 : ZMod w7.p) ≠ 0 ∧ w7.numv (808533989 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (808533989 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_39 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (538716647 : ZMod w7.p) ≠ 0 ∧ w7.numv (538716647 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (538716647 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_40 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1077433294 : ZMod w7.p) ≠ 0 ∧ w7.numv (1077433294 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1077433294 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_41 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1076515257 : ZMod w7.p) ≠ 0 ∧ w7.numv (1076515257 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1076515257 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_42 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1074679183 : ZMod w7.p) ≠ 0 ∧ w7.numv (1074679183 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1074679183 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_43 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1071007035 : ZMod w7.p) ≠ 0 ∧ w7.numv (1071007035 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1071007035 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_44 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1063662739 : ZMod w7.p) ≠ 0 ∧ w7.numv (1063662739 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1063662739 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_45 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1048974147 : ZMod w7.p) ≠ 0 ∧ w7.numv (1048974147 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1048974147 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_46 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1019596963 : ZMod w7.p) ≠ 0 ∧ w7.numv (1019596963 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1019596963 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_47 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (960842595 : ZMod w7.p) ≠ 0 ∧ w7.numv (960842595 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (960842595 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_48 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (843333859 : ZMod w7.p) ≠ 0 ∧ w7.numv (843333859 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (843333859 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_49 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (608316387 : ZMod w7.p) ≠ 0 ∧ w7.numv (608316387 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (608316387 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_50 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (138281443 : ZMod w7.p) ≠ 0 ∧ w7.numv (138281443 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (138281443 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_51 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (276562886 : ZMod w7.p) ≠ 0 ∧ w7.numv (276562886 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (276562886 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_52 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (553125772 : ZMod w7.p) ≠ 0 ∧ w7.numv (553125772 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (553125772 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_53 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (27900213 : ZMod w7.p) ≠ 0 ∧ w7.numv (27900213 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (27900213 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_54 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (55800426 : ZMod w7.p) ≠ 0 ∧ w7.numv (55800426 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (55800426 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_55 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (111600852 : ZMod w7.p) ≠ 0 ∧ w7.numv (111600852 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (111600852 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_56 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (223201704 : ZMod w7.p) ≠ 0 ∧ w7.numv (223201704 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (223201704 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_57 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (446403408 : ZMod w7.p) ≠ 0 ∧ w7.numv (446403408 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (446403408 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_58 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (892806816 : ZMod w7.p) ≠ 0 ∧ w7.numv (892806816 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (892806816 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_59 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (707262301 : ZMod w7.p) ≠ 0 ∧ w7.numv (707262301 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (707262301 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_60 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (336173271 : ZMod w7.p) ≠ 0 ∧ w7.numv (336173271 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (336173271 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_61 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (672346542 : ZMod w7.p) ≠ 0 ∧ w7.numv (672346542 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (672346542 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_62 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (266341753 : ZMod w7.p) ≠ 0 ∧ w7.numv (266341753 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (266341753 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_63 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (532683506 : ZMod w7.p) ≠ 0 ∧ w7.numv (532683506 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (532683506 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_64 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1065367012 : ZMod w7.p) ≠ 0 ∧ w7.numv (1065367012 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1065367012 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_65 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1052382693 : ZMod w7.p) ≠ 0 ∧ w7.numv (1052382693 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1052382693 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_66 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1026414055 : ZMod w7.p) ≠ 0 ∧ w7.numv (1026414055 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (1026414055 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_67 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (974476779 : ZMod w7.p) ≠ 0 ∧ w7.numv (974476779 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (974476779 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_68 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (870602227 : ZMod w7.p) ≠ 0 ∧ w7.numv (870602227 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (870602227 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_69 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (662853123 : ZMod w7.p) ≠ 0 ∧ w7.numv (662853123 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (662853123 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_70 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (247354915 : ZMod w7.p) ≠ 0 ∧ w7.numv (247354915 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (247354915 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_71 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (494709830 : ZMod w7.p) ≠ 0 ∧ w7.numv (494709830 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (494709830 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_72 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (989419660 : ZMod w7.p) ≠ 0 ∧ w7.numv (989419660 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (989419660 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_73 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (900487989 : ZMod w7.p) ≠ 0 ∧ w7.numv (900487989 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (900487989 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_74 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (722624647 : ZMod w7.p) ≠ 0 ∧ w7.numv (722624647 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (722624647 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_75 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (366897963 : ZMod w7.p) ≠ 0 ∧ w7.numv (366897963 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (366897963 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_76 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (733795926 : ZMod w7.p) ≠ 0 ∧ w7.numv (733795926 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (733795926 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_77 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (389240521 : ZMod w7.p) ≠ 0 ∧ w7.numv (389240521 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (389240521 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_78 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (778481042 : ZMod w7.p) ≠ 0 ∧ w7.numv (778481042 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (778481042 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_79 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (478610753 : ZMod w7.p) ≠ 0 ∧ w7.numv (478610753 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (478610753 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_80 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (957221506 : ZMod w7.p) ≠ 0 ∧ w7.numv (957221506 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (957221506 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_7_81 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (836091681 : ZMod w7.p) ≠ 0 ∧ w7.numv (836091681 : ZMod w7.p) ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) (836091681 : ZMod w7.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_list_7 : ptsL ((c.g : ℤ) : ZMod w7.p) ((w7.x0 : ℕ) : ZMod w7.p) (w7.d + 1) = ([663223682, 248096033, 496192066, 992384132, 906416933, 734482535, 390613739, 781227478, 484103625, 968207250, 858063169, 637775007, 197198683, 394397366, 788794732, 499238133, 998476266, 918601201, 758851071, 439350811, 878701622, 679051913, 279752495, 559504990, 40658649, 81317298, 162634596, 325269192, 650538384, 222725437, 445450874, 890901748, 703452165, 328552999, 657105998, 235860665, 471721330, 943442660, 808533989, 538716647, 1077433294, 1076515257, 1074679183, 1071007035, 1063662739, 1048974147, 1019596963, 960842595, 843333859, 608316387, 138281443, 276562886, 553125772, 27900213, 55800426, 111600852, 223201704, 446403408, 892806816, 707262301, 336173271, 672346542, 266341753, 532683506, 1065367012, 1052382693, 1026414055, 974476779, 870602227, 662853123, 247354915, 494709830, 989419660, 900487989, 722624647, 366897963, 733795926, 389240521, 778481042, 478610753, 957221506, 836091681] : List (ZMod w7.p)) := by decide +kernel
theorem side_7_8 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w7.p) ((w7.x0 : ℕ) : ZMod w7.p) (w7.d + 1), JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) y ≠ 0 ∧ w7.numv y ≠ 0 ∧ DvOf w7.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0 := by
  rw [point_list_7]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨point_7_0, point_7_1, point_7_2, point_7_3, point_7_4, point_7_5, point_7_6, point_7_7, point_7_8, point_7_9, point_7_10, point_7_11, point_7_12, point_7_13, point_7_14, point_7_15, point_7_16, point_7_17, point_7_18, point_7_19, point_7_20, point_7_21, point_7_22, point_7_23, point_7_24, point_7_25, point_7_26, point_7_27, point_7_28, point_7_29, point_7_30, point_7_31, point_7_32, point_7_33, point_7_34, point_7_35, point_7_36, point_7_37, point_7_38, point_7_39, point_7_40, point_7_41, point_7_42, point_7_43, point_7_44, point_7_45, point_7_46, point_7_47, point_7_48, point_7_49, point_7_50, point_7_51, point_7_52, point_7_53, point_7_54, point_7_55, point_7_56, point_7_57, point_7_58, point_7_59, point_7_60, point_7_61, point_7_62, point_7_63, point_7_64, point_7_65, point_7_66, point_7_67, point_7_68, point_7_69, point_7_70, point_7_71, point_7_72, point_7_73, point_7_74, point_7_75, point_7_76, point_7_77, point_7_78, point_7_79, point_7_80, point_7_81⟩
theorem side_check_7 : WitSideCheck c sourceRows w7 := by
  unfold WitSideCheck
  exact ⟨side_7_0, side_7_1, side_7_2, side_7_3, side_7_4, side_7_5, side_7_6, side_7_7, side_7_8⟩
#print axioms side_check_7
end JonesRec.Ore.Sys.K811Q2Order1Class7

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
