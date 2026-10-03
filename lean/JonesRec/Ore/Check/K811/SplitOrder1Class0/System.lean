import JonesRec.Ore.Native.WitFast
import JonesRec.Ore.Sys.SystemPacked
import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Sys.Dec
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-! Untrusted specialized class data; no source binding or minimality claim. -/
namespace JonesRec.Ore.Sys.K811Q2Order1Class0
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
theorem point_0_0 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (131027520 : ZMod w0.p) ≠ 0 ∧ w0.numv (131027520 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (131027520 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_1 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (262055040 : ZMod w0.p) ≠ 0 ∧ w0.numv (262055040 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (262055040 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_2 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (524110080 : ZMod w0.p) ≠ 0 ∧ w0.numv (524110080 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (524110080 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_3 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1048220160 : ZMod w0.p) ≠ 0 ∧ w0.numv (1048220160 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1048220160 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_4 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (1018088989 : ZMod w0.p) ≠ 0 ∧ w0.numv (1018088989 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (1018088989 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_5 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (957826647 : ZMod w0.p) ≠ 0 ∧ w0.numv (957826647 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (957826647 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_6 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (837301963 : ZMod w0.p) ≠ 0 ∧ w0.numv (837301963 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (837301963 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_7 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (596252595 : ZMod w0.p) ≠ 0 ∧ w0.numv (596252595 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (596252595 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_8 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (114153859 : ZMod w0.p) ≠ 0 ∧ w0.numv (114153859 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (114153859 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_9 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (228307718 : ZMod w0.p) ≠ 0 ∧ w0.numv (228307718 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (228307718 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_10 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (456615436 : ZMod w0.p) ≠ 0 ∧ w0.numv (456615436 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (456615436 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_11 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (913230872 : ZMod w0.p) ≠ 0 ∧ w0.numv (913230872 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (913230872 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_12 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (748110413 : ZMod w0.p) ≠ 0 ∧ w0.numv (748110413 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (748110413 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_13 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (417869495 : ZMod w0.p) ≠ 0 ∧ w0.numv (417869495 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (417869495 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_14 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (835738990 : ZMod w0.p) ≠ 0 ∧ w0.numv (835738990 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (835738990 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_15 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (593126649 : ZMod w0.p) ≠ 0 ∧ w0.numv (593126649 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (593126649 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_16 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (107901967 : ZMod w0.p) ≠ 0 ∧ w0.numv (107901967 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (107901967 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_17 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (215803934 : ZMod w0.p) ≠ 0 ∧ w0.numv (215803934 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (215803934 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_18 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (431607868 : ZMod w0.p) ≠ 0 ∧ w0.numv (431607868 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (431607868 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_19 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (863215736 : ZMod w0.p) ≠ 0 ∧ w0.numv (863215736 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (863215736 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_20 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (648080141 : ZMod w0.p) ≠ 0 ∧ w0.numv (648080141 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (648080141 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_21 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (217808951 : ZMod w0.p) ≠ 0 ∧ w0.numv (217808951 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (217808951 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_22 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (435617902 : ZMod w0.p) ≠ 0 ∧ w0.numv (435617902 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (435617902 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_23 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (871235804 : ZMod w0.p) ≠ 0 ∧ w0.numv (871235804 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (871235804 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_24 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (664120277 : ZMod w0.p) ≠ 0 ∧ w0.numv (664120277 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (664120277 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_25 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (249889223 : ZMod w0.p) ≠ 0 ∧ w0.numv (249889223 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (249889223 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_26 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (499778446 : ZMod w0.p) ≠ 0 ∧ w0.numv (499778446 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (499778446 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_27 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (999556892 : ZMod w0.p) ≠ 0 ∧ w0.numv (999556892 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (999556892 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_28 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (920762453 : ZMod w0.p) ≠ 0 ∧ w0.numv (920762453 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (920762453 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_29 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (763173575 : ZMod w0.p) ≠ 0 ∧ w0.numv (763173575 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (763173575 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_30 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (447995819 : ZMod w0.p) ≠ 0 ∧ w0.numv (447995819 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (447995819 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_31 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (895991638 : ZMod w0.p) ≠ 0 ∧ w0.numv (895991638 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (895991638 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_32 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (713631945 : ZMod w0.p) ≠ 0 ∧ w0.numv (713631945 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (713631945 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_0_33 : JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) (348912559 : ZMod w0.p) ≠ 0 ∧ w0.numv (348912559 : ZMod w0.p) ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) (348912559 : ZMod w0.p) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem point_list_0 : ptsL ((c.g : ℤ) : ZMod w0.p) ((w0.x0 : ℕ) : ZMod w0.p) (w0.d + 1) = ([131027520, 262055040, 524110080, 1048220160, 1018088989, 957826647, 837301963, 596252595, 114153859, 228307718, 456615436, 913230872, 748110413, 417869495, 835738990, 593126649, 107901967, 215803934, 431607868, 863215736, 648080141, 217808951, 435617902, 871235804, 664120277, 249889223, 499778446, 999556892, 920762453, 763173575, 447995819, 895991638, 713631945, 348912559] : List (ZMod w0.p)) := by decide +kernel
theorem side_0_8 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod w0.p) ((w0.x0 : ℕ) : ZMod w0.p) (w0.d + 1), JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) y ≠ 0 ∧ w0.numv y ≠ 0 ∧ DvOf w0.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0 := by
  rw [point_list_0]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨point_0_0, point_0_1, point_0_2, point_0_3, point_0_4, point_0_5, point_0_6, point_0_7, point_0_8, point_0_9, point_0_10, point_0_11, point_0_12, point_0_13, point_0_14, point_0_15, point_0_16, point_0_17, point_0_18, point_0_19, point_0_20, point_0_21, point_0_22, point_0_23, point_0_24, point_0_25, point_0_26, point_0_27, point_0_28, point_0_29, point_0_30, point_0_31, point_0_32, point_0_33⟩
theorem side_check_0 : WitSideCheck c sourceRows w0 := by
  unfold WitSideCheck
  exact ⟨side_0_0, side_0_1, side_0_2, side_0_3, side_0_4, side_0_5, side_0_6, side_0_7, side_0_8⟩
#print axioms side_check_0
end JonesRec.Ore.Sys.K811Q2Order1Class0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
