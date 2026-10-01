import JonesRec.Ore.Sys.H89OrderTwoClass
import JonesRec.Ore.Sys.Dec
import JonesRec.Ore.Sys.CertBridge

/-! # Exhaustive arithmetic of the saved H89 order-two edge/growth universe

The edge lists and orbit invariants here are exact certificate data. Their
identification with the source operator is deliberately a separate obligation.
Enumeration includes all Fuchs-compatible classes BEFORE a degree filter.
-/
namespace JonesRec.Ore.Sys.H89Q2.Coverage
open JonesRec.Ore.Sys JonesRec.Ore Polynomial

def edgesZero : List EdgeEntry := [
{ gamma := 1, factor := [(16 : ℚ), (1 : ℚ)], mult := 1 },
{ gamma := 1, factor := [(8 : ℚ), (1 : ℚ)], mult := 2 },
{ gamma := 1, factor := [(4 : ℚ), (1 : ℚ)], mult := 3 },
{ gamma := 0, factor := [(-103604438239302086886766719181679228836903029393741211775942378546651108309982908600756899581750709082106524539489509710009279539718248999926978264394856758549778096310801929855331041609180656101421848112228502301621548408934406638187492265675506615540529309732989288241310785638842354001011955901313409123768923228879366863097574789934415872/1847683108520240809460457376923649396782390688428847841826874583482103636248621213356958355514255684478235779902977185422654494467701606737288473743184979742065650484234389293954873357008211950373728108924679572358878284268907643007966161109781561231902033628270041955748448979346806125373759887394604458595686063031131949945718593339155 : ℚ), (-3461970727600879268700630318587455799510353803516867572665133499563124172392755851251546989462327606956252448238979760776987207856177209713973398849779440474580299483211726045672868853550534883327961263887798474310420568038478458165208656848109022081123224102911225435315200854424232846752592384966684006127037424016171680432080862700928/36229080559220408028636419155365674446713542910369565526017148695727522279384729673665850108122660479965407449077984027895186166033364837986048504768332936118934323220282143018723007000161018634778982527934893575664280083704071431528748257054540416311804580946471410897028411359741296575956076223423616835209530647669253920504286143905 : ℚ), (1 : ℚ)], mult := 1 },
{ gamma := -2, factor := [(-1/2 : ℚ), (1 : ℚ)], mult := 1 },
{ gamma := -2, factor := [(-1/4 : ℚ), (1 : ℚ)], mult := 2 }]

def edgesInfinity : List EdgeEntry := [
{ gamma := -1, factor := [(1/16 : ℚ), (1 : ℚ)], mult := 1 },
{ gamma := -1, factor := [(1/8 : ℚ), (1 : ℚ)], mult := 2 },
{ gamma := -1, factor := [(1/4 : ℚ), (1 : ℚ)], mult := 3 },
{ gamma := 0, factor := [(-16670570277447310822772727782803201304743388568590513839058636568947469760108282377230481792882757971820774725332114523930602673842995690349635401460248554157312224514249403132083359254350588149138980043252699032618609857364689547566310438189852026442536180266866987678429105918953537862797284506993078166667857183750863109119769913114593/2315486658257784457377051230076264203567545333254459019029543576541153442363648298090531191983639912630937581071564398376323937952669242790379162541759826215823438027125113818744744281005098637854389612494275948449107655035874122803623778505975586512915100455920776294837085282861410820359244115503120644299053996744769083656255093765733351424 : ℚ), (-13704245946987738009382648527426556055009121063848173358650824176495464066231698282955302473728933070688406650133066151604637402931088964464516894387979527523637938891383182794036223697209558288098025816813427196890265068571061095365528554897649711619949374962705766201713343862218749162623775008429206375423462174531590942076643437925809/9044869758819470536629106367485407045185723958025230543084154595863880634233001164416137468686093408714599926060798431157515382627614229649918603678749321155560304793457475854471657347676166554118709423805765423629326777483883292201655384788967134816074611155940532401707364386177386017028297326184065016793179674784254233032246460022395904 : ℚ), (1 : ℚ)], mult := 1 },
{ gamma := 2, factor := [(-2 : ℚ), (1 : ℚ)], mult := 1 },
{ gamma := 2, factor := [(-4 : ℚ), (1 : ℚ)], mult := 2 }]

def selected : List ℕ := [0, 0, 0, 1, 0, 0]
def growths : List (ℤ × ℤ) := [(0,-1), (0,0), (1,-1), (1,0)]
def growthShift (gv : ℤ × ℤ) : ℤ := 10*gv.1 + 10*gv.2
def rho0 : ℚ := 80613931344425065269107327605832433950449225789430037203868373736349293121864351709340029226462121600267561310678076547296243098368937212667729978842529127628838511190385593782419278393908034380713567195734742615848878748676294874764550765273591357400985417440051708843327205389219097052227972104017488438979383152591556147092416561765694956360414804399171305472/1580878269032319441021220690638415967359970541286334408202245766397874577483870065319166558559428544343666451103050380096577141414157852171737339239423473488613557377789336087880417505022898194906949586673408543420738958876562601290702701807792764519356221156814411746846172876569249786392394346638693376522352954542226667222558209074927
def rho1 : ℚ := 10183618018858508883815977957472385372342367982925130478493830470708353877063362948653968094041733930793138410004190952022248257749655135938316581434088128392811626533667967745829220821811131042650881019601948862247218481932624961755394005986419593878926374996720049923335510976361132824436208074103142147283851017991038641536515823162611947338296350212096/1847683108520240809460457376923649396782390688428847841826874583482103636248621213356958355514255684478235779902977185422654494467701606737288473743184979742065650484234389293954873357008211950373728108924679572358878284268907643007966161109781561231902033628270041955748448979346806125373759887394604458595686063031131949945718593339155
def rho (gv : ℤ × ℤ) : ℚ := rho0 ^ gv.1 * rho1 ^ gv.2

theorem growths_complete {a b : ℤ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 0) :
    (a,b) ∈ growths := by
  simp only [growths, List.mem_cons, Prod.mk.injEq]
  omega

/-- Both edge multiplicity enumerations contain exactly fourteen choices. -/
theorem choice_counts : (choices edgesZero 2).length = 14 ∧
    (choices edgesInfinity 2).length = 14 := by decide +kernel

/-- Exhaust all 56 raw zero-edge/growth classes and their infinity choices. -/
theorem fuchs_cases : ∀ z ∈ choices edgesZero 2, ∀ i ∈ choices edgesInfinity 2,
    ∀ gv ∈ growths,
    gammaOf edgesInfinity i = gammaOf edgesZero z + growthShift gv →
    z = selected ∧ i = selected ∧ (gv = (0,0) ∨ gv = (1,-1)) := by decide +kernel

theorem selected_phi_zero : phiOf 2 false edgesZero selected = H89Q2.phiZero := by
  norm_num [phiOf, rootProdOf, EdgeEntry.rootProd, EdgeEntry.deg, edgesZero,
    selected, slopes, sortSlopes, tauList, H89Q2.phiZero, H89Q2.atZero]
  rfl

theorem selected_phi_infinity : phiOf 2 true edgesInfinity selected = H89Q2.phiInfinity := by
  norm_num [phiOf, rootProdOf, EdgeEntry.rootProd, EdgeEntry.deg, edgesInfinity,
    selected, slopes, sortSlopes, tauList, H89Q2.phiInfinity, H89Q2.atInfinity]
  rfl

theorem rho_signed : rho (1,-1) = H89Q2.growthRho := by
  norm_num [rho, rho0, rho1, H89Q2.growthRho]

/-- A power of two has one of two rational square classes. -/
theorem two_zpow_square_class (t : ℤ) :
    IsSquare ((2 : ℚ)^t) ∨ IsSquare (2 * (2 : ℚ)^t) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' t
  · left
    refine ⟨(2 : ℚ)^k, ?_⟩
    rw [mul_comm (2 : ℤ) k, zpow_mul]
    norm_num [zpow_two]
  · right
    refine ⟨(2 : ℚ)^k * 2, ?_⟩
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm (2 : ℤ) k, zpow_mul]
    norm_num [zpow_two]
    ring

theorem zero_growth_not_qpower (t : ℤ) :
    H89Q2.phiInfinity ≠ H89Q2.phiZero * (2 : ℚ)^t := by
  have hs : ¬ IsSquare (H89Q2.phiInfinity / H89Q2.phiZero) := by
    norm_num [H89Q2.phiInfinity, H89Q2.phiZero, H89Q2.atInfinity, H89Q2.atZero]
  have hs2 : ¬ IsSquare (2 * (H89Q2.phiInfinity / H89Q2.phiZero)) := by
    norm_num [H89Q2.phiInfinity, H89Q2.phiZero, H89Q2.atInfinity, H89Q2.atZero]
  have hn : H89Q2.phiZero ≠ 0 := by
    norm_num [H89Q2.phiZero, H89Q2.atZero]
  intro h
  have he : H89Q2.phiInfinity / H89Q2.phiZero = (2 : ℚ)^t := by rw [h]; field_simp
  rw [he] at hs hs2
  exact (two_zpow_square_class t).elim hs hs2

/-- The signed growth class with exponent -56 is the entire compatible universe. -/
theorem compatible_cases {z i : List ℕ} {gv : ℤ × ℤ} {t : ℤ}
    (hz : z ∈ choices edgesZero 2) (hi : i ∈ choices edgesInfinity 2)
    (hgv : gv ∈ growths)
    (hF : gammaOf edgesInfinity i = gammaOf edgesZero z + growthShift gv)
    (hQ : phiOf 2 true edgesInfinity i = phiOf 2 false edgesZero z * rho gv * (2 : ℚ)^t) :
    z = selected ∧ i = selected ∧ gv = (1,-1) ∧ t = -56 := by
  obtain ⟨rfl, rfl, hzero | hsigned⟩ := fuchs_cases z hz i hi gv hgv hF
  · subst gv
    rw [selected_phi_zero, selected_phi_infinity] at hQ
    simp only [rho, zpow_zero, mul_one] at hQ
    exact (zero_growth_not_qpower t hQ).elim
  · subst gv
    rw [selected_phi_zero, selected_phi_infinity, rho_signed] at hQ
    exact ⟨rfl, rfl, rfl, H89Q2.orderTwo_exponent hQ⟩


/-- The existing choice enumerator covers every allowed multiplicity vector,
including the degree-two irreducible factors rather than splitting their roots. -/
theorem zero_multiplicities_covered (z : Fin edgesZero.length → ℕ)
    (hm : ∀ i, z i ≤ (edgesZero.get i).mult)
    (hd : ∑ i, z i * (edgesZero.get i).deg = 2) : List.ofFn z ∈ choices edgesZero 2 :=
  (ofFn_mem_choices_iff edgesZero z 2).2 ⟨hm, hd⟩

theorem infinity_multiplicities_covered (z : Fin edgesInfinity.length → ℕ)
    (hm : ∀ i, z i ≤ (edgesInfinity.get i).mult)
    (hd : ∑ i, z i * (edgesInfinity.get i).deg = 2) : List.ofFn z ∈ choices edgesInfinity 2 :=
  (ofFn_mem_choices_iff edgesInfinity z 2).2 ⟨hm, hd⟩

def zeroChoices : Set (List ℕ) := {z | z ∈ choices edgesZero 2}
def infinityChoices : Set (List ℕ) := {i | i ∈ choices edgesInfinity 2}
def growthChoices : Set (ℤ × ℤ) := {gv | gv ∈ growths}

/-- Conservative endpoint bounds for order two inside order eleven. -/
def mu (z : List ℕ) : ℤ := 9 * ((slopes edgesZero z).map (fun s => max (-s) 0)).sum
def delta (i : List ℕ) : ℤ := 9 * ((slopes edgesInfinity i).map (fun s => max s 0)).sum

theorem selected_bounds : mu selected = 0 ∧ delta selected = 0 := by decide +kernel

/-- Full raw-class degree certificate. Incompatible classes are handled
vacuously; the sole compatible class has degree exactly -56. -/
theorem all_classDegOK {gv : ℤ × ℤ} (hgv : gv ∈ growthChoices)
    {z : List ℕ} (hz : z ∈ zeroChoices) :
    ClassDegOK infinityChoices (gammaOf edgesInfinity) (phiOf 2 true edgesInfinity) delta
      (2 : ℚ) (gammaOf edgesZero z) (phiOf 2 false edgesZero z) (mu z)
      0 (growthShift gv) (rho gv) (-56) := by
  intro i hi t hF hQ
  obtain ⟨rfl, rfl, rfl, rfl⟩ := compatible_cases hz hi hgv hF hQ
  rw [selected_bounds.1, selected_bounds.2]
  norm_num

/-- All order-two classes are excluded, conditional only on the actual source
normal form, complete edge membership/bounds, and orbit-divisor invariants.
No prior selected-class assumption and no nonnegative-degree filtering occurs. -/
theorem no_orderTwo_factor_of_source_data {P Y G : Dg (2 : ℚ)}
    (hP : ExactOrd P 11) (htc : P.coeff 0 ≠ 0)
    (hG : ExactOrd G 2) (hfac : P = Y * G)
    (Om : (ℤ × ℤ) → QRat ℚ (2 : ℚ))
    (hOm : ∀ gv ∈ growthChoices, OmOK (Om gv) (growthShift gv) (rho gv))
    (hS7 : FinOrbitNF growthChoices Om (fun _ => (1 : ℚ[X]))
      (JonesRec.Ore.DCurv.comp G 2).det (JonesRec.Ore.DCurv.pl G 2 11))
    (hS0 : EdgeAt0 zeroChoices (gammaOf edgesZero) (phiOf 2 false edgesZero) mu
      (JonesRec.Ore.DCurv.comp G 2).det (JonesRec.Ore.DCurv.pl G 2 11))
    (hSI : EdgeAtInf infinityChoices (gammaOf edgesInfinity) (phiOf 2 true edgesInfinity) delta
      (JonesRec.Ore.DCurv.comp G 2).det (JonesRec.Ore.DCurv.pl G 2 11)) : False := by
  obtain ⟨gv, hgv, z, hz, hsol⟩ := exists_class_solution (by norm_num : (2 : ℚ) ≠ 0)
    hP htc (by norm_num : 2 ≤ 11) hG hfac hOm (fun _ _ => by simp)
    (dcl := fun _ _ => (-56 : ℤ))
    (fun _ hgv _ hz => by simpa using all_classDegOK hgv hz) hS7 hS0 hSI
  exact not_hasPolySol_of_neg (by norm_num) hsol

end JonesRec.Ore.Sys.H89Q2.Coverage
