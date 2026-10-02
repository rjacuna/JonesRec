import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 200, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L200
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(76,(-7))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(75,(-7)),(74,(24)),(73,(26)),(72,(26))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(73,(25)),(72,(2)),(71,(-67)),(70,(-131)),(69,(-100)),(68,(-34)),(67,(7))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(71,(-27)),(70,(-110)),(69,(-56)),(68,(123)),(67,(344)),(66,(274)),(65,(103)),(64,(-16)),(63,(-26))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(69,(-4)),(68,(120)),(67,(327)),(66,(405)),(65,(-38)),(64,(-434)),(63,(-462)),(62,(-92)),(61,(131)),(60,(131)),(59,(34))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(67,(29)),(66,(39)),(65,(-149)),(64,(-686)),(63,(-1056)),(62,(-622)),(61,(111)),(60,(220)),(59,(-238)),(58,(-595)),(57,(-416)),(56,(-158)),(55,(-5))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(65,(-21)),(64,(-119)),(63,(-277)),(62,(-210)),(61,(525)),(60,(1334)),(59,(1290)),(58,(421)),(57,(223)),(56,(824)),(55,(1178)),(54,(823)),(53,(235)),(52,(-8)),(51,(-31))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(63,(5)),(62,(52)),(61,(248)),(60,(737)),(59,(1100)),(58,(856)),(57,(-54)),(56,(-278)),(55,(330)),(54,(583)),(53,(-302)),(52,(-842)),(51,(-528)),(50,(119)),(49,(269)),(48,(144)),(47,(31))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(60,(4)),(59,(5)),(58,(-202)),(57,(-771)),(56,(-1638)),(55,(-2104)),(54,(-1967)),(53,(-1876)),(52,(-2569)),(51,(-2800)),(50,(-1965)),(49,(-908)),(48,(-923)),(47,(-1054)),(46,(-841)),(45,(-350)),(44,(-92)),(43,(-10))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(58,(-5)),(57,(-64)),(56,(-200)),(55,(-313)),(54,(-190)),(53,(307)),(52,(746)),(51,(968)),(50,(1202)),(49,(2033)),(48,(2749)),(47,(2422)),(46,(1668)),(45,(1483)),(44,(1453)),(43,(941)),(42,(373)),(41,(53)),(40,(4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(55,(17)),(54,(122)),(53,(387)),(52,(882)),(51,(1386)),(50,(1949)),(49,(2376)),(48,(2971)),(47,(3203)),(46,(2878)),(45,(1980)),(44,(1595)),(43,(1339)),(42,(854)),(41,(246)),(40,(148)),(39,(240)),(38,(202)),(37,(84)),(36,(10))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(52,(-17)),(51,(-79)),(50,(-276)),(49,(-626)),(48,(-1194)),(47,(-1865)),(46,(-2672)),(45,(-3521)),(44,(-4478)),(43,(-4841)),(42,(-4809)),(41,(-4462)),(40,(-4156)),(39,(-3263)),(38,(-2275)),(37,(-1437)),(36,(-979)),(35,(-515)),(34,(-195)),(33,(-35))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(49,(-4)),(48,(-40)),(47,(-140)),(46,(-318)),(45,(-490)),(44,(-723)),(43,(-1002)),(42,(-1160)),(41,(-962)),(40,(-472)),(39,(-139)),(38,(371)),(37,(935)),(36,(1283)),(35,(1071)),(34,(890)),(33,(638)),(32,(423)),(31,(162)),(30,(39))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(46,(19)),(45,(115)),(44,(408)),(43,(887)),(42,(1512)),(41,(2235)),(40,(3273)),(39,(4307)),(38,(4988)),(37,(5026)),(36,(5070)),(35,(4799)),(34,(3911)),(33,(2717)),(32,(1857)),(31,(1187)),(30,(579)),(29,(177)),(28,(25)),(27,(3))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(43,(-13)),(42,(-90)),(41,(-290)),(40,(-570)),(39,(-733)),(38,(-865)),(37,(-1153)),(36,(-1771)),(35,(-1965)),(34,(-1968)),(33,(-2153)),(32,(-2920)),(31,(-2978)),(30,(-2458)),(29,(-1957)),(28,(-1725)),(27,(-1172)),(26,(-593)),(25,(-186)),(24,(-40))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(40,(3)),(39,(26)),(38,(54)),(37,(-49)),(36,(-472)),(35,(-1152)),(34,(-1614)),(33,(-1804)),(32,(-2197)),(31,(-2937)),(30,(-2974)),(29,(-2023)),(28,(-1026)),(27,(-945)),(26,(-641)),(25,(41)),(24,(514)),(23,(407)),(22,(174)),(21,(32))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(36,(4)),(35,(50)),(34,(279)),(33,(799)),(32,(1456)),(31,(1734)),(30,(1719)),(29,(1975)),(28,(2862)),(27,(3291)),(26,(2605)),(25,(1818)),(24,(1856)),(23,(2015)),(22,(1301)),(21,(388)),(20,(-29)),(19,(-59)),(18,(-9))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(33,(-3)),(32,(-38)),(31,(-169)),(30,(-440)),(29,(-585)),(28,(-303)),(27,(331)),(26,(457)),(25,(-143)),(24,(-655)),(23,(-213)),(22,(272)),(21,(-104)),(20,(-977)),(19,(-1086)),(18,(-565)),(17,(-129)),(16,(-8))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(29,(9)),(28,(48)),(27,(94)),(26,(-34)),(25,(-548)),(24,(-1241)),(23,(-1439)),(22,(-934)),(21,(-549)),(20,(-851)),(19,(-1435)),(18,(-1147)),(17,(-297)),(16,(318)),(15,(277)),(14,(89)),(13,(9))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(25,(-7)),(24,(8)),(23,(127)),(22,(473)),(21,(845)),(20,(840)),(19,(362)),(18,(8)),(17,(315)),(16,(886)),(15,(998)),(14,(533)),(13,(72)),(12,(-66)),(11,(-24))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(21,(-4)),(20,(-55)),(19,(-175)),(18,(-290)),(17,(-158)),(16,(223)),(15,(501)),(14,(286)),(13,(-152)),(12,(-408)),(11,(-275)),(10,(-83)),(9,(10))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(17,(9)),(16,(37)),(15,(46)),(14,(-50)),(13,(-281)),(12,(-435)),(11,(-355)),(10,(-81)),(9,(78)),(8,(89)),(7,(18))]
def row21 : List (ℕ × ℤ) := row21chunk0
def row22chunk0 : List (ℕ × ℤ) := [(13,(-5)),(12,(-2)),(11,(37)),(10,(126)),(9,(201)),(8,(172)),(7,(65)),(6,(-10)),(5,(-18))]
def row22 : List (ℕ × ℤ) := row22chunk0
def row23chunk0 : List (ℕ × ℤ) := [(9,(1)),(8,(-9)),(7,(-30)),(6,(-56)),(5,(-46)),(4,(-21)),(3,(6))]
def row23 : List (ℕ × ℤ) := row23chunk0
def row24chunk0 : List (ℕ × ℤ) := [(4,(5)),(3,(7)),(2,(9))]
def row24 : List (ℕ × ℤ) := row24chunk0
def row25chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row25 : List (ℕ × ℤ) := row25chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(25,row0),(24,row1),(23,row2),(22,row3),(21,row4),(20,row5),(19,row6),(18,row7),(17,row8),(16,row9),(15,row10),(14,row11),(13,row12),(12,row13),(11,row14),(10,row15),(9,row16),(8,row17),(7,row18),(6,row19),(5,row20),(4,row21),(3,row22),(2,row23),(1,row24),(0,row25)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1548 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1548 negative
def packedPositive : ℕ := nestedPowerEval 166 1548 positive
def packedNegative : ℕ := nestedPowerEval 166 1548 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 76 25 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 76 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 76 25 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 25 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 76 25 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1547 symbolicPolynomial = nestedDenote 1548 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1547 groups

theorem signed_binding : nestedDenote 1548 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1548 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^166) :=
  nestedPowerEval_correct_of_check 166 1548 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^166) :=
  nestedPowerEval_correct_of_check 166 1548 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 136715 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 136714 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L200
