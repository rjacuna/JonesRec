import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L168

/-! Actual scalar-target leaf 168, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L168
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(45,(6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(44,(-6)),(43,(-25)),(42,(-22))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(42,(31)),(41,(61)),(40,(93)),(39,(28)),(38,(-6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(40,(-64)),(39,(-122)),(38,(-161)),(37,(-105)),(36,(18)),(35,(22))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(38,(46)),(37,(190)),(36,(120)),(35,(75)),(34,(-68)),(33,(-119)),(32,(-28))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(36,(29)),(35,(-82)),(34,(-58)),(33,(222)),(32,(286)),(31,(292)),(30,(136)),(29,(3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(34,(-68)),(33,(-180)),(32,(-142)),(31,(-392)),(30,(-579)),(29,(-356)),(28,(-181)),(27,(14)),(26,(26))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(32,(41)),(31,(235)),(30,(358)),(29,(325)),(28,(415)),(27,(154)),(26,(-161)),(25,(-176)),(24,(-127)),(23,(-25))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(30,(-9)),(29,(-82)),(28,(-176)),(27,(-66)),(26,(186)),(25,(283)),(24,(581)),(23,(455)),(22,(229)),(21,(79)),(20,(8))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(27,(-10)),(26,(-105)),(25,(-290)),(24,(-610)),(23,(-699)),(22,(-572)),(21,(-447)),(20,(-109)),(19,(-16)),(18,(-5))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(25,(9)),(24,(120)),(23,(357)),(22,(473)),(21,(534)),(20,(226)),(19,(-3)),(18,(-105)),(17,(-203)),(16,(-73)),(15,(-8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(22,(-31)),(21,(-169)),(20,(-129)),(19,(82)),(18,(248)),(17,(446)),(16,(334)),(15,(204)),(14,(151)),(13,(30))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(19,(30)),(18,(-13)),(17,(-344)),(16,(-505)),(15,(-434)),(14,(-381)),(13,(-113)),(12,(-47)),(11,(-32))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(16,(10)),(15,(186)),(14,(375)),(13,(176)),(12,(42)),(11,(31)),(10,(-55)),(9,(-11))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(13,(-34)),(12,(-137)),(11,(-38)),(10,(219)),(9,(142)),(8,(65)),(7,(35))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(10,(21)),(9,(14)),(8,(-155)),(7,(-203)),(6,(-67)),(5,(-22))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(7,(-5)),(6,(34)),(5,(107)),(4,(57)),(3,(5))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(3,(-21)),(2,(-27))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(0,(5))]
def row18 : List (ℕ × ℤ) := row18chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(18,row0),(17,row1),(16,row2),(15,row3),(14,row4),(13,row5),(12,row6),(11,row7),(10,row8),(9,row9),(8,row10),(7,row11),(6,row12),(5,row13),(4,row14),(3,row15),(2,row16),(1,row17),(0,row18)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 45 18 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 45 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 45 18 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 18 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 45 18 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 9815 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 9814 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L168
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L168

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L169

/-! Actual scalar-target leaf 169, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L169
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(44,(6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(42,(-31)),(41,(-22))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(40,(64)),(39,(115)),(38,(28)),(37,(-6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(38,(-46)),(37,(-226)),(36,(-139)),(35,(24)),(34,(22))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(36,(-29)),(35,(114)),(34,(210)),(33,(-64)),(32,(-141)),(31,(-28))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(34,(68)),(33,(171)),(32,(59)),(31,(191)),(30,(383)),(29,(164)),(28,(3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(32,(-41)),(31,(-235)),(30,(-359)),(29,(-341)),(28,(-456)),(27,(-314)),(26,(11)),(25,(26))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(30,(9)),(29,(82)),(28,(185)),(27,(155)),(26,(32)),(25,(28)),(24,(-164)),(23,(-153)),(22,(-25))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(27,(10)),(26,(105)),(25,(259)),(24,(471)),(23,(567)),(22,(452)),(21,(331)),(20,(104)),(19,(8))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(25,(-9)),(24,(-120)),(23,(-357)),(22,(-443)),(21,(-537)),(20,(-418)),(19,(-209)),(18,(-87)),(17,(-13))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(22,(31)),(21,(169)),(20,(129)),(19,(-72)),(18,(-96)),(17,(-187)),(16,(-208)),(15,(-68)),(14,(-8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(19,(-30)),(18,(13)),(17,(344)),(16,(471)),(15,(318)),(14,(352)),(13,(216)),(12,(38))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(16,(-10)),(15,(-186)),(14,(-375)),(13,(-155)),(12,(-33)),(11,(-152)),(10,(-62))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(13,(34)),(12,(137)),(11,(38)),(10,(-224)),(9,(-108)),(8,(21))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(10,(-21)),(9,(-14)),(8,(155)),(7,(203)),(6,(46))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(-34)),(5,(-107)),(4,(-57))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(3,(21)),(2,(27))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(0,(-5))]
def row17 : List (ℕ × ℤ) := row17chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(17,row0),(16,row1),(15,row2),(14,row3),(13,row4),(12,row5),(11,row6),(10,row7),(9,row8),(8,row9),(7,row10),(6,row11),(5,row12),(4,row13),(3,row14),(2,row15),(1,row16),(0,row17)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 44 17 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 44 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 44 17 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 17 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 44 17 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 7225 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 7225 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L169
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L169

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L170

/-! Actual scalar-target leaf 170, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L170
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(48,(6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(47,(-4)),(46,(-20)),(45,(-22))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(46,(-5)),(45,(6)),(44,(42)),(43,(75)),(42,(28)),(41,(-6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(45,(5)),(44,(23)),(43,(43)),(42,(-26)),(41,(-108)),(40,(-85)),(39,(13)),(38,(22))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(43,(-12)),(42,(-57)),(41,(-137)),(40,(-154)),(39,(-1)),(38,(50)),(37,(-53)),(36,(-101)),(35,(-28))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(42,(-5)),(41,(-2)),(40,(45)),(39,(153)),(38,(293)),(37,(260)),(36,(112)),(35,(164)),(34,(218)),(33,(114)),(32,(3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(40,(17)),(39,(49)),(38,(72)),(37,(44)),(36,(-28)),(35,(-120)),(34,(-46)),(33,(-42)),(32,(-156)),(31,(-114)),(30,(15)),(29,(26))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(38,(-17)),(37,(-83)),(36,(-175)),(35,(-284)),(34,(-380)),(33,(-452)),(32,(-474)),(31,(-486)),(30,(-309)),(29,(-168)),(28,(-150)),(27,(-106)),(26,(-25))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(36,(-4)),(35,(34)),(34,(101)),(33,(185)),(32,(281)),(31,(401)),(30,(506)),(29,(533)),(28,(491)),(27,(338)),(26,(257)),(25,(158)),(24,(60)),(23,(8))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(34,(19)),(33,(57)),(32,(82)),(31,(155)),(30,(259)),(29,(366)),(28,(387)),(27,(376)),(26,(324)),(25,(206)),(24,(101)),(23,(16)),(22,(13)),(21,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(32,(-13)),(31,(-75)),(30,(-155)),(29,(-260)),(28,(-443)),(27,(-642)),(26,(-788)),(25,(-802)),(24,(-825)),(23,(-706)),(22,(-489)),(21,(-303)),(20,(-173)),(19,(-66)),(18,(-8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(30,(3)),(29,(26)),(28,(63)),(27,(64)),(26,(71)),(25,(104)),(24,(86)),(23,(21)),(22,(11)),(21,(133)),(20,(116)),(19,(97)),(18,(132)),(17,(100)),(16,(24))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(27,(4)),(26,(35)),(25,(114)),(24,(250)),(23,(357)),(22,(484)),(21,(628)),(20,(710)),(19,(568)),(18,(381)),(17,(344)),(16,(178)),(15,(3)),(14,(-20))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(25,(-3)),(24,(-38)),(23,(-120)),(22,(-205)),(21,(-266)),(20,(-276)),(19,(-343)),(18,(-398)),(17,(-349)),(16,(-201)),(15,(-220)),(14,(-266)),(13,(-120)),(12,(-10))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(22,(9)),(21,(48)),(20,(50)),(19,(-15)),(18,(-108)),(17,(-153)),(16,(-124)),(15,(-135)),(14,(-190)),(13,(-169)),(12,(20)),(11,(86)),(10,(25))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(19,(-7)),(18,(8)),(17,(109)),(16,(211)),(15,(241)),(14,(207)),(13,(181)),(12,(222)),(11,(234)),(10,(138)),(9,(5)),(8,(-14))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(16,(-4)),(15,(-55)),(14,(-123)),(13,(-100)),(12,(-38)),(11,(-4)),(10,(-37)),(9,(-85)),(8,(-85)),(7,(-32)),(6,(3))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(13,(9)),(12,(37)),(11,(15)),(10,(-63)),(9,(-87)),(8,(-65)),(7,(-14)),(6,(12)),(5,(12))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(10,(-5)),(9,(-2)),(8,(44)),(7,(74)),(6,(55)),(5,(26)),(4,(4))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(7,(1)),(6,(-9)),(5,(-30)),(4,(-25)),(3,(-10)),(2,(-2))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(3,(5)),(2,(7)),(1,(2))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row21 : List (ℕ × ℤ) := row21chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(21,row0),(20,row1),(19,row2),(18,row3),(17,row4),(16,row5),(15,row6),(14,row7),(13,row8),(12,row9),(11,row10),(10,row11),(9,row12),(8,row13),(7,row14),(6,row15),(5,row16),(4,row17),(3,row18),(2,row19),(1,row20),(0,row21)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 48 21 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 48 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 48 21 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 21 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 48 21 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 14820 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 14819 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L170
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L170

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L171

/-! Actual scalar-target leaf 171, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L171
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(50,(6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(49,(-10)),(48,(-27)),(47,(-22))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(48,(5)),(47,(33)),(46,(87)),(45,(100)),(44,(28)),(43,(-6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(46,(-2)),(45,(-41)),(44,(-159)),(43,(-222)),(42,(-111)),(41,(20)),(40,(22))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(45,(-10)),(44,(-41)),(43,(-52)),(42,(59)),(41,(218)),(40,(133)),(39,(-89)),(38,(-126)),(37,(-28))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(43,(29)),(42,(117)),(41,(261)),(40,(327)),(39,(178)),(38,(136)),(37,(334)),(36,(362)),(35,(146)),(34,(3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(42,(5)),(41,(-15)),(40,(-118)),(39,(-325)),(38,(-563)),(37,(-622)),(36,(-487)),(35,(-539)),(34,(-538)),(33,(-249)),(32,(11)),(31,(26))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(40,(-17)),(39,(-53)),(38,(-54)),(37,(-6)),(36,(86)),(35,(147)),(34,(43)),(33,(-32)),(32,(53)),(31,(-48)),(30,(-193)),(29,(-136)),(28,(-25))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(38,(17)),(37,(102)),(36,(238)),(35,(417)),(34,(645)),(33,(890)),(32,(1093)),(31,(1182)),(30,(1003)),(29,(730)),(28,(553)),(27,(306)),(26,(89)),(25,(8))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(36,(4)),(35,(-47)),(34,(-176)),(33,(-346)),(32,(-558)),(31,(-807)),(30,(-1019)),(29,(-1059)),(28,(-927)),(27,(-666)),(26,(-445)),(25,(-239)),(24,(-64)),(23,(-8))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(34,(-19)),(33,(-54)),(32,(-56)),(31,(-98)),(30,(-233)),(29,(-410)),(28,(-552)),(27,(-666)),(26,(-769)),(25,(-686)),(24,(-498)),(23,(-302)),(22,(-188)),(21,(-68)),(20,(-8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(32,(13)),(31,(75)),(30,(159)),(29,(295)),(28,(579)),(27,(967)),(26,(1275)),(25,(1424)),(24,(1511)),(23,(1405)),(22,(1018)),(21,(657)),(20,(403)),(19,(185)),(18,(33))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(30,(-3)),(29,(-26)),(28,(-66)),(27,(-102)),(26,(-191)),(25,(-332)),(24,(-359)),(23,(-239)),(22,(-161)),(21,(-243)),(20,(-179)),(19,(-53)),(18,(-119)),(17,(-138)),(16,(-47))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-35)),(25,(-105)),(24,(-202)),(23,(-307)),(22,(-505)),(21,(-817)),(20,(-1023)),(19,(-895)),(18,(-672)),(17,(-630)),(16,(-419)),(15,(-97)),(14,(12))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(25,(3)),(24,(38)),(23,(120)),(22,(198)),(21,(274)),(20,(385)),(19,(579)),(18,(707)),(17,(607)),(16,(382)),(15,(372)),(14,(437)),(13,(231)),(12,(37))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(22,(-9)),(21,(-48)),(20,(-50)),(19,(11)),(18,(53)),(17,(30)),(16,(8)),(15,(93)),(14,(237)),(13,(215)),(12,(-20)),(11,(-124)),(10,(-42))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(19,(7)),(18,(-8)),(17,(-109)),(16,(-202)),(15,(-204)),(14,(-192)),(13,(-240)),(12,(-334)),(11,(-344)),(10,(-196)),(9,(-17)),(8,(18))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(16,(4)),(15,(55)),(14,(123)),(13,(95)),(12,(36)),(11,(48)),(10,(111)),(9,(156)),(8,(123)),(7,(44)),(6,(-3))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(13,(-9)),(12,(-37)),(11,(-15)),(10,(64)),(9,(78)),(8,(35)),(7,(-11)),(6,(-26)),(5,(-14))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(10,(5)),(9,(2)),(8,(-44)),(7,(-74)),(6,(-50)),(5,(-19)),(4,(-2))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(7,(-1)),(6,(9)),(5,(30)),(4,(25)),(3,(9)),(2,(2))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(3,(-5)),(2,(-7)),(1,(-2))]
def row21 : List (ℕ × ℤ) := row21chunk0
def row22chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row22 : List (ℕ × ℤ) := row22chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(22,row0),(21,row1),(20,row2),(19,row3),(18,row4),(17,row5),(16,row6),(15,row7),(14,row8),(13,row9),(12,row10),(11,row11),(10,row12),(9,row13),(8,row14),(7,row15),(6,row16),(5,row17),(4,row18),(3,row19),(2,row20),(1,row21),(0,row22)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 50 22 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 50 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 50 22 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 22 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 50 22 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 26360 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 26361 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L171
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L171

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L172

/-! Actual scalar-target leaf 172, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L172
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(52,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(51,(-9)),(50,(-4)),(49,(-4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(50,(19)),(49,(43)),(48,(44)),(47,(18)),(46,(6)),(45,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(49,(-16)),(48,(-69)),(47,(-154)),(46,(-180)),(45,(-87)),(44,(-19)),(43,(1)),(42,(4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(48,(5)),(47,(26)),(46,(110)),(45,(301)),(44,(380)),(43,(228)),(42,(17)),(41,(-38)),(40,(-23)),(39,(-6))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(46,(15)),(45,(64)),(44,(44)),(43,(-114)),(42,(-309)),(41,(-160)),(40,(158)),(39,(247)),(38,(117)),(37,(34)),(36,(2))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(45,(-10)),(44,(-92)),(43,(-289)),(42,(-572)),(41,(-672)),(40,(-514)),(39,(-497)),(38,(-731)),(37,(-707)),(36,(-360)),(35,(-75)),(34,(-4)),(33,(5))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(43,(18)),(42,(119)),(41,(423)),(40,(929)),(39,(1325)),(38,(1346)),(37,(1113)),(36,(1068)),(35,(912)),(34,(419)),(33,(-2)),(32,(-71)),(31,(-29)),(30,(-6))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(42,(5)),(41,(30)),(40,(52)),(39,(-33)),(38,(-210)),(37,(-405)),(36,(-250)),(35,(144)),(34,(361)),(33,(305)),(32,(414)),(31,(498)),(30,(339)),(29,(111)),(28,(22)),(27,(2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(40,(-17)),(39,(-109)),(38,(-330)),(37,(-702)),(36,(-1148)),(35,(-1703)),(34,(-2305)),(33,(-2868)),(32,(-2916)),(31,(-2387)),(30,(-1684)),(29,(-1151)),(28,(-609)),(27,(-205)),(26,(-31)),(25,(-2))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(38,(17)),(37,(102)),(36,(362)),(35,(814)),(34,(1401)),(33,(2019)),(32,(2531)),(31,(2762)),(30,(2515)),(29,(1784)),(28,(1029)),(27,(541)),(26,(230)),(25,(21)),(24,(-29)),(23,(-16)),(22,(-2))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(36,(4)),(35,(8)),(34,(-16)),(33,(-45)),(32,(27)),(31,(353)),(30,(843)),(29,(1418)),(28,(1902)),(27,(2225)),(26,(2075)),(25,(1533)),(24,(926)),(23,(515)),(22,(210)),(21,(56)),(20,(8))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(34,(-19)),(33,(-99)),(32,(-304)),(31,(-658)),(30,(-1299)),(29,(-2240)),(28,(-3338)),(27,(-4090)),(26,(-4362)),(25,(-4094)),(24,(-3376)),(23,(-2256)),(22,(-1319)),(21,(-708)),(20,(-322)),(19,(-82)),(18,(-11))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(32,(13)),(31,(87)),(30,(268)),(29,(556)),(28,(921)),(27,(1375)),(26,(1706)),(25,(1655)),(24,(1155)),(23,(668)),(22,(322)),(21,(44)),(20,(-162)),(19,(-34)),(18,(73)),(17,(38)),(16,(2))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(30,(-3)),(29,(-26)),(28,(-61)),(27,(-27)),(26,(174)),(25,(553)),(24,(1111)),(23,(1882)),(22,(2719)),(21,(3098)),(20,(2728)),(19,(2119)),(18,(1574)),(17,(937)),(16,(328)),(15,(58)),(14,(10))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-47)),(25,(-232)),(24,(-621)),(23,(-1150)),(22,(-1649)),(21,(-2132)),(20,(-2507)),(19,(-2528)),(18,(-1984)),(17,(-1314)),(16,(-983)),(15,(-782)),(14,(-387)),(13,(-95)),(12,(-10))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(25,(3)),(24,(38)),(23,(160)),(22,(385)),(21,(533)),(20,(480)),(19,(270)),(18,(104)),(17,(-74)),(16,(-370)),(15,(-668)),(14,(-502)),(13,(-86)),(12,(104)),(11,(44)),(10,(3))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(22,(-9)),(21,(-48)),(20,(-87)),(19,(22)),(18,(381)),(17,(820)),(16,(1058)),(15,(1089)),(14,(1131)),(13,(1163)),(12,(984)),(11,(508)),(10,(116)),(9,(3))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(19,(7)),(18,(-8)),(17,(-123)),(16,(-409)),(15,(-674)),(14,(-698)),(13,(-525)),(12,(-410)),(11,(-441)),(10,(-467)),(9,(-315)),(8,(-107)),(7,(-6))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(16,(4)),(15,(55)),(14,(166)),(13,(248)),(12,(134)),(11,(-101)),(10,(-237)),(9,(-160)),(8,(-27)),(7,(49)),(6,(25))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(13,(-9)),(12,(-37)),(11,(-41)),(10,(53)),(9,(230)),(8,(314)),(7,(258)),(6,(125)),(5,(36)),(4,(3))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(10,(5)),(9,(2)),(8,(-38)),(7,(-117)),(6,(-166)),(5,(-133)),(4,(-64)),(3,(-18))]
def row21 : List (ℕ × ℤ) := row21chunk0
def row22chunk0 : List (ℕ × ℤ) := [(7,(-1)),(6,(9)),(5,(30)),(4,(51)),(3,(38)),(2,(17))]
def row22 : List (ℕ × ℤ) := row22chunk0
def row23chunk0 : List (ℕ × ℤ) := [(3,(-5)),(2,(-7)),(1,(-8))]
def row23 : List (ℕ × ℤ) := row23chunk0
def row24chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row24 : List (ℕ × ℤ) := row24chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(24,row0),(23,row1),(22,row2),(21,row3),(20,row4),(19,row5),(18,row6),(17,row7),(16,row8),(15,row9),(14,row10),(13,row11),(12,row12),(11,row13),(10,row14),(9,row15),(8,row16),(7,row17),(6,row18),(5,row19),(4,row20),(3,row21),(2,row22),(1,row23),(0,row24)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 52 24 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 52 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 52 24 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 24 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 52 24 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 77508 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 77508 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L172
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L172

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L173

/-! Actual scalar-target leaf 173, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L173
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(55,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(54,(-9)),(53,(-4)),(52,(-4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(53,(19)),(52,(42)),(51,(44)),(50,(18)),(49,(6)),(48,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(52,(-16)),(51,(-60)),(50,(-150)),(49,(-176)),(48,(-87)),(47,(-19)),(46,(1)),(45,(4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(51,(5)),(50,(7)),(49,(67)),(48,(257)),(47,(362)),(46,(222)),(45,(18)),(44,(-38)),(43,(-23)),(42,(-6))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(49,(31)),(48,(133)),(47,(198)),(46,(66)),(45,(-222)),(44,(-141)),(43,(157)),(42,(243)),(41,(117)),(40,(34)),(39,(2))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(48,(-15)),(47,(-118)),(46,(-399)),(45,(-873)),(44,(-1052)),(43,(-742)),(42,(-514)),(41,(-693)),(40,(-684)),(39,(-354)),(38,(-75)),(37,(-4)),(36,(5))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(46,(3)),(45,(55)),(44,(379)),(43,(1043)),(42,(1634)),(41,(1506)),(40,(955)),(39,(821)),(38,(795)),(37,(385)),(36,(-4)),(35,(-71)),(34,(-29)),(33,(-6))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(45,(15)),(44,(122)),(43,(341)),(42,(539)),(41,(462)),(40,(109)),(39,(247)),(38,(875)),(37,(1068)),(36,(665)),(35,(489)),(34,(502)),(33,(334)),(32,(111)),(31,(22)),(30,(2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(43,(-35)),(42,(-228)),(41,(-753)),(40,(-1631)),(39,(-2473)),(38,(-3049)),(37,(-3418)),(36,(-3936)),(35,(-3828)),(34,(-2806)),(33,(-1682)),(32,(-1080)),(31,(-580)),(30,(-199)),(29,(-31)),(28,(-2))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(42,(-5)),(41,(-13)),(40,(50)),(39,(395)),(38,(1024)),(37,(1806)),(36,(2269)),(35,(2387)),(34,(2401)),(33,(2210)),(32,(1370)),(31,(531)),(30,(202)),(29,(119)),(28,(-1)),(27,(-31)),(26,(-16)),(25,(-2))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(40,(17)),(39,(113)),(38,(338)),(37,(686)),(36,(1103)),(35,(1730)),(34,(2658)),(33,(3711)),(32,(4334)),(31,(4289)),(30,(3909)),(29,(3226)),(28,(2142)),(27,(1131)),(26,(546)),(25,(212)),(24,(56)),(23,(8))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(38,(-17)),(37,(-121)),(36,(-461)),(35,(-1118)),(34,(-2059)),(33,(-3318)),(32,(-4771)),(31,(-6100)),(30,(-6605)),(29,(-6146)),(28,(-5123)),(27,(-3917)),(26,(-2486)),(25,(-1340)),(24,(-679)),(23,(-306)),(22,(-80)),(21,(-11))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(36,(-4)),(35,(5)),(34,(103)),(33,(313)),(32,(529)),(31,(568)),(30,(532)),(29,(288)),(28,(-247)),(27,(-1070)),(26,(-1407)),(25,(-1211)),(24,(-882)),(23,(-677)),(22,(-244)),(21,(17)),(20,(30)),(19,(2))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(34,(19)),(33,(96)),(32,(278)),(31,(597)),(30,(1272)),(29,(2414)),(28,(3891)),(27,(5201)),(26,(6244)),(25,(6813)),(24,(6474)),(23,(4984)),(22,(3438)),(21,(2282)),(20,(1259)),(19,(410)),(18,(69)),(17,(10))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(32,(-13)),(31,(-87)),(30,(-272)),(29,(-603)),(28,(-1153)),(27,(-1996)),(26,(-2856)),(25,(-3304)),(24,(-3287)),(23,(-3175)),(22,(-2850)),(21,(-2028)),(20,(-1152)),(19,(-949)),(18,(-855)),(17,(-425)),(16,(-97)),(15,(-10))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(30,(3)),(29,(26)),(28,(64)),(27,(65)),(26,(-14)),(25,(-168)),(24,(-578)),(23,(-1402)),(22,(-2449)),(21,(-2994)),(20,(-2802)),(19,(-2489)),(18,(-2242)),(17,(-1439)),(16,(-414)),(15,(46)),(14,(34)),(13,(3))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(27,(4)),(26,(47)),(25,(223)),(24,(573)),(23,(1063)),(22,(1671)),(21,(2513)),(20,(3327)),(19,(3586)),(18,(3073)),(17,(2445)),(16,(2146)),(15,(1766)),(14,(895)),(13,(211)),(12,(13))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(25,(-3)),(24,(-38)),(23,(-160)),(22,(-378)),(21,(-541)),(20,(-603)),(19,(-679)),(18,(-778)),(17,(-624)),(16,(-155)),(15,(258)),(14,(61)),(13,(-381)),(12,(-419)),(11,(-151)),(10,(-9))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(22,(9)),(21,(48)),(20,(87)),(19,(-18)),(18,(-326)),(17,(-654)),(16,(-810)),(15,(-955)),(14,(-1232)),(13,(-1400)),(12,(-1144)),(11,(-535)),(10,(-67)),(9,(22))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(19,(-7)),(18,(8)),(17,(123)),(16,(400)),(15,(637)),(14,(657)),(13,(578)),(12,(640)),(11,(755)),(10,(725)),(9,(440)),(8,(143)),(7,(9))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(16,(-4)),(15,(-55)),(14,(-166)),(13,(-243)),(12,(-132)),(11,(63)),(10,(120)),(9,(-6)),(8,(-106)),(7,(-113)),(6,(-43))]
def row21 : List (ℕ × ℤ) := row21chunk0
def row22chunk0 : List (ℕ × ℤ) := [(13,(9)),(12,(37)),(11,(41)),(10,(-54)),(9,(-221)),(8,(-284)),(7,(-207)),(6,(-87)),(5,(-19)),(4,(-3))]
def row22 : List (ℕ × ℤ) := row22chunk0
def row23chunk0 : List (ℕ × ℤ) := [(10,(-5)),(9,(-2)),(8,(38)),(7,(117)),(6,(161)),(5,(126)),(4,(56)),(3,(18))]
def row23 : List (ℕ × ℤ) := row23chunk0
def row24chunk0 : List (ℕ × ℤ) := [(7,(1)),(6,(-9)),(5,(-30)),(4,(-51)),(3,(-37)),(2,(-17))]
def row24 : List (ℕ × ℤ) := row24chunk0
def row25chunk0 : List (ℕ × ℤ) := [(3,(5)),(2,(7)),(1,(8))]
def row25 : List (ℕ × ℤ) := row25chunk0
def row26chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row26 : List (ℕ × ℤ) := row26chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(26,row0),(25,row1),(24,row2),(23,row3),(22,row4),(21,row5),(20,row6),(19,row7),(18,row8),(17,row9),(16,row10),(15,row11),(14,row12),(13,row13),(12,row14),(11,row15),(10,row16),(9,row17),(8,row18),(7,row19),(6,row20),(5,row21),(4,row22),(3,row23),(2,row24),(1,row25),(0,row26)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 55 26 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 55 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 55 26 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 26 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 55 26 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 138853 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 138853 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L173
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L173

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L174

/-! Actual scalar-target leaf 174, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L174
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(51,(6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(50,(-17)),(49,(-32)),(48,(-22))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(49,(18)),(48,(89)),(47,(130)),(46,(119)),(45,(28)),(44,(-6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(48,(-8)),(47,(-102)),(46,(-222)),(45,(-392)),(44,(-320)),(43,(-128)),(42,(25)),(41,(22))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(47,(1)),(46,(54)),(45,(186)),(44,(467)),(43,(615)),(42,(544)),(41,(162)),(40,(-127)),(39,(-145)),(38,(-28))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(45,(-9)),(44,(-58)),(43,(-224)),(42,(-500)),(41,(-544)),(40,(-243)),(39,(243)),(38,(609)),(37,(482)),(36,(170)),(35,(3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(44,(-1)),(43,(-22)),(42,(-80)),(41,(26)),(40,(21)),(39,(-126)),(38,(-782)),(37,(-1382)),(36,(-1472)),(35,(-1000)),(34,(-350)),(33,(9)),(32,(26))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(42,(17)),(41,(134)),(40,(330)),(39,(604)),(38,(699)),(37,(1186)),(36,(1777)),(35,(2225)),(34,(1792)),(33,(901)),(32,(51)),(31,(-237)),(30,(-158)),(29,(-25))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(40,(-50)),(39,(-222)),(38,(-575)),(37,(-1024)),(36,(-1241)),(35,(-1345)),(34,(-1530)),(33,(-1192)),(32,(-383)),(31,(716)),(30,(1147)),(29,(933)),(28,(426)),(27,(110)),(26,(8))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(38,(47)),(37,(172)),(36,(440)),(35,(583)),(34,(610)),(33,(30)),(32,(-585)),(31,(-1329)),(30,(-2199)),(29,(-2662)),(28,(-2363)),(27,(-1417)),(26,(-573)),(25,(-125)),(24,(-15))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(36,(13)),(35,(14)),(34,(159)),(33,(480)),(32,(1165)),(31,(1957)),(30,(2909)),(29,(3200)),(28,(3269)),(27,(2692)),(26,(1717)),(25,(649)),(24,(-10)),(23,(-157)),(22,(-68)),(21,(-8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(34,(-55)),(33,(-213)),(32,(-617)),(31,(-1274)),(30,(-2064)),(29,(-2691)),(28,(-2781)),(27,(-2446)),(26,(-1361)),(25,(-390)),(24,(644)),(23,(1024)),(22,(987)),(21,(635)),(20,(250)),(19,(40))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(32,(38)),(31,(233)),(30,(554)),(29,(970)),(28,(1086)),(27,(824)),(26,(60)),(25,(-833)),(24,(-1725)),(23,(-2350)),(22,(-2332)),(21,(-1983)),(20,(-1229)),(19,(-663)),(18,(-297)),(17,(-68))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(30,(-9)),(29,(-93)),(28,(-199)),(27,(-27)),(26,(576)),(25,(1683)),(24,(2550)),(23,(3270)),(22,(3228)),(21,(2911)),(20,(2152)),(19,(1269)),(18,(531)),(17,(122)),(16,(47)),(15,(30))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-78)),(25,(-479)),(24,(-1343)),(23,(-2205)),(22,(-2602)),(21,(-2280)),(20,(-1778)),(19,(-1003)),(18,(-484)),(17,(124)),(16,(381)),(15,(395)),(14,(210)),(13,(47))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(25,(9)),(24,(112)),(23,(404)),(22,(918)),(21,(1104)),(20,(660)),(19,(-321)),(18,(-958)),(17,(-1100)),(16,(-1189)),(15,(-961)),(14,(-804)),(13,(-507)),(12,(-245)),(11,(-64))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(22,(-34)),(21,(-177)),(20,(-253)),(19,(-41)),(18,(816)),(17,(1714)),(16,(2052)),(15,(1618)),(14,(1217)),(13,(928)),(12,(610)),(11,(344)),(10,(137)),(9,(31))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(19,(36)),(17,(-309)),(16,(-905)),(15,(-1423)),(14,(-1289)),(13,(-714)),(12,(-155)),(11,(-213)),(10,(-195)),(9,(-129)),(8,(-45)),(7,(-6))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(16,(9)),(15,(189)),(14,(461)),(13,(584)),(12,(312)),(11,(-260)),(10,(-545)),(9,(-418)),(8,(-88)),(7,(-3)),(6,(13))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(13,(-39)),(12,(-148)),(11,(-114)),(10,(122)),(9,(476)),(8,(603)),(7,(454)),(6,(170)),(5,(17)),(4,(-3))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(10,(25)),(9,(17)),(8,(-139)),(7,(-281)),(6,(-352)),(5,(-233)),(4,(-100)),(3,(-2))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(7,(-6)),(6,(39)),(5,(112)),(4,(119)),(3,(83)),(2,(20))]
def row21 : List (ℕ × ℤ) := row21chunk0
def row22chunk0 : List (ℕ × ℤ) := [(3,(-25)),(2,(-29)),(1,(-16))]
def row22 : List (ℕ × ℤ) := row22chunk0
def row23chunk0 : List (ℕ × ℤ) := [(0,(6))]
def row23 : List (ℕ × ℤ) := row23chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(23,row0),(22,row1),(21,row2),(20,row3),(19,row4),(18,row5),(17,row6),(16,row7),(15,row8),(14,row9),(13,row10),(12,row11),(11,row12),(10,row13),(9,row14),(8,row15),(7,row16),(6,row17),(5,row18),(4,row19),(3,row20),(2,row21),(1,row22),(0,row23)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 51 23 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 51 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 51 23 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 23 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 51 23 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 80629 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 80629 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L174
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L174

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L175

/-! Actual scalar-target leaf 175, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L175
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(53,(-5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(52,(13)),(51,(28)),(50,(18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(51,(-12)),(50,(-57)),(49,(-110)),(48,(-100)),(47,(-22)),(46,(5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(50,(4)),(49,(38)),(48,(133)),(47,(266)),(46,(273)),(45,(102)),(44,(-24)),(43,(-18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(48,(-5)),(47,(-60)),(46,(-174)),(45,(-352)),(44,(-397)),(43,(-156)),(42,(114)),(41,(121)),(40,(22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(47,(-3)),(46,(10)),(45,(55)),(44,(136)),(43,(159)),(42,(142)),(41,(-108)),(40,(-434)),(39,(-404)),(38,(-134)),(37,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(44,(-18)),(43,(-92)),(42,(-109)),(41,(122)),(40,(477)),(39,(747)),(38,(945)),(37,(771)),(36,(292)),(35,(-14)),(34,(-21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(44,(-1)),(43,(-11)),(42,(-16)),(41,(125)),(40,(189)),(39,(-111)),(38,(-724)),(37,(-1075)),(36,(-985)),(35,(-633)),(34,(-112)),(33,(189)),(32,(128)),(31,(19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(42,(17)),(41,(93)),(40,(171)),(39,(177)),(38,(-47)),(37,(62)),(36,(458)),(35,(591)),(34,(131)),(33,(-419)),(32,(-709)),(31,(-660)),(30,(-352)),(29,(-86)),(28,(-6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(40,(-50)),(39,(-200)),(38,(-449)),(37,(-687)),(36,(-656)),(35,(-480)),(34,(-497)),(33,(-153)),(32,(630)),(31,(1358)),(30,(1413)),(29,(985)),(28,(457)),(27,(116)),(26,(12))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(38,(47)),(37,(195)),(36,(474)),(35,(693)),(34,(858)),(33,(648)),(32,(404)),(31,(63)),(30,(-621)),(29,(-1069)),(28,(-943)),(27,(-444)),(26,(-50)),(25,(94)),(24,(46)),(23,(6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(36,(13)),(35,(-15)),(34,(14)),(33,(130)),(32,(405)),(31,(679)),(30,(992)),(29,(974)),(28,(906)),(27,(583)),(26,(-22)),(25,(-479)),(24,(-612)),(23,(-464)),(22,(-197)),(21,(-31))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(34,(-55)),(33,(-204)),(32,(-526)),(31,(-1041)),(30,(-1673)),(29,(-2171)),(28,(-2278)),(27,(-2090)),(26,(-1409)),(25,(-630)),(24,(284)),(23,(717)),(22,(666)),(21,(497)),(20,(267)),(19,(61))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(32,(38)),(31,(233)),(30,(549)),(29,(961)),(28,(1226)),(27,(1283)),(26,(1022)),(25,(608)),(24,(201)),(23,(-235)),(22,(-526)),(21,(-581)),(20,(-232)),(19,(-59)),(18,(-89)),(17,(-46))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(30,(-9)),(29,(-93)),(28,(-208)),(27,(-105)),(26,(320)),(25,(1053)),(24,(1616)),(23,(2094)),(22,(2045)),(21,(1724)),(20,(1257)),(19,(717)),(18,(111)),(17,(-255)),(16,(-158)),(15,(-17))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-78)),(25,(-445)),(24,(-1202)),(23,(-1957)),(22,(-2354)),(21,(-2281)),(20,(-2072)),(19,(-1503)),(18,(-989)),(17,(-542)),(16,(-137)),(15,(190)),(14,(208)),(13,(59))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(25,(9)),(24,(112)),(23,(404)),(22,(882)),(21,(1095)),(20,(810)),(19,(169)),(18,(-178)),(17,(-264)),(16,(-441)),(15,(-314)),(14,(-157)),(13,(-118)),(12,(-118)),(11,(-47))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(22,(-34)),(21,(-177)),(20,(-253)),(19,(-50)),(18,(666)),(17,(1381)),(16,(1604)),(15,(1270)),(14,(1046)),(13,(859)),(12,(455)),(11,(161)),(10,(55)),(9,(18))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(19,(36)),(17,(-309)),(16,(-866)),(15,(-1300)),(14,(-1187)),(13,(-735)),(12,(-367)),(11,(-442)),(10,(-352)),(9,(-145)),(8,(-32)),(7,(-3))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(16,(9)),(15,(189)),(14,(461)),(13,(559)),(12,(301)),(11,(-160)),(10,(-356)),(9,(-200)),(8,(49)),(7,(55)),(6,(15))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(13,(-39)),(12,(-148)),(11,(-114)),(10,(128)),(9,(437)),(8,(516)),(7,(359)),(6,(111)),(5,(-3)),(4,(-3))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(10,(25)),(9,(17)),(8,(-139)),(7,(-281)),(6,(-327)),(5,(-210)),(4,(-84)),(3,(-2))]
def row21 : List (ℕ × ℤ) := row21chunk0
def row22chunk0 : List (ℕ × ℤ) := [(7,(-6)),(6,(39)),(5,(112)),(4,(119)),(3,(77)),(2,(20))]
def row22 : List (ℕ × ℤ) := row22chunk0
def row23chunk0 : List (ℕ × ℤ) := [(3,(-25)),(2,(-29)),(1,(-16))]
def row23 : List (ℕ × ℤ) := row23chunk0
def row24chunk0 : List (ℕ × ℤ) := [(0,(6))]
def row24 : List (ℕ × ℤ) := row24chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(24,row0),(23,row1),(22,row2),(21,row3),(20,row4),(19,row5),(18,row6),(17,row7),(16,row8),(15,row9),(14,row10),(13,row11),(12,row12),(11,row13),(10,row14),(9,row15),(8,row16),(7,row17),(6,row18),(5,row19),(4,row20),(3,row21),(2,row22),(1,row23),(0,row24)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 53 24 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 53 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 53 24 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 24 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 53 24 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 55181 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 55181 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L175
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L175
