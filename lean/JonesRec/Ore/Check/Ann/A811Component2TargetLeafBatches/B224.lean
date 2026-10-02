import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L224

/-! Actual scalar-target leaf 224, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L224
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(45,(-5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(43,(22)),(42,(18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(42,(5)),(41,(-33)),(40,(-78)),(39,(-22)),(38,(5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(40,(-17)),(39,(-8)),(38,(107)),(37,(87)),(36,(-18)),(35,(-18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(38,(17)),(37,(89)),(36,(20)),(35,(-80)),(34,(44)),(33,(99)),(32,(22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(36,(4)),(35,(-79)),(34,(-188)),(33,(-90)),(32,(-101)),(31,(-212)),(30,(-106)),(29,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(34,(-19)),(33,(-28)),(32,(91)),(31,(141)),(30,(73)),(29,(144)),(28,(136)),(27,(-17)),(26,(-21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(32,(13)),(31,(69)),(30,(101)),(29,(88)),(28,(145)),(27,(189)),(26,(98)),(25,(120)),(24,(102)),(23,(19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(30,(-3)),(29,(-26)),(28,(-74)),(27,(-148)),(26,(-220)),(25,(-310)),(24,(-310)),(23,(-218)),(22,(-158)),(21,(-61)),(20,(-6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-29)),(25,(-29)),(24,(6)),(23,(-15)),(22,(29)),(21,(33)),(20,(7)),(19,(6)),(18,(4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(25,(3)),(24,(38)),(23,(102)),(22,(102)),(21,(180)),(20,(287)),(19,(231)),(18,(192)),(17,(161)),(16,(56)),(15,(6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(22,(-9)),(21,(-48)),(20,(-36)),(19,(-5)),(18,(-139)),(17,(-177)),(16,(-75)),(15,(-128)),(14,(-111)),(13,(-23))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(19,(7)),(18,(-8)),(17,(-101)),(16,(-92)),(15,(14)),(14,(-90)),(13,(-124)),(12,(19)),(11,(26))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(16,(4)),(15,(55)),(14,(105)),(13,(21)),(12,(18)),(11,(164)),(10,(106)),(9,(4))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(13,(-9)),(12,(-37)),(11,(-5)),(10,(68)),(9,(-12)),(8,(-85)),(7,(-27))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(10,(5)),(9,(2)),(8,(-46)),(7,(-56)),(6,(10)),(5,(19))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(7,(-1)),(6,(9)),(5,(30)),(4,(15)),(3,(-5))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(3,(-5)),(2,(-7))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row18 : List (ℕ × ℤ) := row18chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(18,row0),(17,row1),(16,row2),(15,row3),(14,row4),(13,row5),(12,row6),(11,row7),(10,row8),(9,row9),(8,row10),(7,row11),(6,row12),(5,row13),(4,row14),(3,row15),(2,row16),(1,row17),(0,row18)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 45 18 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 45 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 45 18 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 18 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 45 18 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 4213 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 4213 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L224
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L224

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L225

/-! Actual scalar-target leaf 225, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L225
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(46,(5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(45,(-5)),(44,(-22)),(43,(-18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(43,(11)),(42,(51)),(41,(78)),(40,(22)),(39,(-5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(42,(5)),(41,(9)),(40,(-48)),(39,(-129)),(38,(-82)),(37,(18)),(36,(18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(40,(-17)),(39,(-64)),(38,(-75)),(37,(39)),(36,(68)),(35,(-62)),(34,(-99)),(33,(-22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(38,(17)),(37,(92)),(36,(232)),(35,(219)),(34,(116)),(33,(178)),(32,(234)),(31,(106)),(30,(1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(36,(4)),(35,(-24)),(34,(-141)),(33,(-280)),(32,(-196)),(31,(-166)),(30,(-222)),(29,(-137)),(28,(17)),(27,(21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(34,(-19)),(33,(-73)),(32,(-130)),(31,(-118)),(30,(-160)),(29,(-265)),(28,(-189)),(27,(-118)),(26,(-141)),(25,(-102)),(24,(-19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(32,(13)),(31,(81)),(30,(210)),(29,(363)),(28,(489)),(27,(601)),(26,(586)),(25,(416)),(24,(294)),(23,(177)),(22,(61)),(21,(6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(30,(-3)),(29,(-26)),(28,(-69)),(27,(-103)),(26,(-150)),(25,(-156)),(24,(-145)),(23,(-97)),(22,(-64)),(21,(-43)),(20,(-12)),(19,(-4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-41)),(25,(-156)),(24,(-314)),(23,(-428)),(22,(-568)),(21,(-556)),(20,(-428)),(19,(-265)),(18,(-165)),(17,(-56)),(16,(-6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(25,(3)),(24,(38)),(23,(142)),(22,(289)),(21,(348)),(20,(412)),(19,(486)),(18,(374)),(17,(244)),(16,(189)),(15,(117)),(14,(23))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(22,(-9)),(21,(-48)),(20,(-73)),(19,(6)),(18,(154)),(17,(127)),(16,(103)),(15,(178)),(14,(86)),(13,(-34)),(12,(-26))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(19,(7)),(18,(-8)),(17,(-115)),(16,(-299)),(15,(-350)),(14,(-237)),(13,(-278)),(12,(-288)),(11,(-110)),(10,(-4))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(16,(4)),(15,(55)),(14,(148)),(13,(174)),(12,(52)),(11,(-7)),(10,(127)),(9,(121)),(8,(27))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(13,(-9)),(12,(-37)),(11,(-31)),(10,(57)),(9,(155)),(8,(88)),(7,(-26)),(6,(-19))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(10,(5)),(9,(2)),(8,(-40)),(7,(-99)),(6,(-106)),(5,(-31)),(4,(5))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(7,(-1)),(6,(9)),(5,(30)),(4,(41)),(3,(24))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(3,(-5)),(2,(-7)),(1,(-6))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row19 : List (ℕ × ℤ) := row19chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(19,row0),(18,row1),(17,row2),(16,row3),(15,row4),(14,row5),(13,row6),(12,row7),(11,row8),(10,row9),(9,row10),(8,row11),(7,row12),(6,row13),(5,row14),(4,row15),(3,row16),(2,row17),(1,row18),(0,row19)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 46 19 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 46 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 46 19 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 19 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 46 19 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 9309 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 9310 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L225
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L225

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L226

/-! Actual scalar-target leaf 226, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L226
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(49,(-5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(48,(5)),(47,(22)),(46,(18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(46,(-6)),(45,(-51)),(44,(-78)),(43,(-22)),(42,(5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(45,(-10)),(44,(-31)),(43,(30)),(42,(129)),(41,(82)),(40,(-18)),(39,(-18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(43,(28)),(42,(115)),(41,(153)),(40,(-17)),(39,(-73)),(38,(62)),(37,(99)),(36,(22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(42,(5)),(41,(-8)),(40,(-140)),(39,(-361)),(38,(-301)),(37,(-98)),(36,(-160)),(35,(-234)),(34,(-106)),(33,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(40,(-17)),(39,(-68)),(38,(-51)),(37,(180)),(36,(348)),(35,(134)),(34,(67)),(33,(200)),(32,(137)),(31,(-17)),(30,(-21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(38,(17)),(37,(111)),(36,(305)),(35,(349)),(34,(234)),(33,(338)),(32,(499)),(31,(295)),(30,(119)),(29,(141)),(28,(102)),(27,(19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(36,(4)),(35,(-37)),(34,(-222)),(33,(-490)),(32,(-559)),(31,(-655)),(30,(-823)),(29,(-723)),(28,(-399)),(27,(-273)),(26,(-177)),(25,(-61)),(24,(-6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(34,(-19)),(33,(-70)),(32,(-104)),(31,(-49)),(30,(-57)),(29,(-115)),(28,(-33)),(27,(27)),(26,(-44)),(25,(-38)),(24,(24)),(23,(12)),(22,(4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(32,(13)),(31,(81)),(30,(214)),(29,(404)),(28,(645)),(27,(915)),(26,(1014)),(25,(984)),(24,(850)),(23,(605)),(22,(326)),(21,(171)),(20,(56)),(19,(6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(30,(-3)),(29,(-26)),(28,(-72)),(27,(-141)),(26,(-292)),(25,(-445)),(24,(-493)),(23,(-509)),(22,(-550)),(21,(-417)),(20,(-256)),(19,(-193)),(18,(-117)),(17,(-23))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-41)),(25,(-147)),(24,(-266)),(23,(-355)),(22,(-574)),(21,(-710)),(20,(-555)),(19,(-368)),(18,(-343)),(17,(-142)),(16,(28)),(15,(26))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(25,(3)),(24,(38)),(23,(142)),(22,(282)),(21,(356)),(20,(527)),(19,(785)),(18,(724)),(17,(481)),(16,(467)),(15,(405)),(14,(133)),(13,(4))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(22,(-9)),(21,(-48)),(20,(-73)),(19,(2)),(18,(99)),(17,(-21)),(16,(-71)),(15,(126)),(14,(93)),(13,(-161)),(12,(-147)),(11,(-27))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(19,(7)),(18,(-8)),(17,(-115)),(16,(-290)),(15,(-313)),(14,(-206)),(13,(-335)),(12,(-443)),(11,(-198)),(10,(22)),(9,(19))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(16,(4)),(15,(55)),(14,(148)),(13,(169)),(12,(50)),(11,(33)),(10,(226)),(9,(227)),(8,(58)),(7,(-5))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(13,(-9)),(12,(-37)),(11,(-31)),(10,(58)),(9,(146)),(8,(58)),(7,(-67)),(6,(-43))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(10,(5)),(9,(2)),(8,(-40)),(7,(-99)),(6,(-101)),(5,(-24)),(4,(11))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(7,(-1)),(6,(9)),(5,(30)),(4,(41)),(3,(23))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(3,(-5)),(2,(-7)),(1,(-6))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row21 : List (ℕ × ℤ) := row21chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(21,row0),(20,row1),(19,row2),(18,row3),(17,row4),(16,row5),(15,row6),(14,row7),(13,row8),(12,row9),(11,row10),(10,row11),(9,row12),(8,row13),(7,row14),(6,row15),(5,row16),(4,row17),(3,row18),(2,row19),(1,row20),(0,row21)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 49 21 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 49 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 49 21 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 21 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 49 21 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 16848 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 16848 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L226
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L226

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L227

/-! Actual scalar-target leaf 227, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L227
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(46,(-6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(45,(7)),(44,(30)),(43,(22))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(44,(-1)),(43,(-39)),(42,(-81)),(41,(-111)),(40,(-28)),(39,(6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(42,(15)),(41,(89)),(40,(169)),(39,(224)),(38,(126)),(37,(-23)),(36,(-22))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(40,(-55)),(39,(-113)),(38,(-266)),(37,(-204)),(36,(-131)),(35,(84)),(34,(137)),(33,(28))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(38,(72)),(37,(157)),(36,(153)),(35,(73)),(34,(-239)),(33,(-355)),(32,(-376)),(31,(-158)),(30,(-3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(36,(-1)),(35,(-150)),(34,(44)),(33,(299)),(32,(620)),(31,(794)),(30,(527)),(29,(263)),(28,(-13)),(27,(-26))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(34,(-72)),(33,(-124)),(32,(-145)),(31,(-622)),(30,(-759)),(29,(-680)),(28,(-286)),(27,(119)),(26,(200)),(25,(148)),(24,(25))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(32,(57)),(31,(298)),(30,(414)),(29,(473)),(28,(563)),(27,(-25)),(26,(-429)),(25,(-785)),(24,(-600)),(23,(-312)),(22,(-98)),(21,(-8))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(30,(-15)),(29,(-143)),(28,(-332)),(27,(-174)),(26,(145)),(25,(584)),(24,(1094)),(23,(944)),(22,(683)),(21,(210)),(20,(56)),(19,(11))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-60)),(25,(-264)),(24,(-803)),(23,(-947)),(22,(-983)),(21,(-560)),(20,(-67)),(19,(126)),(18,(237)),(17,(76)),(16,(8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(25,(15)),(24,(162)),(23,(447)),(22,(753)),(21,(885)),(20,(357)),(19,(-72)),(18,(-522)),(17,(-493)),(16,(-331)),(15,(-205)),(14,(-36))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(22,(-53)),(21,(-253)),(20,(-256)),(19,(-137)),(18,(278)),(17,(721)),(16,(614)),(15,(512)),(14,(190)),(13,(107)),(12,(48))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(19,(53)),(18,(-4)),(17,(-386)),(16,(-633)),(15,(-794)),(14,(-623)),(13,(-151)),(12,(-14)),(11,(67)),(10,(4))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(16,(16)),(15,(274)),(14,(517)),(13,(366)),(12,(252)),(11,(-28)),(10,(-174)),(9,(-113)),(8,(-47))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(13,(-59)),(12,(-211)),(11,(-76)),(10,(198)),(9,(180)),(8,(194)),(7,(104)),(6,(34))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(10,(37)),(9,(20)),(8,(-217)),(7,(-259)),(6,(-140)),(5,(-69)),(4,(-9))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(7,(-9)),(6,(59)),(5,(158)),(4,(86)),(3,(28))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(3,(-37)),(2,(-41)),(1,(-4))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(0,(9))]
def row19 : List (ℕ × ℤ) := row19chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(19,row0),(18,row1),(17,row2),(16,row3),(15,row4),(14,row5),(13,row6),(12,row7),(11,row8),(10,row9),(9,row10),(8,row11),(7,row12),(6,row13),(5,row14),(4,row15),(3,row16),(2,row17),(1,row18),(0,row19)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 46 19 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 46 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 46 19 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 19 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 46 19 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 18155 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 18154 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L227
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L227

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L228

/-! Actual scalar-target leaf 228, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L228
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(48,(5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(47,(-5)),(46,(-27)),(45,(-18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(45,(22)),(44,(73)),(43,(96)),(42,(22)),(41,(-5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(44,(-1)),(43,(-39)),(42,(-121)),(41,(-207)),(40,(-104)),(39,(23)),(38,(18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(42,(15)),(41,(38)),(40,(110)),(39,(196)),(38,(144)),(37,(-80)),(36,(-117)),(35,(-22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(40,(-55)),(39,(-66)),(38,(-40)),(37,(19)),(36,(78)),(35,(262)),(34,(333)),(33,(128)),(32,(1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(38,(72)),(37,(181)),(36,(41)),(35,(-208)),(34,(-416)),(33,(-507)),(32,(-484)),(31,(-243)),(30,(16)),(29,(21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(36,(-1)),(35,(-192)),(34,(-120)),(33,(204)),(32,(436)),(31,(431)),(30,(225)),(29,(22)),(28,(-158)),(27,(-123)),(26,(-19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(34,(-72)),(33,(-109)),(32,(-7)),(31,(-273)),(30,(-339)),(29,(-46)),(28,(322)),(27,(542)),(26,(461)),(25,(279)),(24,(80)),(23,(6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(32,(57)),(31,(298)),(30,(403)),(29,(406)),(28,(432)),(27,(-83)),(26,(-533)),(25,(-717)),(24,(-537)),(23,(-245)),(22,(-73)),(21,(-10))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(30,(-15)),(29,(-143)),(28,(-347)),(27,(-283)),(26,(-88)),(25,(153)),(24,(472)),(23,(322)),(22,(119)),(21,(-93)),(20,(-145)),(19,(-52)),(18,(-6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-60)),(25,(-211)),(24,(-603)),(23,(-695)),(22,(-576)),(21,(-136)),(20,(260)),(19,(335)),(18,(333)),(17,(173)),(16,(29))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(25,(15)),(24,(162)),(23,(447)),(22,(700)),(21,(873)),(20,(510)),(19,(74)),(18,(-287)),(17,(-245)),(16,(-166)),(15,(-159)),(14,(-49))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(22,(-53)),(21,(-253)),(20,(-256)),(19,(-153)),(18,(63)),(17,(388)),(16,(370)),(15,(175)),(14,(-77)),(13,(-30)),(12,(22))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(19,(53)),(18,(-4)),(17,(-386)),(16,(-574)),(15,(-620)),(14,(-560)),(13,(-187)),(12,(74)),(11,(139)),(10,(31))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(16,(16)),(15,(274)),(14,(517)),(13,(329)),(12,(241)),(11,(130)),(10,(-46)),(9,(-94)),(8,(-46))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(13,(-59)),(12,(-211)),(11,(-76)),(10,(207)),(9,(121)),(8,(73)),(7,(52)),(6,(24))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(10,(37)),(9,(20)),(8,(-217)),(7,(-259)),(6,(-103)),(5,(-37)),(4,(-5))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(7,(-9)),(6,(59)),(5,(158)),(4,(86)),(3,(19))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(3,(-37)),(2,(-41)),(1,(-4))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(0,(9))]
def row20 : List (ℕ × ℤ) := row20chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(20,row0),(19,row1),(18,row2),(17,row3),(16,row4),(15,row5),(14,row6),(13,row7),(12,row8),(11,row9),(10,row10),(9,row11),(8,row12),(7,row13),(6,row14),(5,row15),(4,row16),(3,row17),(2,row18),(1,row19),(0,row20)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 48 20 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 48 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 48 20 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 20 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 48 20 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 15182 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 15182 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L228
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L228

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L229

/-! Actual scalar-target leaf 229, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L229
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(45,(-6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(44,(6)),(43,(25)),(42,(22))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(42,(-31)),(41,(-61)),(40,(-93)),(39,(-28)),(38,(6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(40,(64)),(39,(122)),(38,(161)),(37,(105)),(36,(-18)),(35,(-22))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(38,(-46)),(37,(-190)),(36,(-120)),(35,(-75)),(34,(68)),(33,(119)),(32,(28))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(36,(-29)),(35,(82)),(34,(58)),(33,(-222)),(32,(-286)),(31,(-292)),(30,(-136)),(29,(-3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(34,(68)),(33,(180)),(32,(142)),(31,(392)),(30,(579)),(29,(356)),(28,(181)),(27,(-14)),(26,(-26))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(32,(-41)),(31,(-235)),(30,(-358)),(29,(-325)),(28,(-415)),(27,(-154)),(26,(161)),(25,(176)),(24,(127)),(23,(25))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(30,(9)),(29,(82)),(28,(176)),(27,(66)),(26,(-186)),(25,(-283)),(24,(-581)),(23,(-455)),(22,(-229)),(21,(-79)),(20,(-8))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(27,(10)),(26,(105)),(25,(290)),(24,(610)),(23,(699)),(22,(572)),(21,(447)),(20,(109)),(19,(16)),(18,(5))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(25,(-9)),(24,(-120)),(23,(-357)),(22,(-473)),(21,(-534)),(20,(-226)),(19,(3)),(18,(105)),(17,(203)),(16,(73)),(15,(8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(22,(31)),(21,(169)),(20,(129)),(19,(-82)),(18,(-248)),(17,(-446)),(16,(-334)),(15,(-204)),(14,(-151)),(13,(-30))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(19,(-30)),(18,(13)),(17,(344)),(16,(505)),(15,(434)),(14,(381)),(13,(113)),(12,(47)),(11,(32))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(16,(-10)),(15,(-186)),(14,(-375)),(13,(-176)),(12,(-42)),(11,(-31)),(10,(55)),(9,(11))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(13,(34)),(12,(137)),(11,(38)),(10,(-219)),(9,(-142)),(8,(-65)),(7,(-35))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(10,(-21)),(9,(-14)),(8,(155)),(7,(203)),(6,(67)),(5,(22))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(-34)),(5,(-107)),(4,(-57)),(3,(-5))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(3,(21)),(2,(27))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(0,(-5))]
def row18 : List (ℕ × ℤ) := row18chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(18,row0),(17,row1),(16,row2),(15,row3),(14,row4),(13,row5),(12,row6),(11,row7),(10,row8),(9,row9),(8,row10),(7,row11),(6,row12),(5,row13),(4,row14),(3,row15),(2,row16),(1,row17),(0,row18)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 45 18 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 45 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 45 18 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 18 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 45 18 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 9814 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 9815 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L229
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L229

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L230

/-! Actual scalar-target leaf 230, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L230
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
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 44 17 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 44 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 44 17 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 17 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 44 17 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 7225 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 7225 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L230
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L230

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L231

/-! Actual scalar-target leaf 231, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L231
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(50,(-5)),(49,(6))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(49,(5)),(48,(15)),(47,(-2)),(46,(-21))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(47,(-10)),(46,(-32)),(45,(-33)),(44,(50)),(43,(30)),(42,(-6))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(46,(-5)),(45,(-14)),(44,(33)),(43,(73)),(42,(-10)),(41,(-89)),(40,(-1)),(39,(21))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(44,(17)),(43,(75)),(42,(62)),(41,(-41)),(40,(-74)),(39,(58)),(38,(29)),(37,(-78)),(36,(-25))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(42,(-12)),(41,(-95)),(40,(-220)),(39,(-89)),(38,(51)),(37,(45)),(36,(-13)),(35,(96)),(34,(98)),(33,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(40,(-21)),(39,(-22)),(38,(139)),(37,(164)),(36,(-50)),(35,(-72)),(34,(-2)),(33,(22)),(32,(-69)),(31,(12)),(30,(27))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(38,(36)),(37,(165)),(36,(229)),(35,(104)),(34,(216)),(33,(235)),(32,(-18)),(31,(-148)),(30,(-139)),(29,(-78)),(28,(-85)),(27,(-21))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(36,(-9)),(35,(-121)),(34,(-336)),(33,(-368)),(32,(-298)),(31,(-327)),(30,(-53)),(29,(133)),(28,(149)),(27,(90)),(26,(52)),(25,(37)),(24,(4))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(34,(-16)),(33,(-35)),(32,(9)),(31,(20)),(30,(-103)),(29,(-178)),(28,(-121)),(27,(-149)),(26,(45)),(25,(90)),(24,(105)),(23,(61)),(22,(10)),(21,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(32,(13)),(31,(82)),(30,(212)),(29,(397)),(28,(577)),(27,(685)),(26,(520)),(25,(250)),(24,(-24)),(23,(-205)),(22,(-119)),(21,(-137)),(20,(-60)),(19,(-7))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(30,(-3)),(29,(-29)),(28,(-106)),(27,(-242)),(26,(-355)),(25,(-282)),(24,(-211)),(23,(-41)),(22,(58)),(21,(97)),(20,(-3)),(19,(-45)),(18,(43)),(17,(12)),(16,(-1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-29)),(25,(-69)),(24,(-145)),(23,(-402)),(22,(-577)),(21,(-436)),(20,(-293)),(19,(-121)),(18,(49)),(17,(178)),(16,(82)),(15,(-1)),(14,(3))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(25,(3)),(24,(38)),(23,(122)),(22,(222)),(21,(404)),(20,(622)),(19,(450)),(18,(155)),(17,(137)),(16,(32)),(15,(-87)),(14,(-107)),(13,(-20)),(12,(-1))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(22,(-9)),(21,(-48)),(20,(-61)),(19,(-40)),(18,(-81)),(17,(-15)),(16,(263)),(15,(191)),(14,(-41)),(13,(-32)),(12,(16)),(11,(16)),(10,(-3))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(19,(7)),(18,(-8)),(17,(-104)),(16,(-188)),(15,(-197)),(14,(-316)),(13,(-378)),(12,(-86)),(11,(69)),(10,(41)),(9,(6)),(8,(3))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(16,(4)),(15,(55)),(14,(127)),(13,(108)),(12,(74)),(11,(156)),(10,(105)),(9,(-49)),(8,(-42)),(7,(-14)),(6,(-1))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(13,(-9)),(12,(-37)),(11,(-19)),(10,(59)),(9,(61)),(8,(1)),(7,(24)),(6,(29)),(5,(7))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(10,(5)),(9,(2)),(8,(-43)),(7,(-78)),(6,(-51)),(5,(-15)),(4,(-14)),(3,(-1))]
def row18 : List (ℕ × ℤ) := row18chunk0
def row19chunk0 : List (ℕ × ℤ) := [(7,(-1)),(6,(9)),(5,(30)),(4,(29)),(3,(10)),(2,(3))]
def row19 : List (ℕ × ℤ) := row19chunk0
def row20chunk0 : List (ℕ × ℤ) := [(3,(-5)),(2,(-7)),(1,(-3))]
def row20 : List (ℕ × ℤ) := row20chunk0
def row21chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row21 : List (ℕ × ℤ) := row21chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(21,row0),(20,row1),(19,row2),(18,row3),(17,row4),(16,row5),(15,row6),(14,row7),(13,row8),(12,row9),(11,row10),(10,row11),(9,row12),(8,row13),(7,row14),(6,row15),(5,row16),(4,row17),(3,row18),(2,row19),(1,row20),(0,row21)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 50 21 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 50 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 50 21 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 21 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 50 21 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 9873 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 9873 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L231
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L231
