import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 371, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L371
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(126,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(124,(-1)),(123,(-1)),(122,(-1)),(121,(-1)),(120,(-1)),(119,(-1)),(118,(-1)),(117,(-1)),(115,(-1)),(114,(-1)),(113,(-1)),(112,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(121,(1)),(120,(1)),(119,(2)),(118,(2)),(117,(3)),(116,(3)),(115,(4)),(114,(3)),(113,(4)),(112,(4)),(111,(5)),(110,(5)),(109,(5)),(108,(4)),(107,(4)),(106,(4)),(105,(3)),(104,(2)),(103,(2)),(102,(1)),(101,(2)),(100,(1)),(99,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(117,(-1)),(116,(-1)),(115,(-2)),(114,(-3)),(113,(-4)),(112,(-5)),(111,(-6)),(110,(-7)),(109,(-8)),(108,(-10)),(107,(-11)),(106,(-12)),(105,(-13)),(104,(-14)),(103,(-14)),(102,(-14)),(101,(-13)),(100,(-12)),(99,(-12)),(98,(-11)),(97,(-10)),(96,(-8)),(95,(-7)),(94,(-6)),(93,(-5)),(92,(-4)),(91,(-2)),(90,(-2)),(89,(-1)),(88,(-1)),(87,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(112,(1)),(111,(1)),(110,(2)),(109,(3)),(108,(5)),(107,(5)),(106,(8)),(105,(9)),(104,(12)),(103,(14)),(102,(17)),(101,(19)),(100,(23)),(99,(24)),(98,(26)),(97,(27)),(96,(29)),(95,(28)),(94,(29)),(93,(27)),(92,(27)),(91,(25)),(90,(24)),(89,(20)),(88,(19)),(87,(15)),(86,(14)),(85,(11)),(84,(9)),(83,(6)),(82,(5)),(81,(4))]
def row4chunk1 : List (ℕ × ℤ) := [(80,(3)),(79,(2)),(78,(1)),(76,(1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(106,(-1)),(105,(-1)),(104,(-2)),(103,(-3)),(102,(-4)),(101,(-6)),(100,(-8)),(99,(-10)),(98,(-13)),(97,(-17)),(96,(-20)),(95,(-24)),(94,(-28)),(93,(-31)),(92,(-35)),(91,(-38)),(90,(-40)),(89,(-42)),(88,(-44)),(87,(-44)),(86,(-44)),(85,(-43)),(84,(-41)),(83,(-39)),(82,(-36)),(81,(-32)),(80,(-28)),(79,(-25)),(78,(-21)),(77,(-18)),(76,(-14)),(75,(-11))]
def row5chunk1 : List (ℕ × ℤ) := [(74,(-9)),(73,(-7)),(72,(-5)),(71,(-3)),(70,(-2)),(69,(-1)),(68,(-1)),(67,(-1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(99,(1)),(98,(1)),(97,(2)),(96,(2)),(95,(4)),(94,(5)),(93,(8)),(92,(10)),(91,(13)),(90,(16)),(89,(21)),(88,(24)),(87,(29)),(86,(32)),(85,(37)),(84,(40)),(83,(45)),(82,(46)),(81,(50)),(80,(50)),(79,(52)),(78,(50)),(77,(50)),(76,(46)),(75,(45)),(74,(40)),(73,(37)),(72,(32)),(71,(29)),(70,(24)),(69,(21)),(68,(16))]
def row6chunk1 : List (ℕ × ℤ) := [(67,(13)),(66,(10)),(65,(8)),(64,(5)),(63,(4)),(62,(2)),(61,(2)),(60,(1)),(59,(1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(91,(-1)),(90,(-1)),(89,(-1)),(88,(-2)),(87,(-3)),(86,(-5)),(85,(-7)),(84,(-9)),(83,(-11)),(82,(-14)),(81,(-18)),(80,(-21)),(79,(-25)),(78,(-28)),(77,(-32)),(76,(-36)),(75,(-39)),(74,(-41)),(73,(-43)),(72,(-44)),(71,(-44)),(70,(-44)),(69,(-42)),(68,(-40)),(67,(-38)),(66,(-35)),(65,(-31)),(64,(-28)),(63,(-24)),(62,(-20)),(61,(-17)),(60,(-13))]
def row7chunk1 : List (ℕ × ℤ) := [(59,(-10)),(58,(-8)),(57,(-6)),(56,(-4)),(55,(-3)),(54,(-2)),(53,(-1)),(52,(-1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(82,(1)),(80,(1)),(79,(2)),(78,(3)),(77,(4)),(76,(5)),(75,(6)),(74,(9)),(73,(11)),(72,(14)),(71,(15)),(70,(19)),(69,(20)),(68,(24)),(67,(25)),(66,(27)),(65,(27)),(64,(29)),(63,(28)),(62,(29)),(61,(27)),(60,(26)),(59,(24)),(58,(23)),(57,(19)),(56,(17)),(55,(14)),(54,(12)),(53,(9)),(52,(8)),(51,(5)),(50,(5))]
def row8chunk1 : List (ℕ × ℤ) := [(49,(3)),(48,(2)),(47,(1)),(46,(1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(71,(-1)),(70,(-1)),(69,(-1)),(68,(-2)),(67,(-2)),(66,(-4)),(65,(-5)),(64,(-6)),(63,(-7)),(62,(-8)),(61,(-10)),(60,(-11)),(59,(-12)),(58,(-12)),(57,(-13)),(56,(-14)),(55,(-14)),(54,(-14)),(53,(-13)),(52,(-12)),(51,(-11)),(50,(-10)),(49,(-8)),(48,(-7)),(47,(-6)),(46,(-5)),(45,(-4)),(44,(-3)),(43,(-2)),(42,(-1)),(41,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(59,(1)),(58,(1)),(57,(2)),(56,(1)),(55,(2)),(54,(2)),(53,(3)),(52,(4)),(51,(4)),(50,(4)),(49,(5)),(48,(5)),(47,(5)),(46,(4)),(45,(4)),(44,(3)),(43,(4)),(42,(3)),(41,(3)),(40,(2)),(39,(2)),(38,(1)),(37,(1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(46,(-1)),(45,(-1)),(44,(-1)),(43,(-1)),(41,(-1)),(40,(-1)),(39,(-1)),(38,(-1)),(37,(-1)),(36,(-1)),(35,(-1)),(34,(-1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(32,(1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(15,row0),(14,row1),(13,row2),(12,row3),(11,row4),(10,row5),(9,row6),(8,row7),(7,row8),(6,row9),(5,row10),(4,row11),(3,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 126 15 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 126 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 126 15 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 15 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 126 15 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 2048 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2048 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L371
