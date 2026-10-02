import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 440, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L440
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(92,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(90,(1)),(89,(1)),(88,(1)),(87,(1)),(86,(1)),(85,(1)),(84,(1)),(83,(1)),(82,(1)),(81,(1)),(79,(1)),(78,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(87,(-1)),(86,(-1)),(85,(-2)),(84,(-2)),(83,(-3)),(82,(-3)),(81,(-4)),(80,(-4)),(79,(-5)),(78,(-4)),(77,(-5)),(76,(-5)),(75,(-5)),(74,(-4)),(73,(-4)),(72,(-3)),(71,(-3)),(70,(-2)),(69,(-2)),(68,(-2)),(67,(-1)),(65,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(83,(1)),(82,(1)),(81,(2)),(80,(3)),(79,(4)),(78,(5)),(77,(7)),(76,(8)),(75,(9)),(74,(11)),(73,(12)),(72,(13)),(71,(14)),(70,(14)),(69,(14)),(68,(14)),(67,(13)),(66,(13)),(65,(12)),(64,(10)),(63,(9)),(62,(8)),(61,(6)),(60,(5)),(59,(4)),(58,(3)),(57,(2)),(56,(1)),(55,(1)),(54,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(78,(-1)),(77,(-1)),(76,(-2)),(75,(-3)),(74,(-5)),(73,(-6)),(72,(-9)),(71,(-10)),(70,(-14)),(69,(-16)),(68,(-19)),(67,(-21)),(66,(-25)),(65,(-25)),(64,(-28)),(63,(-29)),(62,(-30)),(61,(-29)),(60,(-30)),(59,(-27)),(58,(-27)),(57,(-24)),(56,(-22)),(55,(-19)),(54,(-17)),(53,(-13)),(52,(-12)),(51,(-9)),(50,(-7)),(49,(-5)),(48,(-4)),(47,(-2))]
def row4chunk1 : List (ℕ × ℤ) := [(46,(-2)),(45,(-1)),(44,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(72,(1)),(71,(1)),(70,(2)),(69,(3)),(68,(5)),(67,(7)),(66,(9)),(65,(12)),(64,(16)),(63,(19)),(62,(23)),(61,(27)),(60,(31)),(59,(35)),(58,(38)),(57,(41)),(56,(44)),(55,(45)),(54,(45)),(53,(46)),(52,(45)),(51,(42)),(50,(40)),(49,(37)),(48,(33)),(47,(30)),(46,(25)),(45,(21)),(44,(18)),(43,(14)),(42,(11)),(41,(9))]
def row5chunk1 : List (ℕ × ℤ) := [(40,(6)),(39,(4)),(38,(3)),(37,(2)),(36,(1)),(35,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(65,(-1)),(64,(-1)),(63,(-2)),(62,(-3)),(61,(-5)),(60,(-6)),(59,(-10)),(58,(-12)),(57,(-16)),(56,(-19)),(55,(-24)),(54,(-28)),(53,(-34)),(52,(-36)),(51,(-42)),(50,(-45)),(49,(-49)),(48,(-50)),(47,(-53)),(46,(-52)),(45,(-53)),(44,(-50)),(43,(-49)),(42,(-45)),(41,(-42)),(40,(-36)),(39,(-34)),(38,(-28)),(37,(-24)),(36,(-19)),(35,(-16)),(34,(-12))]
def row6chunk1 : List (ℕ × ℤ) := [(33,(-10)),(32,(-6)),(31,(-5)),(30,(-3)),(29,(-2)),(28,(-1)),(27,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(57,(1)),(56,(1)),(55,(2)),(54,(3)),(53,(4)),(52,(6)),(51,(9)),(50,(11)),(49,(14)),(48,(18)),(47,(21)),(46,(25)),(45,(30)),(44,(33)),(43,(37)),(42,(40)),(41,(42)),(40,(45)),(39,(46)),(38,(45)),(37,(45)),(36,(44)),(35,(41)),(34,(38)),(33,(35)),(32,(31)),(31,(27)),(30,(23)),(29,(19)),(28,(16)),(27,(12)),(26,(9))]
def row7chunk1 : List (ℕ × ℤ) := [(25,(7)),(24,(5)),(23,(3)),(22,(2)),(21,(1)),(20,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(48,(-1)),(47,(-1)),(46,(-2)),(45,(-2)),(44,(-4)),(43,(-5)),(42,(-7)),(41,(-9)),(40,(-12)),(39,(-13)),(38,(-17)),(37,(-19)),(36,(-22)),(35,(-24)),(34,(-27)),(33,(-27)),(32,(-30)),(31,(-29)),(30,(-30)),(29,(-29)),(28,(-28)),(27,(-25)),(26,(-25)),(25,(-21)),(24,(-19)),(23,(-16)),(22,(-14)),(21,(-10)),(20,(-9)),(19,(-6)),(18,(-5)),(17,(-3))]
def row8chunk1 : List (ℕ × ℤ) := [(16,(-2)),(15,(-1)),(14,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(38,(1)),(37,(1)),(36,(1)),(35,(2)),(34,(3)),(33,(4)),(32,(5)),(31,(6)),(30,(8)),(29,(9)),(28,(10)),(27,(12)),(26,(13)),(25,(13)),(24,(14)),(23,(14)),(22,(14)),(21,(14)),(20,(13)),(19,(12)),(18,(11)),(17,(9)),(16,(8)),(15,(7)),(14,(5)),(13,(4)),(12,(3)),(11,(2)),(10,(1)),(9,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(27,(-1)),(25,(-1)),(24,(-2)),(23,(-2)),(22,(-2)),(21,(-3)),(20,(-3)),(19,(-4)),(18,(-4)),(17,(-5)),(16,(-5)),(15,(-5)),(14,(-4)),(13,(-5)),(12,(-4)),(11,(-4)),(10,(-3)),(9,(-3)),(8,(-2)),(7,(-2)),(6,(-1)),(5,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(14,(1)),(13,(1)),(11,(1)),(10,(1)),(9,(1)),(8,(1)),(7,(1)),(6,(1)),(5,(1)),(4,(1)),(3,(1)),(2,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(12,row0),(11,row1),(10,row2),(9,row3),(8,row4),(7,row5),(6,row6),(5,row7),(4,row8),(3,row9),(2,row10),(1,row11),(0,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 92 12 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 92 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 92 12 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 12 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 92 12 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L440
