import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 406, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L406
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(94,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(92,(1)),(91,(1)),(90,(1)),(89,(1)),(88,(1)),(87,(1)),(86,(1)),(85,(1)),(84,(1)),(82,(1)),(81,(1)),(80,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(89,(-1)),(88,(-1)),(87,(-2)),(86,(-2)),(85,(-3)),(84,(-3)),(83,(-4)),(82,(-4)),(81,(-4)),(80,(-4)),(79,(-5)),(78,(-5)),(77,(-5)),(76,(-4)),(75,(-4)),(74,(-3)),(73,(-3)),(72,(-3)),(71,(-2)),(70,(-1)),(69,(-1)),(68,(-1)),(67,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(85,(1)),(84,(1)),(83,(2)),(82,(3)),(81,(4)),(80,(5)),(79,(7)),(78,(7)),(77,(9)),(76,(10)),(75,(12)),(74,(12)),(73,(14)),(72,(13)),(71,(14)),(70,(14)),(69,(14)),(68,(12)),(67,(12)),(66,(10)),(65,(10)),(64,(8)),(63,(7)),(62,(5)),(61,(4)),(60,(3)),(59,(3)),(58,(2)),(57,(1)),(55,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(80,(-1)),(79,(-1)),(78,(-2)),(77,(-3)),(76,(-5)),(75,(-6)),(74,(-8)),(73,(-10)),(72,(-13)),(71,(-15)),(70,(-18)),(69,(-20)),(68,(-23)),(67,(-25)),(66,(-27)),(65,(-28)),(64,(-29)),(63,(-29)),(62,(-29)),(61,(-28)),(60,(-27)),(59,(-24)),(58,(-22)),(57,(-20)),(56,(-18)),(55,(-15)),(54,(-12)),(53,(-10)),(52,(-8)),(51,(-6)),(50,(-5)),(49,(-3))]
def row4chunk1 : List (ℕ × ℤ) := [(48,(-2)),(47,(-1)),(46,(-1)),(45,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(74,(1)),(73,(1)),(72,(2)),(71,(3)),(70,(5)),(69,(6)),(68,(9)),(67,(11)),(66,(15)),(65,(17)),(64,(22)),(63,(25)),(62,(30)),(61,(32)),(60,(37)),(59,(39)),(58,(43)),(57,(43)),(56,(45)),(55,(44)),(54,(45)),(53,(42)),(52,(41)),(51,(37)),(50,(35)),(49,(30)),(48,(28)),(47,(23)),(46,(20)),(45,(15)),(44,(13)),(43,(10))]
def row5chunk1 : List (ℕ × ℤ) := [(42,(8)),(41,(5)),(40,(4)),(39,(2)),(38,(2)),(37,(1)),(36,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(67,(-1)),(66,(-1)),(65,(-2)),(64,(-3)),(63,(-4)),(62,(-6)),(61,(-9)),(60,(-11)),(59,(-14)),(58,(-18)),(57,(-22)),(56,(-26)),(55,(-31)),(54,(-35)),(53,(-39)),(52,(-43)),(51,(-46)),(50,(-49)),(49,(-51)),(48,(-51)),(47,(-51)),(46,(-51)),(45,(-49)),(44,(-46)),(43,(-43)),(42,(-39)),(41,(-35)),(40,(-31)),(39,(-26)),(38,(-22)),(37,(-18)),(36,(-14))]
def row6chunk1 : List (ℕ × ℤ) := [(35,(-11)),(34,(-9)),(33,(-6)),(32,(-4)),(31,(-3)),(30,(-2)),(29,(-1)),(28,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(59,(1)),(58,(1)),(57,(2)),(56,(2)),(55,(4)),(54,(5)),(53,(8)),(52,(10)),(51,(13)),(50,(15)),(49,(20)),(48,(23)),(47,(28)),(46,(30)),(45,(35)),(44,(37)),(43,(41)),(42,(42)),(41,(45)),(40,(44)),(39,(45)),(38,(43)),(37,(43)),(36,(39)),(35,(37)),(34,(32)),(33,(30)),(32,(25)),(31,(22)),(30,(17)),(29,(15)),(28,(11))]
def row7chunk1 : List (ℕ × ℤ) := [(27,(9)),(26,(6)),(25,(5)),(24,(3)),(23,(2)),(22,(1)),(21,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(50,(-1)),(49,(-1)),(48,(-1)),(47,(-2)),(46,(-3)),(45,(-5)),(44,(-6)),(43,(-8)),(42,(-10)),(41,(-12)),(40,(-15)),(39,(-18)),(38,(-20)),(37,(-22)),(36,(-24)),(35,(-27)),(34,(-28)),(33,(-29)),(32,(-29)),(31,(-29)),(30,(-28)),(29,(-27)),(28,(-25)),(27,(-23)),(26,(-20)),(25,(-18)),(24,(-15)),(23,(-13)),(22,(-10)),(21,(-8)),(20,(-6)),(19,(-5))]
def row8chunk1 : List (ℕ × ℤ) := [(18,(-3)),(17,(-2)),(16,(-1)),(15,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(40,(1)),(38,(1)),(37,(2)),(36,(3)),(35,(3)),(34,(4)),(33,(5)),(32,(7)),(31,(8)),(30,(10)),(29,(10)),(28,(12)),(27,(12)),(26,(14)),(25,(14)),(24,(14)),(23,(13)),(22,(14)),(21,(12)),(20,(12)),(19,(10)),(18,(9)),(17,(7)),(16,(7)),(15,(5)),(14,(4)),(13,(3)),(12,(2)),(11,(1)),(10,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(28,(-1)),(27,(-1)),(26,(-1)),(25,(-1)),(24,(-2)),(23,(-3)),(22,(-3)),(21,(-3)),(20,(-4)),(19,(-4)),(18,(-5)),(17,(-5)),(16,(-5)),(15,(-4)),(14,(-4)),(13,(-4)),(12,(-4)),(11,(-3)),(10,(-3)),(9,(-2)),(8,(-2)),(7,(-1)),(6,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(15,(1)),(14,(1)),(13,(1)),(11,(1)),(10,(1)),(9,(1)),(8,(1)),(7,(1)),(6,(1)),(5,(1)),(4,(1)),(3,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(1,(-1))]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 94 12 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 94 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 94 12 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 12 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 94 12 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L406
