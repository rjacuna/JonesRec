import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 508, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L508
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(90,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(88,(-1)),(87,(-1)),(86,(-1)),(85,(-1)),(84,(-1)),(83,(-1)),(82,(-1)),(81,(-1)),(80,(-1)),(79,(-1)),(78,(-1)),(77,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(85,(1)),(84,(1)),(83,(2)),(82,(2)),(81,(3)),(80,(3)),(79,(4)),(78,(4)),(77,(5)),(76,(5)),(75,(6)),(74,(5)),(73,(5)),(72,(4)),(71,(4)),(70,(3)),(69,(3)),(68,(2)),(67,(2)),(66,(1)),(65,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(81,(-1)),(80,(-1)),(79,(-2)),(78,(-3)),(77,(-4)),(76,(-5)),(75,(-7)),(74,(-8)),(73,(-10)),(72,(-12)),(71,(-13)),(70,(-14)),(69,(-15)),(68,(-15)),(67,(-15)),(66,(-15)),(65,(-14)),(64,(-13)),(63,(-12)),(62,(-10)),(61,(-8)),(60,(-7)),(59,(-5)),(58,(-4)),(57,(-3)),(56,(-2)),(55,(-1)),(54,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(76,(1)),(75,(1)),(74,(2)),(73,(3)),(72,(5)),(71,(6)),(70,(9)),(69,(11)),(68,(15)),(67,(17)),(66,(21)),(65,(23)),(64,(27)),(63,(28)),(62,(31)),(61,(31)),(60,(33)),(59,(31)),(58,(31)),(57,(28)),(56,(27)),(55,(23)),(54,(21)),(53,(17)),(52,(15)),(51,(11)),(50,(9)),(49,(6)),(48,(5)),(47,(3)),(46,(2)),(45,(1))]
def row4chunk1 : List (ℕ × ℤ) := [(44,(1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(70,(-1)),(69,(-1)),(68,(-2)),(67,(-3)),(66,(-5)),(65,(-7)),(64,(-10)),(63,(-13)),(62,(-17)),(61,(-21)),(60,(-26)),(59,(-30)),(58,(-35)),(57,(-39)),(56,(-43)),(55,(-46)),(54,(-48)),(53,(-49)),(52,(-49)),(51,(-48)),(50,(-46)),(49,(-43)),(48,(-39)),(47,(-35)),(46,(-30)),(45,(-26)),(44,(-21)),(43,(-17)),(42,(-13)),(41,(-10)),(40,(-7)),(39,(-5))]
def row5chunk1 : List (ℕ × ℤ) := [(38,(-3)),(37,(-2)),(36,(-1)),(35,(-1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(63,(1)),(62,(1)),(61,(2)),(60,(3)),(59,(5)),(58,(7)),(57,(11)),(56,(13)),(55,(18)),(54,(22)),(53,(28)),(52,(32)),(51,(39)),(50,(42)),(49,(48)),(48,(51)),(47,(55)),(46,(55)),(45,(58)),(44,(55)),(43,(55)),(42,(51)),(41,(48)),(40,(42)),(39,(39)),(38,(32)),(37,(28)),(36,(22)),(35,(18)),(34,(13)),(33,(11)),(32,(7))]
def row6chunk1 : List (ℕ × ℤ) := [(31,(5)),(30,(3)),(29,(2)),(28,(1)),(27,(1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(55,(-1)),(54,(-1)),(53,(-2)),(52,(-3)),(51,(-5)),(50,(-7)),(49,(-10)),(48,(-13)),(47,(-17)),(46,(-21)),(45,(-26)),(44,(-30)),(43,(-35)),(42,(-39)),(41,(-43)),(40,(-46)),(39,(-48)),(38,(-49)),(37,(-49)),(36,(-48)),(35,(-46)),(34,(-43)),(33,(-39)),(32,(-35)),(31,(-30)),(30,(-26)),(29,(-21)),(28,(-17)),(27,(-13)),(26,(-10)),(25,(-7)),(24,(-5))]
def row7chunk1 : List (ℕ × ℤ) := [(23,(-3)),(22,(-2)),(21,(-1)),(20,(-1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(46,(1)),(45,(1)),(44,(2)),(43,(3)),(42,(5)),(41,(6)),(40,(9)),(39,(11)),(38,(15)),(37,(17)),(36,(21)),(35,(23)),(34,(27)),(33,(28)),(32,(31)),(31,(31)),(30,(33)),(29,(31)),(28,(31)),(27,(28)),(26,(27)),(25,(23)),(24,(21)),(23,(17)),(22,(15)),(21,(11)),(20,(9)),(19,(6)),(18,(5)),(17,(3)),(16,(2)),(15,(1))]
def row8chunk1 : List (ℕ × ℤ) := [(14,(1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(36,(-1)),(35,(-1)),(34,(-2)),(33,(-3)),(32,(-4)),(31,(-5)),(30,(-7)),(29,(-8)),(28,(-10)),(27,(-12)),(26,(-13)),(25,(-14)),(24,(-15)),(23,(-15)),(22,(-15)),(21,(-15)),(20,(-14)),(19,(-13)),(18,(-12)),(17,(-10)),(16,(-8)),(15,(-7)),(14,(-5)),(13,(-4)),(12,(-3)),(11,(-2)),(10,(-1)),(9,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(25,(1)),(24,(1)),(23,(2)),(22,(2)),(21,(3)),(20,(3)),(19,(4)),(18,(4)),(17,(5)),(16,(5)),(15,(6)),(14,(5)),(13,(5)),(12,(4)),(11,(4)),(10,(3)),(9,(3)),(8,(2)),(7,(2)),(6,(1)),(5,(1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(13,(-1)),(12,(-1)),(11,(-1)),(10,(-1)),(9,(-1)),(8,(-1)),(7,(-1)),(6,(-1)),(5,(-1)),(4,(-1)),(3,(-1)),(2,(-1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(0,(1))]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 90 12 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 90 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 90 12 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 12 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 90 12 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L508
