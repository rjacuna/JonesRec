import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 474, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L474
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(91,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(89,(-1)),(88,(-1)),(87,(-1)),(86,(-1)),(85,(-1)),(84,(-1)),(83,(-1)),(82,(-1)),(81,(-1)),(80,(-1)),(79,(-1)),(77,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(86,(1)),(85,(1)),(84,(2)),(83,(2)),(82,(3)),(81,(3)),(80,(4)),(79,(4)),(78,(5)),(77,(5)),(76,(5)),(75,(5)),(74,(5)),(73,(4)),(72,(4)),(71,(3)),(70,(3)),(69,(2)),(68,(2)),(67,(1)),(66,(1)),(65,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(82,(-1)),(81,(-1)),(80,(-2)),(79,(-3)),(78,(-4)),(77,(-5)),(76,(-7)),(75,(-8)),(74,(-10)),(73,(-11)),(72,(-13)),(71,(-13)),(70,(-15)),(69,(-14)),(68,(-15)),(67,(-14)),(66,(-14)),(65,(-12)),(64,(-12)),(63,(-10)),(62,(-9)),(61,(-7)),(60,(-6)),(59,(-4)),(58,(-4)),(57,(-2)),(56,(-2)),(55,(-1)),(54,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(77,(1)),(76,(1)),(75,(2)),(74,(3)),(73,(5)),(72,(6)),(71,(9)),(70,(11)),(69,(14)),(68,(17)),(67,(20)),(66,(22)),(65,(26)),(64,(27)),(63,(29)),(62,(30)),(61,(31)),(60,(30)),(59,(30)),(58,(28)),(57,(26)),(56,(24)),(55,(21)),(54,(18)),(53,(16)),(52,(13)),(51,(10)),(50,(8)),(49,(6)),(48,(4)),(47,(3)),(46,(2))]
def row4chunk1 : List (ℕ × ℤ) := [(45,(1)),(44,(1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(71,(-1)),(70,(-1)),(69,(-2)),(68,(-3)),(67,(-5)),(66,(-7)),(65,(-10)),(64,(-12)),(63,(-17)),(62,(-20)),(61,(-25)),(60,(-28)),(59,(-34)),(58,(-36)),(57,(-41)),(56,(-43)),(55,(-46)),(54,(-46)),(53,(-48)),(52,(-45)),(51,(-46)),(50,(-42)),(49,(-40)),(48,(-35)),(47,(-33)),(46,(-27)),(45,(-24)),(44,(-19)),(43,(-16)),(42,(-12)),(41,(-10)),(40,(-6))]
def row5chunk1 : List (ℕ × ℤ) := [(39,(-5)),(38,(-3)),(37,(-2)),(36,(-1)),(35,(-1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(64,(1)),(63,(1)),(62,(2)),(61,(3)),(60,(5)),(59,(7)),(58,(10)),(57,(13)),(56,(17)),(55,(21)),(54,(26)),(53,(30)),(52,(36)),(51,(40)),(50,(44)),(49,(48)),(48,(51)),(47,(53)),(46,(54)),(45,(54)),(44,(53)),(43,(51)),(42,(48)),(41,(44)),(40,(40)),(39,(36)),(38,(30)),(37,(26)),(36,(21)),(35,(17)),(34,(13)),(33,(10))]
def row6chunk1 : List (ℕ × ℤ) := [(32,(7)),(31,(5)),(30,(3)),(29,(2)),(28,(1)),(27,(1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(56,(-1)),(55,(-1)),(54,(-2)),(53,(-3)),(52,(-5)),(51,(-6)),(50,(-10)),(49,(-12)),(48,(-16)),(47,(-19)),(46,(-24)),(45,(-27)),(44,(-33)),(43,(-35)),(42,(-40)),(41,(-42)),(40,(-46)),(39,(-45)),(38,(-48)),(37,(-46)),(36,(-46)),(35,(-43)),(34,(-41)),(33,(-36)),(32,(-34)),(31,(-28)),(30,(-25)),(29,(-20)),(28,(-17)),(27,(-12)),(26,(-10)),(25,(-7))]
def row7chunk1 : List (ℕ × ℤ) := [(24,(-5)),(23,(-3)),(22,(-2)),(21,(-1)),(20,(-1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(47,(1)),(46,(1)),(45,(2)),(44,(3)),(43,(4)),(42,(6)),(41,(8)),(40,(10)),(39,(13)),(38,(16)),(37,(18)),(36,(21)),(35,(24)),(34,(26)),(33,(28)),(32,(30)),(31,(30)),(30,(31)),(29,(30)),(28,(29)),(27,(27)),(26,(26)),(25,(22)),(24,(20)),(23,(17)),(22,(14)),(21,(11)),(20,(9)),(19,(6)),(18,(5)),(17,(3)),(16,(2))]
def row8chunk1 : List (ℕ × ℤ) := [(15,(1)),(14,(1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(37,(-1)),(36,(-1)),(35,(-2)),(34,(-2)),(33,(-4)),(32,(-4)),(31,(-6)),(30,(-7)),(29,(-9)),(28,(-10)),(27,(-12)),(26,(-12)),(25,(-14)),(24,(-14)),(23,(-15)),(22,(-14)),(21,(-15)),(20,(-13)),(19,(-13)),(18,(-11)),(17,(-10)),(16,(-8)),(15,(-7)),(14,(-5)),(13,(-4)),(12,(-3)),(11,(-2)),(10,(-1)),(9,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(26,(1)),(25,(1)),(24,(1)),(23,(2)),(22,(2)),(21,(3)),(20,(3)),(19,(4)),(18,(4)),(17,(5)),(16,(5)),(15,(5)),(14,(5)),(13,(5)),(12,(4)),(11,(4)),(10,(3)),(9,(3)),(8,(2)),(7,(2)),(6,(1)),(5,(1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(14,(-1)),(12,(-1)),(11,(-1)),(10,(-1)),(9,(-1)),(8,(-1)),(7,(-1)),(6,(-1)),(5,(-1)),(4,(-1)),(3,(-1)),(2,(-1))]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 91 12 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 91 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 91 12 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 12 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 91 12 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L474
