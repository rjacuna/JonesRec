import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 337, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L337
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(155,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(153,(1)),(152,(1)),(151,(1)),(150,(1)),(149,(1)),(148,(1)),(147,(1)),(145,(1)),(144,(1)),(143,(1)),(142,(1)),(141,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(150,(-1)),(149,(-1)),(148,(-2)),(147,(-2)),(146,(-3)),(145,(-3)),(144,(-3)),(143,(-3)),(142,(-4)),(141,(-4)),(140,(-5)),(139,(-5)),(138,(-5)),(137,(-5)),(136,(-4)),(135,(-3)),(134,(-3)),(133,(-2)),(132,(-2)),(131,(-2)),(130,(-2)),(129,(-1)),(128,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(146,(1)),(145,(1)),(144,(2)),(143,(3)),(142,(4)),(141,(4)),(140,(6)),(139,(6)),(138,(8)),(137,(9)),(136,(11)),(135,(12)),(134,(14)),(133,(13)),(132,(14)),(131,(13)),(130,(13)),(129,(12)),(128,(12)),(127,(11)),(126,(11)),(125,(9)),(124,(8)),(123,(6)),(122,(5)),(121,(3)),(120,(3)),(119,(2)),(118,(2)),(117,(1)),(116,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(141,(-1)),(140,(-1)),(139,(-2)),(138,(-3)),(137,(-4)),(136,(-5)),(135,(-7)),(134,(-8)),(133,(-11)),(132,(-14)),(131,(-16)),(130,(-19)),(129,(-22)),(128,(-23)),(127,(-25)),(126,(-26)),(125,(-27)),(124,(-28)),(123,(-29)),(122,(-28)),(121,(-28)),(120,(-26)),(119,(-24)),(118,(-21)),(117,(-19)),(116,(-16)),(115,(-14)),(114,(-12)),(113,(-10)),(112,(-8)),(111,(-6)),(110,(-4))]
def row4chunk1 : List (ℕ × ℤ) := [(109,(-3)),(108,(-2)),(107,(-1)),(106,(-1)),(105,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(135,(1)),(134,(1)),(133,(2)),(132,(2)),(131,(4)),(130,(5)),(129,(7)),(128,(9)),(127,(13)),(126,(15)),(125,(20)),(124,(22)),(123,(26)),(122,(29)),(121,(33)),(120,(35)),(119,(40)),(118,(41)),(117,(44)),(116,(44)),(115,(45)),(114,(42)),(113,(42)),(112,(38)),(111,(37)),(110,(33)),(109,(31)),(108,(26)),(107,(24)),(106,(19)),(105,(16)),(104,(12))]
def row5chunk1 : List (ℕ × ℤ) := [(103,(10)),(102,(7)),(101,(6)),(100,(4)),(99,(3)),(98,(2)),(97,(1)),(95,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(128,(-1)),(127,(-1)),(126,(-1)),(125,(-2)),(124,(-3)),(123,(-5)),(122,(-7)),(121,(-9)),(120,(-12)),(119,(-15)),(118,(-18)),(117,(-22)),(116,(-26)),(115,(-30)),(114,(-35)),(113,(-39)),(112,(-43)),(111,(-46)),(110,(-48)),(109,(-49)),(108,(-50)),(107,(-50)),(106,(-49)),(105,(-48)),(104,(-46)),(103,(-43)),(102,(-39)),(101,(-35)),(100,(-30)),(99,(-26)),(98,(-22)),(97,(-18))]
def row6chunk1 : List (ℕ × ℤ) := [(96,(-15)),(95,(-12)),(94,(-9)),(93,(-7)),(92,(-5)),(91,(-3)),(90,(-2)),(89,(-1)),(88,(-1)),(87,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(120,(1)),(118,(1)),(117,(2)),(116,(3)),(115,(4)),(114,(6)),(113,(7)),(112,(10)),(111,(12)),(110,(16)),(109,(19)),(108,(24)),(107,(26)),(106,(31)),(105,(33)),(104,(37)),(103,(38)),(102,(42)),(101,(42)),(100,(45)),(99,(44)),(98,(44)),(97,(41)),(96,(40)),(95,(35)),(94,(33)),(93,(29)),(92,(26)),(91,(22)),(90,(20)),(89,(15)),(88,(13))]
def row7chunk1 : List (ℕ × ℤ) := [(87,(9)),(86,(7)),(85,(5)),(84,(4)),(83,(2)),(82,(2)),(81,(1)),(80,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(110,(-1)),(109,(-1)),(108,(-1)),(107,(-2)),(106,(-3)),(105,(-4)),(104,(-6)),(103,(-8)),(102,(-10)),(101,(-12)),(100,(-14)),(99,(-16)),(98,(-19)),(97,(-21)),(96,(-24)),(95,(-26)),(94,(-28)),(93,(-28)),(92,(-29)),(91,(-28)),(90,(-27)),(89,(-26)),(88,(-25)),(87,(-23)),(86,(-22)),(85,(-19)),(84,(-16)),(83,(-14)),(82,(-11)),(81,(-8)),(80,(-7)),(79,(-5))]
def row8chunk1 : List (ℕ × ℤ) := [(78,(-4)),(77,(-3)),(76,(-2)),(75,(-1)),(74,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(99,(1)),(98,(1)),(97,(2)),(96,(2)),(95,(3)),(94,(3)),(93,(5)),(92,(6)),(91,(8)),(90,(9)),(89,(11)),(88,(11)),(87,(12)),(86,(12)),(85,(13)),(84,(13)),(83,(14)),(82,(13)),(81,(14)),(80,(12)),(79,(11)),(78,(9)),(77,(8)),(76,(6)),(75,(6)),(74,(4)),(73,(4)),(72,(3)),(71,(2)),(70,(1)),(69,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(87,(-1)),(86,(-1)),(85,(-2)),(84,(-2)),(83,(-2)),(82,(-2)),(81,(-3)),(80,(-3)),(79,(-4)),(78,(-5)),(77,(-5)),(76,(-5)),(75,(-5)),(74,(-4)),(73,(-4)),(72,(-3)),(71,(-3)),(70,(-3)),(69,(-3)),(68,(-2)),(67,(-2)),(66,(-1)),(65,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(74,(1)),(73,(1)),(72,(1)),(71,(1)),(70,(1)),(68,(1)),(67,(1)),(66,(1)),(65,(1)),(64,(1)),(63,(1)),(62,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(60,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(18,row0),(17,row1),(16,row2),(15,row3),(14,row4),(13,row5),(12,row6),(11,row7),(10,row8),(9,row9),(8,row10),(7,row11),(6,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 155 18 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 155 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 155 18 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 18 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 155 18 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L337
