import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 303, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L303
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(181,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(179,(-1)),(178,(-1)),(177,(-1)),(176,(-1)),(175,(-1)),(174,(-1)),(172,(-1)),(171,(-1)),(170,(-1)),(169,(-1)),(168,(-1)),(167,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(176,(1)),(175,(1)),(174,(2)),(173,(2)),(172,(3)),(171,(2)),(170,(3)),(169,(3)),(168,(4)),(167,(4)),(166,(5)),(165,(6)),(164,(5)),(163,(4)),(162,(4)),(161,(3)),(160,(3)),(159,(2)),(158,(3)),(157,(2)),(156,(2)),(155,(1)),(154,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(172,(-1)),(171,(-1)),(170,(-2)),(169,(-3)),(168,(-3)),(167,(-4)),(166,(-5)),(165,(-6)),(164,(-7)),(163,(-10)),(162,(-11)),(161,(-12)),(160,(-13)),(159,(-13)),(158,(-13)),(157,(-12)),(156,(-13)),(155,(-13)),(154,(-13)),(153,(-12)),(152,(-11)),(151,(-10)),(150,(-7)),(149,(-6)),(148,(-5)),(147,(-4)),(146,(-3)),(145,(-3)),(144,(-2)),(143,(-1)),(142,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(167,(1)),(166,(1)),(165,(2)),(164,(2)),(163,(4)),(162,(4)),(161,(6)),(160,(8)),(159,(11)),(158,(13)),(157,(16)),(156,(18)),(155,(20)),(154,(21)),(153,(24)),(152,(25)),(151,(28)),(150,(28)),(149,(31)),(148,(28)),(147,(28)),(146,(25)),(145,(24)),(144,(21)),(143,(20)),(142,(18)),(141,(16)),(140,(13)),(139,(11)),(138,(8)),(137,(6)),(136,(4))]
def row4chunk1 : List (ℕ × ℤ) := [(135,(4)),(134,(2)),(133,(2)),(132,(1)),(131,(1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(161,(-1)),(160,(-1)),(159,(-1)),(158,(-2)),(157,(-3)),(156,(-5)),(155,(-6)),(154,(-9)),(153,(-12)),(152,(-14)),(151,(-17)),(150,(-20)),(149,(-24)),(148,(-27)),(147,(-32)),(146,(-36)),(145,(-39)),(144,(-41)),(143,(-42)),(142,(-43)),(141,(-42)),(140,(-43)),(139,(-42)),(138,(-41)),(137,(-39)),(136,(-36)),(135,(-32)),(134,(-27)),(133,(-24)),(132,(-20)),(131,(-17)),(130,(-14))]
def row5chunk1 : List (ℕ × ℤ) := [(129,(-12)),(128,(-9)),(127,(-6)),(126,(-5)),(125,(-3)),(124,(-2)),(123,(-1)),(122,(-1)),(121,(-1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(154,(1)),(152,(1)),(151,(2)),(150,(3)),(149,(4)),(148,(6)),(147,(8)),(146,(10)),(145,(12)),(144,(17)),(143,(20)),(142,(26)),(141,(28)),(140,(34)),(139,(36)),(138,(40)),(137,(42)),(136,(47)),(135,(48)),(134,(51)),(133,(52)),(132,(51)),(131,(48)),(130,(47)),(129,(42)),(128,(40)),(127,(36)),(126,(34)),(125,(28)),(124,(26)),(123,(20)),(122,(17))]
def row6chunk1 : List (ℕ × ℤ) := [(121,(12)),(120,(10)),(119,(8)),(118,(6)),(117,(4)),(116,(3)),(115,(2)),(114,(1)),(112,(1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(145,(-1)),(144,(-1)),(143,(-1)),(142,(-2)),(141,(-3)),(140,(-5)),(139,(-6)),(138,(-9)),(137,(-12)),(136,(-14)),(135,(-17)),(134,(-20)),(133,(-24)),(132,(-27)),(131,(-32)),(130,(-36)),(129,(-39)),(128,(-41)),(127,(-42)),(126,(-43)),(125,(-42)),(124,(-43)),(123,(-42)),(122,(-41)),(121,(-39)),(120,(-36)),(119,(-32)),(118,(-27)),(117,(-24)),(116,(-20)),(115,(-17)),(114,(-14))]
def row7chunk1 : List (ℕ × ℤ) := [(113,(-12)),(112,(-9)),(111,(-6)),(110,(-5)),(109,(-3)),(108,(-2)),(107,(-1)),(106,(-1)),(105,(-1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(135,(1)),(134,(1)),(133,(2)),(132,(2)),(131,(4)),(130,(4)),(129,(6)),(128,(8)),(127,(11)),(126,(13)),(125,(16)),(124,(18)),(123,(20)),(122,(21)),(121,(24)),(120,(25)),(119,(28)),(118,(28)),(117,(31)),(116,(28)),(115,(28)),(114,(25)),(113,(24)),(112,(21)),(111,(20)),(110,(18)),(109,(16)),(108,(13)),(107,(11)),(106,(8)),(105,(6)),(104,(4))]
def row8chunk1 : List (ℕ × ℤ) := [(103,(4)),(102,(2)),(101,(2)),(100,(1)),(99,(1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(124,(-1)),(123,(-1)),(122,(-2)),(121,(-3)),(120,(-3)),(119,(-4)),(118,(-5)),(117,(-6)),(116,(-7)),(115,(-10)),(114,(-11)),(113,(-12)),(112,(-13)),(111,(-13)),(110,(-13)),(109,(-12)),(108,(-13)),(107,(-13)),(106,(-13)),(105,(-12)),(104,(-11)),(103,(-10)),(102,(-7)),(101,(-6)),(100,(-5)),(99,(-4)),(98,(-3)),(97,(-3)),(96,(-2)),(95,(-1)),(94,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(112,(1)),(111,(1)),(110,(2)),(109,(2)),(108,(3)),(107,(2)),(106,(3)),(105,(3)),(104,(4)),(103,(4)),(102,(5)),(101,(6)),(100,(5)),(99,(4)),(98,(4)),(97,(3)),(96,(3)),(95,(2)),(94,(3)),(93,(2)),(92,(2)),(91,(1)),(90,(1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(99,(-1)),(98,(-1)),(97,(-1)),(96,(-1)),(95,(-1)),(94,(-1)),(92,(-1)),(91,(-1)),(90,(-1)),(89,(-1)),(88,(-1)),(87,(-1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(85,(1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(21,row0),(20,row1),(19,row2),(18,row3),(17,row4),(16,row5),(15,row6),(14,row7),(13,row8),(12,row9),(11,row10),(10,row11),(9,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 181 21 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 181 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 181 21 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 21 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 181 21 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L303
