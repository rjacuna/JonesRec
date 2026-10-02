import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 269, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L269
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(205,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(203,(1)),(202,(1)),(201,(1)),(200,(1)),(199,(1)),(197,(1)),(196,(1)),(195,(1)),(194,(1)),(193,(1)),(192,(1)),(191,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(200,(-1)),(199,(-1)),(198,(-2)),(197,(-2)),(196,(-2)),(195,(-2)),(194,(-3)),(193,(-3)),(192,(-4)),(191,(-5)),(190,(-5)),(189,(-5)),(188,(-5)),(187,(-4)),(186,(-4)),(185,(-3)),(184,(-3)),(183,(-3)),(182,(-3)),(181,(-2)),(180,(-2)),(179,(-1)),(178,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(196,(1)),(195,(1)),(194,(2)),(193,(2)),(192,(3)),(191,(3)),(190,(5)),(189,(6)),(188,(8)),(187,(9)),(186,(11)),(185,(11)),(184,(12)),(183,(12)),(182,(13)),(181,(13)),(180,(14)),(179,(13)),(178,(14)),(177,(12)),(176,(11)),(175,(9)),(174,(8)),(173,(6)),(172,(6)),(171,(4)),(170,(4)),(169,(3)),(168,(2)),(167,(1)),(166,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(191,(-1)),(190,(-1)),(189,(-1)),(188,(-2)),(187,(-3)),(186,(-4)),(185,(-6)),(184,(-8)),(183,(-10)),(182,(-12)),(181,(-14)),(180,(-16)),(179,(-19)),(178,(-21)),(177,(-24)),(176,(-26)),(175,(-28)),(174,(-28)),(173,(-29)),(172,(-28)),(171,(-27)),(170,(-26)),(169,(-25)),(168,(-23)),(167,(-22)),(166,(-19)),(165,(-16)),(164,(-14)),(163,(-11)),(162,(-8)),(161,(-7)),(160,(-5))]
def row4chunk1 : List (ℕ × ℤ) := [(159,(-4)),(158,(-3)),(157,(-2)),(156,(-1)),(155,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(185,(1)),(183,(1)),(182,(2)),(181,(3)),(180,(4)),(179,(6)),(178,(7)),(177,(10)),(176,(12)),(175,(16)),(174,(19)),(173,(24)),(172,(26)),(171,(31)),(170,(33)),(169,(37)),(168,(38)),(167,(42)),(166,(42)),(165,(45)),(164,(44)),(163,(44)),(162,(41)),(161,(40)),(160,(35)),(159,(33)),(158,(29)),(157,(26)),(156,(22)),(155,(20)),(154,(15)),(153,(13))]
def row5chunk1 : List (ℕ × ℤ) := [(152,(9)),(151,(7)),(150,(5)),(149,(4)),(148,(2)),(147,(2)),(146,(1)),(145,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(177,(-1)),(176,(-1)),(175,(-1)),(174,(-2)),(173,(-3)),(172,(-5)),(171,(-7)),(170,(-9)),(169,(-12)),(168,(-15)),(167,(-18)),(166,(-22)),(165,(-26)),(164,(-30)),(163,(-35)),(162,(-39)),(161,(-43)),(160,(-46)),(159,(-48)),(158,(-49)),(157,(-50)),(156,(-50)),(155,(-49)),(154,(-48)),(153,(-46)),(152,(-43)),(151,(-39)),(150,(-35)),(149,(-30)),(148,(-26)),(147,(-22)),(146,(-18))]
def row6chunk1 : List (ℕ × ℤ) := [(145,(-15)),(144,(-12)),(143,(-9)),(142,(-7)),(141,(-5)),(140,(-3)),(139,(-2)),(138,(-1)),(137,(-1)),(136,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(168,(1)),(167,(1)),(166,(2)),(165,(2)),(164,(4)),(163,(5)),(162,(7)),(161,(9)),(160,(13)),(159,(15)),(158,(20)),(157,(22)),(156,(26)),(155,(29)),(154,(33)),(153,(35)),(152,(40)),(151,(41)),(150,(44)),(149,(44)),(148,(45)),(147,(42)),(146,(42)),(145,(38)),(144,(37)),(143,(33)),(142,(31)),(141,(26)),(140,(24)),(139,(19)),(138,(16)),(137,(12))]
def row7chunk1 : List (ℕ × ℤ) := [(136,(10)),(135,(7)),(134,(6)),(133,(4)),(132,(3)),(131,(2)),(130,(1)),(128,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(158,(-1)),(157,(-1)),(156,(-2)),(155,(-3)),(154,(-4)),(153,(-5)),(152,(-7)),(151,(-8)),(150,(-11)),(149,(-14)),(148,(-16)),(147,(-19)),(146,(-22)),(145,(-23)),(144,(-25)),(143,(-26)),(142,(-27)),(141,(-28)),(140,(-29)),(139,(-28)),(138,(-28)),(137,(-26)),(136,(-24)),(135,(-21)),(134,(-19)),(133,(-16)),(132,(-14)),(131,(-12)),(130,(-10)),(129,(-8)),(128,(-6)),(127,(-4))]
def row8chunk1 : List (ℕ × ℤ) := [(126,(-3)),(125,(-2)),(124,(-1)),(123,(-1)),(122,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(147,(1)),(146,(1)),(145,(2)),(144,(3)),(143,(4)),(142,(4)),(141,(6)),(140,(6)),(139,(8)),(138,(9)),(137,(11)),(136,(12)),(135,(14)),(134,(13)),(133,(14)),(132,(13)),(131,(13)),(130,(12)),(129,(12)),(128,(11)),(127,(11)),(126,(9)),(125,(8)),(124,(6)),(123,(5)),(122,(3)),(121,(3)),(120,(2)),(119,(2)),(118,(1)),(117,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(135,(-1)),(134,(-1)),(133,(-2)),(132,(-2)),(131,(-3)),(130,(-3)),(129,(-3)),(128,(-3)),(127,(-4)),(126,(-4)),(125,(-5)),(124,(-5)),(123,(-5)),(122,(-5)),(121,(-4)),(120,(-3)),(119,(-3)),(118,(-2)),(117,(-2)),(116,(-2)),(115,(-2)),(114,(-1)),(113,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(122,(1)),(121,(1)),(120,(1)),(119,(1)),(118,(1)),(117,(1)),(116,(1)),(114,(1)),(113,(1)),(112,(1)),(111,(1)),(110,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(108,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(24,row0),(23,row1),(22,row2),(21,row3),(20,row4),(19,row5),(18,row6),(17,row7),(16,row8),(15,row9),(14,row10),(13,row11),(12,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 205 24 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 205 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 205 24 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 24 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 205 24 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L269
