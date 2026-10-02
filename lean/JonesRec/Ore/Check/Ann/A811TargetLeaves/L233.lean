import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 233, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L233
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(245,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(243,(1)),(242,(1)),(241,(1)),(240,(1)),(238,(1)),(237,(1)),(236,(1)),(235,(1)),(234,(1)),(233,(1)),(232,(1)),(231,(1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(240,(-1)),(239,(-1)),(238,(-2)),(237,(-1)),(236,(-2)),(235,(-2)),(234,(-3)),(233,(-4)),(232,(-4)),(231,(-4)),(230,(-5)),(229,(-5)),(228,(-5)),(227,(-4)),(226,(-4)),(225,(-3)),(224,(-4)),(223,(-3)),(222,(-3)),(221,(-2)),(220,(-2)),(219,(-1)),(218,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(236,(1)),(235,(1)),(234,(1)),(233,(2)),(232,(2)),(231,(4)),(230,(5)),(229,(6)),(228,(7)),(227,(8)),(226,(10)),(225,(11)),(224,(12)),(223,(12)),(222,(13)),(221,(14)),(220,(14)),(219,(14)),(218,(13)),(217,(12)),(216,(11)),(215,(10)),(214,(8)),(213,(7)),(212,(6)),(211,(5)),(210,(4)),(209,(3)),(208,(2)),(207,(1)),(206,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(231,(-1)),(229,(-1)),(228,(-2)),(227,(-3)),(226,(-4)),(225,(-5)),(224,(-6)),(223,(-9)),(222,(-11)),(221,(-14)),(220,(-15)),(219,(-19)),(218,(-20)),(217,(-24)),(216,(-25)),(215,(-27)),(214,(-27)),(213,(-29)),(212,(-28)),(211,(-29)),(210,(-27)),(209,(-26)),(208,(-24)),(207,(-23)),(206,(-19)),(205,(-17)),(204,(-14)),(203,(-12)),(202,(-9)),(201,(-8)),(200,(-5)),(199,(-5))]
def row4chunk1 : List (ℕ × ℤ) := [(198,(-3)),(197,(-2)),(196,(-1)),(195,(-1))]
def row4 : List (ℕ × ℤ) := (row4chunk0 ++ row4chunk1)
def row5chunk0 : List (ℕ × ℤ) := [(224,(1)),(223,(1)),(222,(1)),(221,(2)),(220,(3)),(219,(5)),(218,(7)),(217,(9)),(216,(11)),(215,(14)),(214,(18)),(213,(21)),(212,(25)),(211,(28)),(210,(32)),(209,(36)),(208,(39)),(207,(41)),(206,(43)),(205,(44)),(204,(44)),(203,(44)),(202,(42)),(201,(40)),(200,(38)),(199,(35)),(198,(31)),(197,(28)),(196,(24)),(195,(20)),(194,(17)),(193,(13))]
def row5chunk1 : List (ℕ × ℤ) := [(192,(10)),(191,(8)),(190,(6)),(189,(4)),(188,(3)),(187,(2)),(186,(1)),(185,(1))]
def row5 : List (ℕ × ℤ) := (row5chunk0 ++ row5chunk1)
def row6chunk0 : List (ℕ × ℤ) := [(216,(-1)),(215,(-1)),(214,(-2)),(213,(-2)),(212,(-4)),(211,(-5)),(210,(-8)),(209,(-10)),(208,(-13)),(207,(-16)),(206,(-21)),(205,(-24)),(204,(-29)),(203,(-32)),(202,(-37)),(201,(-40)),(200,(-45)),(199,(-46)),(198,(-50)),(197,(-50)),(196,(-52)),(195,(-50)),(194,(-50)),(193,(-46)),(192,(-45)),(191,(-40)),(190,(-37)),(189,(-32)),(188,(-29)),(187,(-24)),(186,(-21)),(185,(-16))]
def row6chunk1 : List (ℕ × ℤ) := [(184,(-13)),(183,(-10)),(182,(-8)),(181,(-5)),(180,(-4)),(179,(-2)),(178,(-2)),(177,(-1)),(176,(-1))]
def row6 : List (ℕ × ℤ) := (row6chunk0 ++ row6chunk1)
def row7chunk0 : List (ℕ × ℤ) := [(207,(1)),(206,(1)),(205,(2)),(204,(3)),(203,(4)),(202,(6)),(201,(8)),(200,(10)),(199,(13)),(198,(17)),(197,(20)),(196,(24)),(195,(28)),(194,(31)),(193,(35)),(192,(38)),(191,(40)),(190,(42)),(189,(44)),(188,(44)),(187,(44)),(186,(43)),(185,(41)),(184,(39)),(183,(36)),(182,(32)),(181,(28)),(180,(25)),(179,(21)),(178,(18)),(177,(14)),(176,(11))]
def row7chunk1 : List (ℕ × ℤ) := [(175,(9)),(174,(7)),(173,(5)),(172,(3)),(171,(2)),(170,(1)),(169,(1)),(168,(1))]
def row7 : List (ℕ × ℤ) := (row7chunk0 ++ row7chunk1)
def row8chunk0 : List (ℕ × ℤ) := [(197,(-1)),(196,(-1)),(195,(-2)),(194,(-3)),(193,(-5)),(192,(-5)),(191,(-8)),(190,(-9)),(189,(-12)),(188,(-14)),(187,(-17)),(186,(-19)),(185,(-23)),(184,(-24)),(183,(-26)),(182,(-27)),(181,(-29)),(180,(-28)),(179,(-29)),(178,(-27)),(177,(-27)),(176,(-25)),(175,(-24)),(174,(-20)),(173,(-19)),(172,(-15)),(171,(-14)),(170,(-11)),(169,(-9)),(168,(-6)),(167,(-5)),(166,(-4))]
def row8chunk1 : List (ℕ × ℤ) := [(165,(-3)),(164,(-2)),(163,(-1)),(161,(-1))]
def row8 : List (ℕ × ℤ) := (row8chunk0 ++ row8chunk1)
def row9chunk0 : List (ℕ × ℤ) := [(186,(1)),(185,(1)),(184,(2)),(183,(3)),(182,(4)),(181,(5)),(180,(6)),(179,(7)),(178,(8)),(177,(10)),(176,(11)),(175,(12)),(174,(13)),(173,(14)),(172,(14)),(171,(14)),(170,(13)),(169,(12)),(168,(12)),(167,(11)),(166,(10)),(165,(8)),(164,(7)),(163,(6)),(162,(5)),(161,(4)),(160,(2)),(159,(2)),(158,(1)),(157,(1)),(156,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(174,(-1)),(173,(-1)),(172,(-2)),(171,(-2)),(170,(-3)),(169,(-3)),(168,(-4)),(167,(-3)),(166,(-4)),(165,(-4)),(164,(-5)),(163,(-5)),(162,(-5)),(161,(-4)),(160,(-4)),(159,(-4)),(158,(-3)),(157,(-2)),(156,(-2)),(155,(-1)),(154,(-2)),(153,(-1)),(152,(-1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(161,(1)),(160,(1)),(159,(1)),(158,(1)),(157,(1)),(156,(1)),(155,(1)),(154,(1)),(152,(1)),(151,(1)),(150,(1)),(149,(1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(147,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(30,row0),(29,row1),(28,row2),(27,row3),(26,row4),(25,row5),(24,row6),(23,row7),(22,row8),(21,row9),(20,row10),(19,row11),(18,row12)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 245 30 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 245 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 245 30 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 30 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 245 30 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L233
