import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf 161, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L161
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(43,(-5))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(42,(-5)),(41,(16)),(40,(18))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(40,(17)),(39,(4)),(38,(-57)),(37,(-22)),(36,(5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(38,(-17)),(37,(-70)),(36,(17)),(35,(66)),(34,(-12)),(33,(-18))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(36,(-4)),(35,(66)),(34,(119)),(33,(-13)),(32,(13)),(31,(78)),(30,(22))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(34,(19)),(33,(31)),(32,(-65)),(31,(-76)),(30,(-1)),(29,(-97)),(28,(-80)),(27,(-1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(32,(-13)),(31,(-69)),(30,(-97)),(29,(-59)),(28,(-85)),(27,(-72)),(26,(37)),(25,(-19)),(24,(-21))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(30,(3)),(29,(26)),(28,(71)),(27,(110)),(26,(118)),(25,(178)),(24,(131)),(23,(78)),(22,(77)),(21,(19))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(27,(4)),(26,(29)),(25,(38)),(24,(42)),(23,(51)),(22,(-34)),(21,(-30)),(20,(-45)),(19,(-38)),(18,(-6))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(25,(-3)),(24,(-38)),(23,(-102)),(22,(-109)),(21,(-172)),(20,(-186)),(19,(-105)),(18,(-101)),(17,(-47)),(16,(-3))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(22,(9)),(21,(48)),(20,(36)),(19,(1)),(18,(84)),(17,(72)),(16,(33)),(15,(104)),(14,(52)),(13,(6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(19,(-7)),(18,(8)),(17,(101)),(16,(101)),(15,(23)),(14,(95)),(13,(61)),(12,(-41)),(11,(-16))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(16,(-4)),(15,(-55)),(14,(-105)),(13,(-26)),(12,(-20)),(11,(-118)),(10,(-50)),(9,(7))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(13,(9)),(12,(37)),(11,(5)),(10,(-67)),(9,(3)),(8,(55)),(7,(12))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(10,(-5)),(9,(-2)),(8,(46)),(7,(56)),(6,(-5)),(5,(-12))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(7,(1)),(6,(-9)),(5,(-30)),(4,(-15)),(3,(4))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(3,(5)),(2,(7))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row17 : List (ℕ × ℤ) := row17chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(17,row0),(16,row1),(15,row2),(14,row3),(13,row4),(12,row5),(11,row6),(10,row7),(9,row8),(8,row9),(7,row10),(6,row11),(5,row12),(4,row13),(3,row14),(2,row15),(1,row16),(0,row17)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 43 17 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 43 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 43 17 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 17 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 43 17 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 2584 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2585 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L161
