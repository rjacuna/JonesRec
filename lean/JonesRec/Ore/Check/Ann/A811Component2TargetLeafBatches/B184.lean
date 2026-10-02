import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L184

/-! Actual scalar-target leaf 184, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L184
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(25,(-4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(24,(6)),(23,(17))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(23,(-3)),(22,(-17)),(21,(-26)),(20,(4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(20,(3)),(19,(5)),(18,(-17))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(20,(6)),(19,(25)),(18,(41)),(17,(35)),(16,(26))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(18,(-15)),(17,(-37)),(16,(-37)),(15,(-27)),(14,(-9))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(17,(-3)),(16,(3)),(15,(-11)),(14,(-39)),(13,(-29)),(12,(-19))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(15,(9)),(14,(21)),(13,(55)),(12,(64)),(11,(31)),(10,(24))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(13,(-7)),(12,(-13)),(11,(-20)),(9,(14)),(8,(-11))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(11,(-4)),(10,(-14)),(9,(-25)),(8,(-38)),(7,(-26)),(6,(2))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(9,(9)),(8,(14)),(7,(16)),(6,(17)),(5,(9))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(7,(-5)),(6,(3)),(5,(5)),(4,(2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-9)),(3,(-7)),(2,(-2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(2,(5)),(1,(2))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row14 : List (ℕ × ℤ) := row14chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(14,row0),(13,row1),(12,row2),(11,row3),(10,row4),(9,row5),(8,row6),(7,row7),(6,row8),(5,row9),(4,row10),(3,row11),(2,row12),(1,row13),(0,row14)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 25 14 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 25 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 14 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 474 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 475 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L184
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L184

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L185

/-! Actual scalar-target leaf 185, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L185
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(27,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(26,(7)),(25,(4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(25,(-13)),(24,(-29)),(23,(-6)),(22,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(24,(10)),(23,(39)),(22,(39)),(21,(-4)),(20,(-4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(23,(-3)),(22,(-10)),(21,(-5)),(20,(13)),(19,(34)),(18,(6))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(21,(-11)),(20,(-62)),(19,(-103)),(18,(-87)),(17,(-45)),(16,(-2))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(20,(6)),(19,(52)),(18,(114)),(17,(94)),(16,(33)),(15,(-3)),(14,(-5))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(18,(-8)),(17,(-25)),(16,(23)),(15,(106)),(14,(101)),(13,(46)),(12,(6))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(17,(-3)),(16,(-22)),(15,(-83)),(14,(-175)),(13,(-178)),(12,(-77)),(11,(-28)),(10,(-2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(15,(9)),(14,(45)),(13,(83)),(12,(71)),(11,(-9)),(10,(-43)),(9,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(13,(-7)),(12,(-5)),(11,(42)),(10,(103)),(9,(119)),(8,(63)),(7,(4))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(11,(-4)),(10,(-41)),(9,(-85)),(8,(-80)),(7,(-45)),(6,(-17))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(9,(9)),(8,(31)),(7,(16)),(6,(-20)),(5,(-18)),(4,(-2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(7,(-5)),(6,(-1)),(5,(32)),(4,(38)),(3,(12))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-9)),(3,(-24)),(2,(-12))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(2,(5)),(1,(6))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row16 : List (ℕ × ℤ) := row16chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(16,row0),(15,row1),(14,row2),(13,row3),(12,row4),(11,row5),(10,row6),(9,row7),(8,row8),(7,row9),(6,row10),(5,row11),(4,row12),(3,row13),(2,row14),(1,row15),(0,row16)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 27 16 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 27 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 27 16 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 16 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 27 16 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 1423 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1423 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L185
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L185

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L186

/-! Actual scalar-target leaf 186, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L186
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(30,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(29,(-7)),(28,(-4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(28,(13)),(27,(28)),(26,(6)),(25,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(27,(-10)),(26,(-32)),(25,(-35)),(24,(4)),(23,(4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(26,(3)),(25,(-3)),(24,(-24)),(23,(-19)),(22,(-33)),(21,(-6))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(24,(21)),(23,(101)),(22,(142)),(21,(83)),(20,(41)),(19,(2))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(23,(-9)),(22,(-62)),(21,(-119)),(20,(-81)),(19,(1)),(18,(9)),(17,(5))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(21,(-3)),(20,(-37)),(19,(-126)),(18,(-193)),(17,(-146)),(16,(-48)),(15,(-6))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(20,(9)),(19,(74)),(18,(197)),(17,(269)),(16,(211)),(15,(74)),(14,(23)),(13,(2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(18,(-17)),(17,(-70)),(16,(-60)),(15,(35)),(14,(110)),(13,(89)),(12,(7))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(17,(-3)),(16,(-15)),(15,(-78)),(14,(-217)),(13,(-281)),(12,(-196)),(11,(-91)),(10,(-6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(15,(9)),(14,(49)),(13,(124)),(12,(156)),(11,(71)),(10,(2)),(9,(16))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(13,(-7)),(12,(-14)),(11,(11)),(10,(87)),(9,(139)),(8,(81)),(7,(6))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(11,(-4)),(10,(-36)),(9,(-84)),(8,(-112)),(7,(-83)),(6,(-29))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(9,(9)),(8,(30)),(7,(25)),(6,(4)),(5,(-6)),(4,(-2))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(7,(-5)),(6,(-1)),(5,(27)),(4,(32)),(3,(12))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-9)),(3,(-23)),(2,(-12))]
def row16 : List (ℕ × ℤ) := row16chunk0
def row17chunk0 : List (ℕ × ℤ) := [(2,(5)),(1,(6))]
def row17 : List (ℕ × ℤ) := row17chunk0
def row18chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row18 : List (ℕ × ℤ) := row18chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(18,row0),(17,row1),(16,row2),(15,row3),(14,row4),(13,row5),(12,row6),(11,row7),(10,row8),(9,row9),(8,row10),(7,row11),(6,row12),(5,row13),(4,row14),(3,row15),(2,row16),(1,row17),(0,row18)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 30 18 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 30 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 30 18 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 18 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 30 18 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 2466 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2466 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L186
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L186

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L187

/-! Actual scalar-target leaf 187, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L187
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(26,(-4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(25,(11)),(24,(20))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(24,(-12)),(23,(-53)),(22,(-35)),(21,(4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(23,(6)),(22,(60)),(21,(75)),(20,(8)),(19,(-20))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(22,(-1)),(21,(-32)),(20,(-70)),(19,(-3)),(18,(73)),(17,(35))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(20,(5)),(19,(16)),(18,(-28)),(17,(-116)),(16,(-109)),(15,(-18))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(19,(1)),(18,(18)),(17,(82)),(16,(114)),(15,(128)),(14,(32)),(13,(-22))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(17,(-11)),(16,(-72)),(15,(-109)),(14,(-58)),(13,(-5)),(12,(55)),(11,(34))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(15,(26)),(14,(60)),(13,(-20)),(12,(-81)),(11,(-75)),(10,(-59)),(9,(-18))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(13,(-17)),(12,(38)),(11,(144)),(10,(108)),(9,(42)),(8,(27)),(7,(4))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(11,(-13)),(10,(-96)),(9,(-108)),(8,(2)),(6,(-9))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(9,(25)),(8,(57)),(7,(-17)),(6,(-72)),(5,(-4)),(4,(2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(7,(-14)),(6,(5)),(5,(70)),(4,(47))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(5,(3)),(4,(-25)),(3,(-40)),(2,(-10))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(2,(14)),(1,(8))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(0,(-3))]
def row15 : List (ℕ × ℤ) := row15chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(15,row0),(14,row1),(13,row2),(12,row3),(11,row4),(10,row5),(9,row6),(8,row7),(7,row8),(6,row9),(5,row10),(4,row11),(3,row12),(2,row13),(1,row14),(0,row15)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 26 15 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 26 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 26 15 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 15 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 26 15 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 1459 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1459 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L187
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L187

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L188

/-! Actual scalar-target leaf 188, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L188
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(28,(3))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(27,(-7)),(26,(-16))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(26,(6)),(25,(29)),(24,(33)),(23,(-3))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(25,(-2)),(24,(-18)),(23,(-42)),(22,(-21)),(21,(16))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(23,(3)),(22,(24)),(21,(10)),(20,(-34)),(19,(-33))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(22,(1)),(21,(-10)),(20,(-22)),(19,(36)),(18,(73)),(17,(27))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(20,(2)),(19,(14)),(18,(11)),(17,(-48)),(16,(-42)),(15,(7))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(19,(1)),(18,(9)),(17,(30)),(16,(26)),(15,(44)),(14,(-8)),(13,(-32))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(17,(-11)),(16,(-53)),(15,(-73)),(14,(-52)),(13,(-31)),(12,(23)),(11,(27))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(15,(26)),(14,(56)),(13,(11)),(12,(-5)),(11,(-9)),(10,(-21)),(9,(-11))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(13,(-17)),(12,(25)),(11,(97)),(10,(65)),(9,(38)),(8,(17)),(7,(2))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(11,(-13)),(10,(-85)),(9,(-96)),(8,(-20)),(7,(-26)),(6,(-9))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(9,(25)),(8,(54)),(7,(-4)),(6,(-44)),(5,(6)),(4,(2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(7,(-14)),(6,(5)),(5,(59)),(4,(39))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(5,(3)),(4,(-25)),(3,(-37)),(2,(-10))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(2,(14)),(1,(8))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(0,(-3))]
def row16 : List (ℕ × ℤ) := row16chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(16,row0),(15,row1),(14,row2),(13,row3),(12,row4),(11,row5),(10,row6),(9,row7),(8,row8),(7,row9),(6,row10),(5,row11),(4,row12),(3,row13),(2,row14),(1,row15),(0,row16)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 28 16 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 28 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 16 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 16 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 16 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 1007 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1007 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L188
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L188

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L189

/-! Actual scalar-target leaf 189, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L189
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(25,(-4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(24,(10)),(23,(16))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(23,(-9)),(22,(-35)),(21,(-23)),(20,(4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(22,(3)),(21,(24)),(20,(42)),(19,(-3)),(18,(-16))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(20,(-3)),(19,(-6)),(18,(-1)),(17,(52)),(16,(23))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(19,(-3)),(18,(-18)),(17,(-40)),(16,(-50)),(15,(-63)),(14,(-6))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(17,(12)),(16,(39)),(15,(40)),(14,(41)),(13,(19)),(12,(-18))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(15,(-16)),(14,(-14)),(13,(20)),(12,(13)),(11,(26)),(10,(21))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(13,(3)),(12,(-35)),(11,(-59)),(10,(-27)),(9,(-36)),(8,(-10))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(11,(13)),(10,(46)),(9,(28)),(8,(-4)),(7,(24)),(6,(2))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(9,(-14)),(8,(-16)),(7,(21)),(6,(20)),(5,(-10))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(7,(6)),(6,(-11)),(5,(-30)),(4,(-11)),(3,(2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(14)),(3,(13)),(2,(2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(2,(-6)),(1,(-2))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row14 : List (ℕ × ℤ) := row14chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(14,row0),(13,row1),(12,row2),(11,row3),(10,row4),(9,row5),(8,row6),(7,row7),(6,row8),(5,row9),(4,row10),(3,row11),(2,row12),(1,row13),(0,row14)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 25 14 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 25 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 14 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 600 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 600 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L189
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L189

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L190

/-! Actual scalar-target leaf 190, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L190
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(24,(4))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(23,(-6)),(22,(-20))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(22,(3)),(21,(21)),(20,(39)),(19,(-4))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(20,(-6)),(19,(-18)),(18,(-24)),(17,(20))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(19,(-3)),(18,(-9)),(17,(-20)),(16,(-31)),(15,(-39))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(17,(12)),(16,(32)),(15,(42)),(14,(56)),(13,(29))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(15,(-16)),(14,(-18)),(13,(-4)),(12,(-14)),(11,(12))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(13,(3)),(12,(-26)),(11,(-42)),(10,(-24)),(9,(-39))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(11,(13)),(10,(41)),(9,(30)),(8,(11)),(7,(31))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(9,(-14)),(8,(-15)),(7,(12)),(6,(10)),(5,(-12))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(7,(6)),(6,(-11)),(5,(-25)),(4,(-9)),(3,(2))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(14)),(3,(12)),(2,(2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(2,(-6)),(1,(-2))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row13 : List (ℕ × ℤ) := row13chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(13,row0),(12,row1),(11,row2),(10,row3),(9,row4),(8,row5),(7,row6),(6,row7),(5,row8),(4,row9),(3,row10),(2,row11),(1,row12),(0,row13)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 24 13 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 24 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 24 13 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 13 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 24 13 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 458 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 458 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L190
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L190

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L191

/-! Actual scalar-target leaf 191, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L191
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(28,(1)),(26,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(27,(-7)),(26,(-1)),(25,(6)),(24,(3))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(26,(13)),(25,(23)),(24,(-21)),(23,(-21)),(22,(-3)),(21,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(25,(-10)),(24,(-40)),(23,(-2)),(22,(64)),(21,(17)),(20,(-8)),(19,(-3))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(24,(3)),(23,(21)),(22,(8)),(21,(-71)),(20,(-46)),(19,(37)),(18,(23)),(17,(2))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(22,(1)),(21,(24)),(20,(90)),(19,(65)),(18,(-58)),(17,(-74)),(16,(-11)),(15,(2))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(21,(-3)),(20,(-30)),(19,(-80)),(18,(-59)),(17,(67)),(16,(100)),(15,(11)),(14,(-15)),(13,(-3))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(19,(9)),(18,(36)),(17,(-8)),(16,(-122)),(15,(-119)),(13,(56)),(12,(16)),(11,(1))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(17,(-4)),(16,(32)),(15,(148)),(14,(139)),(13,(-16)),(12,(-77)),(11,(-35)),(10,(-3))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(15,(-13)),(14,(-80)),(13,(-88)),(12,(65)),(11,(125)),(10,(26)),(9,(-7)),(8,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(13,(16)),(12,(24)),(11,(-85)),(10,(-164)),(9,(-53)),(8,(39)),(7,(11))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(11,(-1)),(10,(43)),(9,(116)),(8,(53)),(7,(-49)),(6,(-34)),(5,(-2))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(9,(-8)),(8,(-38)),(7,(-26)),(6,(52)),(5,(50)),(4,(8))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(5)),(5,(-29)),(4,(-46)),(3,(-13))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(8)),(3,(22)),(2,(11))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(2,(-5)),(1,(-5))]
def row15 : List (ℕ × ℤ) := row15chunk0
def row16chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row16 : List (ℕ × ℤ) := row16chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(16,row0),(15,row1),(14,row2),(13,row3),(12,row4),(11,row5),(10,row6),(9,row7),(8,row8),(7,row9),(6,row10),(5,row11),(4,row12),(3,row13),(2,row14),(1,row15),(0,row16)]
def groups : List (ℕ × List (ℕ × ℤ)) := groupChunk0
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1553 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1553 negative
def packedPositive : ℕ := nestedPowerEval 167 1553 positive
def packedNegative : ℕ := nestedPowerEval 167 1553 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 28 16 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 28 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 16 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 16 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 16 groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 1552 symbolicPolynomial = nestedDenote 1553 groups :=
  Recon.SparseBivariateCircuit.pack_denote 1552 groups

theorem signed_binding : nestedDenote 1553 groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split 1553 groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^167) :=
  nestedPowerEval_correct_of_check 167 1553 negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = 1699 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1699 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L191
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L191
