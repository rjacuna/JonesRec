import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L132

/-! Actual scalar-target leaf 132, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L132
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
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1548 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1548 negative
def packedPositive : ℕ := nestedPowerEval 166 1548 positive
def packedNegative : ℕ := nestedPowerEval 166 1548 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 25 14 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 25 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 14 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 600 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 600 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L132
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L132

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L133

/-! Actual scalar-target leaf 133, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L133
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
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1548 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1548 negative
def packedPositive : ℕ := nestedPowerEval 166 1548 positive
def packedNegative : ℕ := nestedPowerEval 166 1548 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 24 13 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 24 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 24 13 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 13 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 24 13 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 458 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 458 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L133
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L133

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L134

/-! Actual scalar-target leaf 134, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L134
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(2,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(1,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(3,row0),(2,row1)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 2 3 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 2 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 2 3 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 3 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 2 3 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 1 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L134
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L134

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L135

/-! Actual scalar-target leaf 135, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L135
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(21,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(20,(1)),(19,(-4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(18,(-4)),(17,(8)),(16,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(16,(10)),(15,(-6)),(14,(4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(15,(-1)),(14,(-7)),(13,(-3)),(12,(-8))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(13,(-1)),(12,(-6)),(11,(-2)),(10,(4))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(11,(4)),(10,(11)),(9,(4)),(8,(7))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(8,(-4)),(7,(6)),(6,(-8))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(7,(-3)),(6,(-3)),(5,(-10)),(4,(2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(5,(1)),(3,(5))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(2,(3))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row11 : List (ℕ × ℤ) := row11chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(11,row0),(10,row1),(9,row2),(8,row3),(7,row4),(6,row5),(5,row6),(4,row7),(3,row8),(2,row9),(1,row10),(0,row11)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 21 11 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 21 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 21 11 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 11 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 21 11 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 71 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 72 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L135
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L135

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L136

/-! Actual scalar-target leaf 136, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L136
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(8,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(7,(2))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(6,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(6,row0),(5,row1),(4,row2)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 8 6 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 8 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 8 6 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 6 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 8 6 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 2 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L136
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L136

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L137

/-! Actual scalar-target leaf 137, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L137
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(23,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(21,(-5))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(20,(-1)),(19,(12)),(18,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(18,(4)),(17,(-14)),(16,(5))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(16,(-11)),(14,(-12))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(15,(1)),(14,(10)),(13,(12)),(12,(13))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(13,(1)),(12,(6)),(10,(2))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(11,(-4)),(10,(-14)),(9,(-6)),(8,(-16))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(8,(5)),(7,(-6)),(6,(11))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(7,(3)),(6,(3)),(5,(13)),(4,(-2))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(5,(-1)),(3,(-6))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(2,(-3))]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 23 12 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 23 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 23 12 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 12 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 23 12 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 103 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 102 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L137
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L137

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L138

/-! Actual scalar-target leaf 138, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L138
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(25,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(24,(4)),(23,(4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(23,(-4)),(22,(-18)),(21,(-7)),(20,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(22,(1)),(21,(16)),(20,(33)),(19,(1)),(18,(-4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(20,(-3)),(19,(-16)),(18,(-12)),(17,(22)),(16,(7))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(18,(-4)),(17,(-27)),(16,(-45)),(15,(-41)),(14,(-4))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(17,(1)),(16,(21)),(15,(57)),(14,(50)),(13,(16)),(12,(-4))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(15,(-1)),(14,(-12)),(13,(-1)),(12,(22)),(11,(28)),(10,(8))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(13,(-3)),(12,(-20)),(11,(-55)),(10,(-53)),(9,(-34)),(8,(-4))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(11,(4)),(10,(19)),(9,(28)),(8,(5)),(7,(8))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(9,(1)),(8,(3)),(7,(17)),(6,(33)),(5,(4))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(7,(-3)),(6,(-7)),(5,(-18)),(4,(-19))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-1))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(2,(3)),(1,(4))]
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
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1548 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1548 negative
def packedPositive : ℕ := nestedPowerEval 166 1548 positive
def packedNegative : ℕ := nestedPowerEval 166 1548 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 25 14 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 25 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 14 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 25 14 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 422 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 422 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L138
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L138

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L139

/-! Actual scalar-target leaf 139, retained as signed sparse coefficient lists.
Portable input SHA256: bde0f94a4b231bea89b5faa9a9cde8efce4f6a390504257a8f24d6ff5b5242e1
Original square variables: W=v^2,H=N^2; stride 1548, base 2^166.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811TargetLeaves.L139
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(28,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(27,(-4)),(26,(-4))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(26,(4)),(25,(17)),(24,(7)),(23,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(25,(-1)),(24,(-12)),(23,(-29)),(22,(-1)),(21,(4))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(23,(-1)),(22,(-2)),(21,(5)),(20,(-21)),(19,(-7))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(22,(1)),(21,(20)),(20,(60)),(19,(46)),(18,(37)),(17,(4))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(20,(-4)),(19,(-37)),(18,(-69)),(17,(-28)),(16,(-9)),(15,(4))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(18,(-3)),(17,(-15)),(16,(-44)),(15,(-63)),(14,(-32)),(13,(-8))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(17,(1)),(16,(24)),(15,(77)),(14,(105)),(13,(69)),(12,(30)),(11,(4))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(15,(-1)),(14,(-16)),(13,(-20)),(12,(-6)),(11,(23))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(13,(-3)),(12,(-21)),(11,(-58)),(10,(-70)),(9,(-67)),(8,(-8))]
def row10 : List (ℕ × ℤ) := row10chunk0
def row11chunk0 : List (ℕ × ℤ) := [(11,(4)),(10,(22)),(9,(35)),(8,(23)),(7,(27))]
def row11 : List (ℕ × ℤ) := row11chunk0
def row12chunk0 : List (ℕ × ℤ) := [(9,(1)),(8,(2)),(7,(18)),(6,(33)),(5,(4))]
def row12 : List (ℕ × ℤ) := row12chunk0
def row13chunk0 : List (ℕ × ℤ) := [(7,(-3)),(6,(-7)),(5,(-21)),(4,(-23))]
def row13 : List (ℕ × ℤ) := row13chunk0
def row14chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(-1)),(3,(1))]
def row14 : List (ℕ × ℤ) := row14chunk0
def row15chunk0 : List (ℕ × ℤ) := [(2,(3)),(1,(4))]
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
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote 1548 positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote 1548 negative
def packedPositive : ℕ := nestedPowerEval 166 1548 positive
def packedNegative : ℕ := nestedPowerEval 166 1548 negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 28 16 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 28 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 16 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 16 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 28 16 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 721 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 721 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811TargetLeaves.L139
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811TargetLeaves.L139
