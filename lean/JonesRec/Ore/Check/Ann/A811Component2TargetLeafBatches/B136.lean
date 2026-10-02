import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L136

/-! Actual scalar-target leaf 136, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L136
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(12,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(11,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(9,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(8,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(8,row0),(7,row1),(6,row2),(5,row3)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 12 8 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 12 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 12 8 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 8 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 12 8 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 2 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L136
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L136

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L137

/-! Actual scalar-target leaf 137, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L137
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(3,(-2)),(2,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(2,(1)),(1,(2)),(0,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(2,row0),(1,row1),(0,row2)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 3 2 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 3 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 3 2 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 2 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 3 2 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 4 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 4 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L137
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L137

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L138

/-! Actual scalar-target leaf 138, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L138
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(10,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(9,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(7,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(6,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(7,row0),(6,row1),(5,row2),(4,row3)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 10 7 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 10 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 10 7 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 7 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 10 7 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 2 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 2 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L138
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L138

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L139

/-! Actual scalar-target leaf 139, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L139
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(12,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(12,(-1)),(11,(6))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(11,(4)),(10,(-14))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(10,(-4)),(9,(15)),(8,(1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(9,(1)),(8,(-11)),(7,(-4))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(7,(4)),(6,(7)),(5,(1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(5,(-1)),(4,(-2)),(3,(-1))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(4,(-1)),(2,(3))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(1,(-3))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(9,row0),(8,row1),(7,row2),(6,row3),(5,row4),(4,row5),(3,row6),(2,row7),(1,row8),(0,row9)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 12 9 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 12 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 12 9 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 9 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 12 9 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 43 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 43 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L139
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L139

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L140

/-! Actual scalar-target leaf 140, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L140
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(5,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(3,row0)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 5 3 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 5 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 5 3 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 3 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 5 3 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 1 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 0 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L140
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L140

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L141

/-! Actual scalar-target leaf 141, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L141
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(15,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(14,(-4)),(13,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(13,(4)),(12,(2)),(11,(1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(12,(-1)),(11,(5)),(10,(-3)),(9,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(10,(-6)),(9,(2)),(8,(4))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(9,(1)),(8,(-8)),(7,(-8)),(6,(1))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(7,(5)),(6,(11)),(5,(-2))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(5,(-2)),(4,(1)),(3,(-1))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(4,(-1)),(3,(-1)),(2,(3))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(1,(-3))]
def row9 : List (ℕ × ℤ) := row9chunk0
def row10chunk0 : List (ℕ × ℤ) := [(0,(1))]
def row10 : List (ℕ × ℤ) := row10chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(10,row0),(9,row1),(8,row2),(7,row3),(6,row4),(5,row5),(4,row6),(3,row7),(2,row8),(1,row9),(0,row10)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 15 10 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 15 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 15 10 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 10 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 15 10 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 42 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 42 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L141
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L141

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L142

/-! Actual scalar-target leaf 142, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L142
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(3,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(2,row0)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 3 2 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 3 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 3 2 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 2 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 3 2 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 1 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 0 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L142
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L142

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L143

/-! Actual scalar-target leaf 143, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L143
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(13,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(12,(-5)),(11,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(11,(10)),(10,(5))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(10,(-8)),(9,(-11))]
def row3 : List (ℕ × ℤ) := row3chunk0
def row4chunk0 : List (ℕ × ℤ) := [(9,(2)),(8,(10)),(7,(1))]
def row4 : List (ℕ × ℤ) := row4chunk0
def row5chunk0 : List (ℕ × ℤ) := [(7,(-2)),(6,(-3))]
def row5 : List (ℕ × ℤ) := row5chunk0
def row6chunk0 : List (ℕ × ℤ) := [(5,(1)),(4,(2))]
def row6 : List (ℕ × ℤ) := row6chunk0
def row7chunk0 : List (ℕ × ℤ) := [(4,(-1)),(3,(-3)),(2,(-1))]
def row7 : List (ℕ × ℤ) := row7chunk0
def row8chunk0 : List (ℕ × ℤ) := [(2,(2)),(1,(2))]
def row8 : List (ℕ × ℤ) := row8chunk0
def row9chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row9 : List (ℕ × ℤ) := row9chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(9,row0),(8,row1),(7,row2),(6,row3),(5,row4),(4,row5),(3,row6),(2,row7),(1,row8),(0,row9)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 13 9 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 13 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 13 9 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 9 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 13 9 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 36 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 36 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L143
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L143
