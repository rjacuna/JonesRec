import JonesRec.Recon.SparseBivariateCircuit

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L24

/-! Actual scalar-target leaf 24, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L24
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(6,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(5,(-3))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(4,(3))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(3,(-1))]
def row3 : List (ℕ × ℤ) := row3chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(4,row0),(3,row1),(2,row2),(1,row3)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 6 4 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 6 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 4 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 4 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 4 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L24
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L24

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L25

/-! Actual scalar-target leaf 25, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L25
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(0,row0)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 0 0 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 0 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 0 0 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 0 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 0 0 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 0 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L25
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L25

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L26

/-! Actual scalar-target leaf 26, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L26
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(3,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(2,row0),(0,row1)]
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
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L26
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L26

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L27

/-! Actual scalar-target leaf 27, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L27
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(9,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(6,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(4,row0),(2,row1)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 9 4 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 9 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 9 4 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 4 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 9 4 groups checkedBox).2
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
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L27
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L27

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L28

/-! Actual scalar-target leaf 28, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L28
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(6,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(3,(2))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(0,(-1))]
def row2 : List (ℕ × ℤ) := row2chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(4,row0),(2,row1),(0,row2)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 6 4 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 6 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 4 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 4 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 6 4 groups checkedBox).2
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

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L28
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L28

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L29

/-! Actual scalar-target leaf 29, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L29
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(7,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(4,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(3,row0),(1,row1)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 7 3 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 7 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 7 3 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 3 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 7 3 groups checkedBox).2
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
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L29
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L29

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L30

/-! Actual scalar-target leaf 30, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L30
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(4,(-1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(3,(3))]
def row1 : List (ℕ × ℤ) := row1chunk0
def row2chunk0 : List (ℕ × ℤ) := [(2,(-3)),(1,(-2))]
def row2 : List (ℕ × ℤ) := row2chunk0
def row3chunk0 : List (ℕ × ℤ) := [(0,(3))]
def row3 : List (ℕ × ℤ) := row3chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(4,row0),(3,row1),(2,row2),(1,row3)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 4 4 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 4 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 4 4 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 4 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 4 4 groups checkedBox).2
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
theorem massPositive : polynomialPositive.eval 1 = 6 := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = 6 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L30
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L30

-- BEGIN BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L31

/-! Actual scalar-target leaf 31, retained as signed sparse coefficient lists.
Portable input SHA256: 4a6fe0c7cbb5ad567100db0533298ad263b7280f7e96dfa5e8ff859a541c2291
Original square variables: W=v^2,H=N^2; stride 1553, base 2^167.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L31
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

def row0chunk0 : List (ℕ × ℤ) := [(11,(1))]
def row0 : List (ℕ × ℤ) := row0chunk0
def row1chunk0 : List (ℕ × ℤ) := [(8,(-1))]
def row1 : List (ℕ × ℤ) := row1chunk0
def groupChunk0 : List (ℕ × List (ℕ × ℤ)) := [(5,row0),(3,row1)]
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

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck 11 5 groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ 11 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 11 5 groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ 5 :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck 11 5 groups checkedBox).2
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
theorem massNegative : polynomialNegative.eval 1 = 1 := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative

end JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L31
-- END BUNDLED MODULE JonesRec.Ore.Check.Ann.A811Component2TargetLeaves.L31
