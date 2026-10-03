import JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
import Mathlib.Tactic.FinCases

namespace JonesRec.Holonomic.PhysicalSecondSelectedM811.R26
open JonesRec.Holonomic.PhysicalSecondSelectedM811.Data JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
noncomputable section
variable {K : Type*} [Field K]

def flatRow (v N Y Z : K) (j : Fin 44) : K := let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm j
  if h : jd.1.val < 10 then
    SecondSourceDirectBinding811.originalIncidentMatrix v N Y 4 ⟨jd.1.val,h⟩*
      SecondSourceDirectVolume811.tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) 2 jd.2
  else 0

theorem row_binding (v N Y Z : K) (h : Regular v N Y Z) (j : Fin 44) :
    row26 v N Y Z j=flatRow v N Y Z j := by
  fin_cases j
  · have hj : (finProdFinEquiv.symm (0 : Fin 44) : Fin 11 × Fin 4) = (0,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (1 : Fin 44) : Fin 11 × Fin 4) = (0,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (2 : Fin 44) : Fin 11 × Fin 4) = (0,2) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (3 : Fin 44) : Fin 11 × Fin 4) = (0,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (4 : Fin 44) : Fin 11 × Fin 4) = (1,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (5 : Fin 44) : Fin 11 × Fin 4) = (1,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (6 : Fin 44) : Fin 11 × Fin 4) = (1,2) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (7 : Fin 44) : Fin 11 × Fin 4) = (1,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (8 : Fin 44) : Fin 11 × Fin 4) = (2,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (9 : Fin 44) : Fin 11 × Fin 4) = (2,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (10 : Fin 44) : Fin 11 × Fin 4) = (2,2) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (11 : Fin 44) : Fin 11 × Fin 4) = (2,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (12 : Fin 44) : Fin 11 × Fin 4) = (3,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (13 : Fin 44) : Fin 11 × Fin 4) = (3,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (14 : Fin 44) : Fin 11 × Fin 4) = (3,2) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (15 : Fin 44) : Fin 11 × Fin 4) = (3,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (16 : Fin 44) : Fin 11 × Fin 4) = (4,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (17 : Fin 44) : Fin 11 × Fin 4) = (4,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (18 : Fin 44) : Fin 11 × Fin 4) = (4,2) := by decide
    have ht : Boundary13State811.tailBits (2 : Fin 4) = (1,0) := by decide
    have hd : Boundary13State811.tailBits (2 : Fin 4) = (1,0) := by decide
    change value7 v N Y Z = flatRow v N Y Z (18 : Fin 44)
    norm_num [flatRow,hj,ht,hd,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,Matrix.cons_val]
    change value7 v N Y Z = (SecondSourceDirectBinding811.literalCoefficient v N Y 0)*ThirdSourceIndex811.nodeFlat v N Z Y 1 1
    simpa only [named8,mul_one] using binding8 v N Y Z h
  · have hj : (finProdFinEquiv.symm (19 : Fin 44) : Fin 11 × Fin 4) = (4,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (20 : Fin 44) : Fin 11 × Fin 4) = (5,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (21 : Fin 44) : Fin 11 × Fin 4) = (5,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (22 : Fin 44) : Fin 11 × Fin 4) = (5,2) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (23 : Fin 44) : Fin 11 × Fin 4) = (5,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (24 : Fin 44) : Fin 11 × Fin 4) = (6,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (25 : Fin 44) : Fin 11 × Fin 4) = (6,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (26 : Fin 44) : Fin 11 × Fin 4) = (6,2) := by decide
    have ht : Boundary13State811.tailBits (2 : Fin 4) = (1,0) := by decide
    have hd : Boundary13State811.tailBits (2 : Fin 4) = (1,0) := by decide
    change value19 v N Y Z = flatRow v N Y Z (26 : Fin 44)
    norm_num [flatRow,hj,ht,hd,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,Matrix.cons_val]
    change value19 v N Y Z = (SecondSourceDirectBinding811.literalCoefficient v N Y 5)*ThirdSourceIndex811.nodeFlat v N Z Y 1 1
    simpa only [named20,mul_one] using binding20 v N Y Z h
  · have hj : (finProdFinEquiv.symm (27 : Fin 44) : Fin 11 × Fin 4) = (6,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (28 : Fin 44) : Fin 11 × Fin 4) = (7,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (29 : Fin 44) : Fin 11 × Fin 4) = (7,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (30 : Fin 44) : Fin 11 × Fin 4) = (7,2) := by decide
    have ht : Boundary13State811.tailBits (2 : Fin 4) = (1,0) := by decide
    have hd : Boundary13State811.tailBits (2 : Fin 4) = (1,0) := by decide
    change value9 v N Y Z = flatRow v N Y Z (30 : Fin 44)
    norm_num [flatRow,hj,ht,hd,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,Matrix.cons_val]
    change value9 v N Y Z = (SecondSourceDirectBinding811.literalCoefficient v N Y 2)*ThirdSourceIndex811.nodeFlat v N Z Y 1 1
    simpa only [named10,mul_one] using binding10 v N Y Z h
  · have hj : (finProdFinEquiv.symm (31 : Fin 44) : Fin 11 × Fin 4) = (7,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (32 : Fin 44) : Fin 11 × Fin 4) = (8,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (33 : Fin 44) : Fin 11 × Fin 4) = (8,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (34 : Fin 44) : Fin 11 × Fin 4) = (8,2) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (35 : Fin 44) : Fin 11 × Fin 4) = (8,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (36 : Fin 44) : Fin 11 × Fin 4) = (9,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (37 : Fin 44) : Fin 11 × Fin 4) = (9,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (38 : Fin 44) : Fin 11 × Fin 4) = (9,2) := by decide
    have ht : Boundary13State811.tailBits (2 : Fin 4) = (1,0) := by decide
    have hd : Boundary13State811.tailBits (2 : Fin 4) = (1,0) := by decide
    change value20 v N Y Z = flatRow v N Y Z (38 : Fin 44)
    norm_num [flatRow,hj,ht,hd,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,Matrix.cons_val]
    change value20 v N Y Z = (SecondSourceDirectBinding811.literalCoefficient v N Y 6)*ThirdSourceIndex811.nodeFlat v N Z Y 1 1
    simpa only [named21,mul_one] using binding21 v N Y Z h
  · have hj : (finProdFinEquiv.symm (39 : Fin 44) : Fin 11 × Fin 4) = (9,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (40 : Fin 44) : Fin 11 × Fin 4) = (10,0) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (41 : Fin 44) : Fin 11 × Fin 4) = (10,1) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (42 : Fin 44) : Fin 11 × Fin 4) = (10,2) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]
  · have hj : (finProdFinEquiv.symm (43 : Fin 44) : Fin 11 × Fin 4) = (10,3) := by decide
    simp [row26,rowIds26,flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]

theorem actual_matrix_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2<n) (j : Fin 44) :
    row26 v (v^n) ((v^k2)^2) ((v^k3)^2) j=
      SecondSourceAssembly811.serializedMatrix v n k2 k3 26 j := by
  rw [row_binding _ _ _ _ (JonesRec.Holonomic.PhysicalSecondSelectedM811.Guards.regular_at v n k2 k3 hk)]
  rfl
#print axioms row_binding
#print axioms actual_matrix_at
end
end JonesRec.Holonomic.PhysicalSecondSelectedM811.R26
