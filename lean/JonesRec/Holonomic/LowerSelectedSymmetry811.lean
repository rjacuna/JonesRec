import JonesRec.Holonomic.LowerDoubleBoxSymmetry811
import JonesRec.Holonomic.ThirdCoupledSource811

/-! The fourteen retained lower symmetry pairs with zero second-axis
primitive. Their source proof is direct finite double-box reindexing; no
terminal relation, transport law, sampled zero or annihilation premise.
-/
namespace JonesRec.Holonomic.LowerSelectedSymmetry811
open QSeries ThirdEndpointSource811 ThirdSourceMoments811 LowerDoubleBoxSymmetry811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 4096

def shapeIndex : Fin 10 → Fin 4 := ![0,1,0,1,0,1,2,0,1,2]

theorem shape_binding (v N X : K) (i : Fin 10) :
    originalShape v N X i=literalShape v N X (shapeIndex i) := by
  fin_cases i <;> simp [originalShape,shapeIndex,literalShape,literalNumerator,literalDenominator]

def volumeColumn (i : Fin 10) (t : Fin 4) : Fin 44 :=
  (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44) (i.castSucc,t)

theorem volume_column_readout (v : K) (n k2 : ℕ) (i : Fin 10) (t : Fin 4) :
    serializedSource44 v n k2 0 (volumeColumn i t)=source44Volume v n k2 0 i t := by
  simp [serializedSource44,source44,volumeColumn]

theorem selected_double_moment (v : K) (n : ℕ) (r : Fin 130)
    (g : Fin 4) (i : Fin 10) (t : Fin 4)
    (hkeep : originalKeep130 r=
      (finProdFinEquiv : Fin 4 × Fin 44 ≃ Fin 176) (g,volumeColumn i t)) :
    ThirdCoupledSource811.actualQuotient130 v n 0 r=
      doubleMoment v n
        (fun k => literalShape v (v^n) ((v^k)^2) (shapeIndex i))
        (fun k => literalShape v (v^n) ((v^k)^2) g)
        (Boundary13State811.incident (originalIncident i)).1
        (Boundary13State811.incident (originalIncident i)).2
        (Boundary13State811.tailBits t).1 (Boundary13State811.tailBits t).2 := by
  have hcoords : momentCoordinates r=(g,volumeColumn i t) := by
    simp only [momentCoordinates,hkeep,Equiv.symm_apply_apply]
  rw [ThirdCoupledSource811.actual_quotient_component]
  simp only [hcoords,volume_column_readout]
  rw [actual_volume_moment]
  simp_rw [shape_binding]

/-! Concrete pair proofs are generated below from the retained original
zero-primitive rows. All literal selector equations are kernel reductions. -/

/-- Original zero-second-primitive symmetry row2. -/
theorem row0 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 2=
      ThirdCoupledSource811.actualQuotient130 v n 0 10 := by
  rw [selected_double_moment v n 2 0 1 0 (by decide),
    selected_double_moment v n 10 1 0 0 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 1)
      (fun k => literalShape v (v^n) ((v^k)^2) 0) 0 0 0 0)

/-- Original zero-second-primitive symmetry row3. -/
theorem row1 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 3=
      ThirdCoupledSource811.actualQuotient130 v n 0 11 := by
  rw [selected_double_moment v n 3 0 1 1 (by decide),
    selected_double_moment v n 11 1 0 1 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 1)
      (fun k => literalShape v (v^n) ((v^k)^2) 0) 0 0 0 1)

/-- Original zero-second-primitive symmetry row12. -/
theorem row2 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 6=
      ThirdCoupledSource811.actualQuotient130 v n 0 12 := by
  rw [selected_double_moment v n 6 0 5 0 (by decide),
    selected_double_moment v n 12 1 0 2 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 1)
      (fun k => literalShape v (v^n) ((v^k)^2) 0) 1 0 0 0)

/-- Original zero-second-primitive symmetry row13. -/
theorem row3 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 7=
      ThirdCoupledSource811.actualQuotient130 v n 0 13 := by
  rw [selected_double_moment v n 7 0 5 1 (by decide),
    selected_double_moment v n 13 1 0 3 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 1)
      (fun k => literalShape v (v^n) ((v^k)^2) 0) 1 0 0 1)

/-- Original zero-second-primitive symmetry row16. -/
theorem row4 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 8=
      ThirdCoupledSource811.actualQuotient130 v n 0 56 := by
  rw [selected_double_moment v n 8 0 6 0 (by decide),
    selected_double_moment v n 56 2 0 2 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 2)
      (fun k => literalShape v (v^n) ((v^k)^2) 0) 1 0 0 0)

/-- Original zero-second-primitive symmetry row17. -/
theorem row5 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 9=
      ThirdCoupledSource811.actualQuotient130 v n 0 57 := by
  rw [selected_double_moment v n 9 0 6 1 (by decide),
    selected_double_moment v n 57 2 0 3 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 2)
      (fun k => literalShape v (v^n) ((v^k)^2) 0) 1 0 0 1)

/-- Original zero-second-primitive symmetry row28. -/
theorem row6 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 16=
      ThirdCoupledSource811.actualQuotient130 v n 0 30 := by
  rw [selected_double_moment v n 16 1 1 2 (by decide),
    selected_double_moment v n 30 1 5 0 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 1)
      (fun k => literalShape v (v^n) ((v^k)^2) 1) 0 0 1 0)

/-- Original zero-second-primitive symmetry row29. -/
theorem row7 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 17=
      ThirdCoupledSource811.actualQuotient130 v n 0 31 := by
  rw [selected_double_moment v n 17 1 1 3 (by decide),
    selected_double_moment v n 31 1 5 1 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 1)
      (fun k => literalShape v (v^n) ((v^k)^2) 1) 0 0 1 1)

/-- Original zero-second-primitive symmetry row30. -/
theorem row8 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 24=
      ThirdCoupledSource811.actualQuotient130 v n 0 42 := by
  rw [selected_double_moment v n 24 1 3 2 (by decide),
    selected_double_moment v n 42 1 8 0 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 1)
      (fun k => literalShape v (v^n) ((v^k)^2) 1) 0 1 1 0)

/-- Original zero-second-primitive symmetry row31. -/
theorem row9 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 25=
      ThirdCoupledSource811.actualQuotient130 v n 0 43 := by
  rw [selected_double_moment v n 25 1 3 3 (by decide),
    selected_double_moment v n 43 1 8 1 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 1)
      (fun k => literalShape v (v^n) ((v^k)^2) 1) 0 1 1 1)

/-- Original zero-second-primitive symmetry row32. -/
theorem row10 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 34=
      ThirdCoupledSource811.actualQuotient130 v n 0 60 := by
  rw [selected_double_moment v n 34 1 6 0 (by decide),
    selected_double_moment v n 60 2 1 2 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 2)
      (fun k => literalShape v (v^n) ((v^k)^2) 1) 1 0 0 0)

/-- Original zero-second-primitive symmetry row33. -/
theorem row11 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 35=
      ThirdCoupledSource811.actualQuotient130 v n 0 61 := by
  rw [selected_double_moment v n 35 1 6 1 (by decide),
    selected_double_moment v n 61 2 1 3 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 2)
      (fun k => literalShape v (v^n) ((v^k)^2) 1) 1 0 0 1)

/-- Original zero-second-primitive symmetry row34. -/
theorem row12 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 36=
      ThirdCoupledSource811.actualQuotient130 v n 0 72 := by
  rw [selected_double_moment v n 36 1 6 2 (by decide),
    selected_double_moment v n 72 2 5 2 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 2)
      (fun k => literalShape v (v^n) ((v^k)^2) 1) 1 0 1 0)

/-- Original zero-second-primitive symmetry row35. -/
theorem row13 (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdCoupledSource811.actualQuotient130 v n 0 37=
      ThirdCoupledSource811.actualQuotient130 v n 0 73 := by
  rw [selected_double_moment v n 37 1 6 3 (by decide),
    selected_double_moment v n 73 2 5 3 (by decide)]
  simpa [shapeIndex,originalIncident,Boundary13State811.incident,
    Boundary13State811.tailBits] using
    (actual_double_moment_swap v n
      (fun k => literalShape v (v^n) ((v^k)^2) 2)
      (fun k => literalShape v (v^n) ((v^k)^2) 1) 1 0 1 1)

def leftCoordinate : Fin 14 → Fin 130 := ![2,3,6,7,8,9,16,17,24,25,34,35,36,37]
def rightCoordinate : Fin 14 → Fin 130 := ![10,11,12,13,56,57,30,31,42,43,60,61,72,73]

theorem actual_selected_pairs (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 14) :
    ThirdCoupledSource811.actualQuotient130 v n 0 (leftCoordinate r)=
      ThirdCoupledSource811.actualQuotient130 v n 0 (rightCoordinate r) := by
  fin_cases r
  · simpa [leftCoordinate,rightCoordinate] using row0 v n
  · simpa [leftCoordinate,rightCoordinate] using row1 v n
  · simpa [leftCoordinate,rightCoordinate] using row2 v n
  · simpa [leftCoordinate,rightCoordinate] using row3 v n
  · simpa [leftCoordinate,rightCoordinate] using row4 v n
  · simpa [leftCoordinate,rightCoordinate] using row5 v n
  · simpa [leftCoordinate,rightCoordinate] using row6 v n
  · simpa [leftCoordinate,rightCoordinate] using row7 v n
  · simpa [leftCoordinate,rightCoordinate] using row8 v n
  · simpa [leftCoordinate,rightCoordinate] using row9 v n
  · simpa [leftCoordinate,rightCoordinate] using row10 v n
  · simpa [leftCoordinate,rightCoordinate] using row11 v n
  · simpa [leftCoordinate,rightCoordinate] using row12 v n
  · simpa [leftCoordinate,rightCoordinate] using row13 v n
#print axioms shape_binding
#print axioms volume_column_readout
#print axioms selected_double_moment
#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms row6
#print axioms row7
#print axioms row8
#print axioms row9
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms actual_selected_pairs
end
end JonesRec.Holonomic.LowerSelectedSymmetry811
