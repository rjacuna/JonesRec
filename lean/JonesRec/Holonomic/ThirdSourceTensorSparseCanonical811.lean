import JonesRec.Holonomic.ThirdSourceTensorScalarSupport811
import JonesRec.Holonomic.ThirdSourceTensorCanonicalSupport811
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811

/-! Conservative sparse reconstruction of the actual source matrices. Omitted
entries are zero by their definitions, not by sampled or exported zero data. -/
namespace JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]

/-- Diagonal entries are retained because the primitive subtraction acts there. -/
def coreSupport (r s : Fin 22) : Bool :=
  if s = r then true else
    if (coreBits r).2 = 1 ∧ (coreBits s).2 = 0 then false else
      scalarSupport (coreBits r).1 (coreBits s).1

theorem coreWeight_zero_of_coreSupport (kind : Fin 2) (v N Y Z : K)
    (r s : Fin 22) (h : coreSupport r s = false) :
    coreWeight kind v N Y Z r s = 0 := by
  by_cases hdiag : s = r
  · simp [coreSupport,hdiag] at h
  · by_cases hleaf : (coreBits r).2 = 1 ∧ (coreBits s).2 = 0
    · exact coreWeight_lower_leaf_zero kind v N Y Z r s hleaf.1 hleaf.2
    · have hs : scalarSupport (coreBits r).1 (coreBits s).1 = false := by
        simpa [coreSupport,hdiag,hleaf] using h
      exact coreWeight_zero_of_scalar_support kind v N Y Z r s hdiag hs

def sparseCoreWeight (kind : Fin 2) (v N Y Z : K) : Matrix (Fin 22) (Fin 22) K :=
  fun r s => if coreSupport r s then coreWeight kind v N Y Z r s else 0

theorem sparseCoreWeight_eq_actual (kind : Fin 2) (v N Y Z : K) :
    sparseCoreWeight kind v N Y Z = coreWeight kind v N Y Z := by
  funext r s
  cases h : coreSupport r s
  · simp [sparseCoreWeight,h,coreWeight_zero_of_coreSupport kind v N Y Z r s h]
  · simp [sparseCoreWeight,h]

#print axioms coreWeight_zero_of_coreSupport
#print axioms sparseCoreWeight_eq_actual
end
end JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811

namespace JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
def selectedSupport (r : Fin 65) (s : Fin 22) : Bool :=
  decide (s = (coreCoordinates r).2)

def sparseCoreSelected (v N Y : K) : Matrix (Fin 65) (Fin 22) K :=
  fun r s => if selectedSupport r s then coreSelected v N Y r s else 0

theorem sparseCoreSelected_eq_actual (v N Y : K) :
    sparseCoreSelected v N Y = coreSelected v N Y := by
  funext r s
  by_cases h : s = (coreCoordinates r).2 <;>
    simp [sparseCoreSelected,selectedSupport,coreSelected,h]

#print axioms sparseCoreSelected_eq_actual
end
end JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
