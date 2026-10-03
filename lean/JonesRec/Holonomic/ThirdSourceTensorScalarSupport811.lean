import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811

/-! A conservative support mask derived from the actual scalar matrix.
True entries need not be nonzero. False entries are proved zero without
regularity assumptions or exported rational identities. -/
namespace JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]

def scalarSupport : Matrix (Fin 11) (Fin 11) Bool :=
  ![![true,true,true,true,true,true,true,true,true,true,false],
    ![true,true,true,true,false,false,false,false,false,false,false],
    ![false,false,true,false,false,false,false,false,false,false,false],
    ![false,false,false,true,false,false,false,false,false,false,false],
    ![false,false,false,false,true,false,true,true,false,true,true],
    ![false,false,false,false,true,true,false,true,true,false,false],
    ![false,false,false,false,true,false,true,true,false,true,false],
    ![false,false,false,false,false,false,false,true,false,false,false],
    ![false,false,false,false,false,false,false,false,true,false,false],
    ![false,false,false,false,false,false,false,false,false,true,false],
    ![false,false,false,false,false,false,false,false,false,false,true]]

set_option maxHeartbeats 2000000 in
theorem scalarMatrix_zero_of_support (kind : Fin 2) (v N Y : K)
    (i j : Fin 11) (h : scalarSupport i j = false) :
    scalarMatrix kind v N Y i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [scalarSupport, scalarMatrix, directScalar, childScalar,
      SecondSourceDirectVolume811.incidentMatrix,
      SecondSourceTwoPrimitiveCanonical811.weightedReduced,
      SecondSourceTwoPrimitiveCanonical811.weightedRecipes]

theorem coreWeight_zero_of_scalar_support (kind : Fin 2) (v N Y Z : K)
    (r s : Fin 22) (hsr : s ≠ r)
    (h : scalarSupport (coreBits r).1 (coreBits s).1 = false) :
    coreWeight kind v N Y Z r s = 0 := by
  simp [coreWeight, coreProduct, hsr,
    scalarMatrix_zero_of_support kind v N Y _ _ h]

#print axioms scalarMatrix_zero_of_support
#print axioms coreWeight_zero_of_scalar_support
end
end JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
