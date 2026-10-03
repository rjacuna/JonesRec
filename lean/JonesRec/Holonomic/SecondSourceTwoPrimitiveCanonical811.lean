import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanceled811

/-! Canonical canceled common44 matrix and its actual finite primitive laws.
The upper coefficient is specialized only after cancellation of the interior
pole. Source transition is derived from the original matrix internally. -/
namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveCanonical811
open ThirdEndpointSource811 SecondSourceOriginalConnection811
open SecondSourceTwoPrimitive811 SecondSourceTwoPrimitiveBindings811
open SecondSourceTwoPrimitiveCanceled811 SecondSourceDirectVolume811
open FirstK2RemainingRows811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def weightedRecipes (kind : Fin 2) (v N Y : K) : Matrix (Fin 2) (Fin 13) K :=
  ![![weightedCoefficient0 kind v N Y,weightedCoefficient1 kind v N Y,weightedCoefficient2 kind v N Y,0,weightedCoefficient3 kind v N Y,weightedCoefficient4 kind v N Y,weightedCoefficient5 kind v N Y,weightedCoefficient6 kind v N Y,weightedCoefficient7 kind v N Y,0,weightedCoefficient8 kind v N Y,weightedCoefficient9 kind v N Y,0],
    ![0,0,0,0,0,weightedCoefficient10 kind v N Y,0,weightedCoefficient11 kind v N Y,weightedCoefficient12 kind v N Y,0,0,weightedCoefficient13 kind v N Y,weightedCoefficient14 kind v N Y]]

def weightedReduced (kind : Fin 2) (v N Y : K) (r : Fin 2) : Fin 11 → K :=
  let a := weightedRecipes kind v N Y r
  ![a 0,a 1,a 2,a 4,a 5,a 6,a 7,
    a 8-a 12*RankFourPrimitive811.gConst v N,a 10,
    a 11-a 12*RankFourPrimitive811.gSelf v N,-a 12*RankFourPrimitiveBinding811.literalBirth v N]

theorem reduced_binding (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) (r : Fin 2) (j : Fin 11) :
    weightedReduced kind v N Y r j=primitive kind v N (v^2*Y)*
      FirstK2RankFour811.reducedCoefficients v N Y r j := by
  fin_cases r <;> fin_cases j <;>
    simp [weightedReduced,weightedRecipes,FirstK2RankFour811.reducedCoefficients,
      FirstK2CoefficientRecipes811.coefficientMatrix,
      weighted_binding0 kind v N Y h,weighted_binding1 kind v N Y h,weighted_binding2 kind v N Y h,weighted_binding3 kind v N Y h,weighted_binding4 kind v N Y h,weighted_binding5 kind v N Y h,weighted_binding6 kind v N Y h,weighted_binding7 kind v N Y h,weighted_binding8 kind v N Y h,weighted_binding9 kind v N Y h,weighted_binding10 kind v N Y h,weighted_binding11 kind v N Y h,weighted_binding12 kind v N Y h,weighted_binding13 kind v N Y h,weighted_binding14 kind v N Y h]
  all_goals ring

def remainingProduct (kind : Fin 2) (v N Y Z : K) (r : Fin 2) (t : Fin 4) (c : Fin 44) : K :=
  let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm c
  weightedReduced kind v N Y r jd.1*
    tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) t jd.2

def directProduct (kind : Fin 2) (v N Y Z : K) (i : Fin 8) (t : Fin 4) (c : Fin 44) : K :=
  let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm c
  if h : jd.1.val<10 then weightedIndex kind v N Y*incidentMatrix v N Y i ⟨jd.1.val,h⟩*
    tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) t jd.2 else 0

def childProduct (kind : Fin 2) (v N Y Z : K) (t : Fin 4) (c : Fin 44) : K :=
  let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm c
  if jd.1=10 then weightedIndex kind v N Y*RankFourPrimitive811.topMultiplier v N Y*
    tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) t jd.2 else 0

def canonicalProduct (kind : Fin 2) (v N Y Z : K) : Matrix (Fin 44) (Fin 44) K :=
  fun r c =>
    let it : Fin 11 × Fin 4 := finProdFinEquiv.symm r
    ![remainingProduct kind v N Y Z 0 it.2 c,
      directProduct kind v N Y Z 0 it.2 c,
      directProduct kind v N Y Z 1 it.2 c,
      directProduct kind v N Y Z 2 it.2 c,
      remainingProduct kind v N Y Z 1 it.2 c,
      directProduct kind v N Y Z 3 it.2 c,
      directProduct kind v N Y Z 4 it.2 c,
      directProduct kind v N Y Z 5 it.2 c,
      directProduct kind v N Y Z 6 it.2 c,
      directProduct kind v N Y Z 7 it.2 c,
      childProduct kind v N Y Z it.2 c] it.1

theorem product_binding (kind : Fin 2) (v N Y Z : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) (hZ : Z ≠ 0)
    (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (r c : Fin 44) :
    canonicalProduct kind v N Y Z r c=primitive kind v N (v^2*Y)*originalConnection44 v N Y Z r c := by
  have hr (i : Fin 2) (t : Fin 4) : remainingProduct kind v N Y Z i t c=
      primitive kind v N (v^2*Y)*originalRemaining v N Y Z i t c := by
    rw [original_remaining_binding v N Y Z h hZ hQ hT i t c]
    simp only [remainingProduct,targetEntry,reduced_binding kind v N Y h,mul_assoc]
  have hd (i : Fin 8) (t : Fin 4) : directProduct kind v N Y Z i t c=
      primitive kind v N (v^2*Y)*originalDirectRow v N Y Z i t c := by
    simp only [directProduct,originalDirectRow]
    split_ifs <;> simp only [SecondSourceDirectBinding811.original_incident_binding v N Y h,
      weighted_index_binding kind v N Y h,mul_assoc,mul_zero]
  have hc (t : Fin 4) : childProduct kind v N Y Z t c=
      primitive kind v N (v^2*Y)*originalChildRow v N Y Z t c := by
    simp only [childProduct,originalChildRow]
    split_ifs
    · simp only [SecondSourceChild811.flatChildMatrix,tailNodeMatrix]
      rw [weighted_index_binding kind v N Y h,
        ← SecondSourceChild811.child_scalar_binding v N Y h]
      ring
    · simp
  rcases (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).surjective r with ⟨⟨i,t⟩,rfl⟩
  simp only [canonicalProduct,originalConnection44,Equiv.symm_apply_apply]
  fin_cases i <;> simp [hr,hd,hc]

def canonicalWeight (kind : Fin 2) (v N Y Z : K) (r : Fin 44) : Fin 44 → K :=
  canonicalProduct kind v N Y Z r-Pi.single r (primitive kind v N Y)

theorem actual_finite (kind : Fin 2) (v : K) [Ore.QGeneric v] (n k3 : ℕ) (r : Fin 44) :
    (∑ k2 ∈ Finset.range (n+1), dotProduct
      (canonicalWeight kind v (v^n) ((v^k2)^2) ((v^k3)^2) r)
      (serializedSource44 v n k2 k3))=
    dotProduct (canonicalProduct kind v (v^n) ((v^n)^2) ((v^k3)^2) r)
      (serializedSource44 v n n k3)-actualFlux kind v n 0 k3 r := by
  apply SecondSourceTwoPrimitiveFinite811.actual_contracted_finite
  · intro k2 hk
    rw [← actual_weight_at kind v n k2 k3 hk r]
    have h : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k2)^2) := by
      simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 hk
    have hv : v ≠ 0 := Ore.QGeneric.ne_zero
    have hQ := (original_shape_denominators v n n).2
    have hT : v^4*(v^n)^2-1 ≠ 0 := by
      simpa only [pow_zero,one_pow,mul_one] using (original_shape_denominators v n 0).1
    funext c
    simp only [canonicalWeight,literalWeight,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      product_binding kind v (v^n) ((v^k2)^2) ((v^k3)^2) h
        (pow_ne_zero _ (pow_ne_zero _ hv)) hQ hT]
  · rfl

#print axioms product_binding
#print axioms actual_finite
end
end JonesRec.Holonomic.SecondSourceTwoPrimitiveCanonical811
