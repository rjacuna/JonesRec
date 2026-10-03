import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanonical811
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Reuse the actual canceled88 primitive laws through a22-state core.
This is a structural coefficient binding, independent of source zero or Ann. -/
namespace JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
open SecondSourceTwoPrimitiveCanonical811 SecondSourceTwoPrimitive811
open SecondSourceDirectVolume811 FirstK2RemainingRows811 SecondSourceTwoPrimitiveCanceled811
open scoped Kronecker
noncomputable section
variable {K : Type*} [Field K]

def coreBits (r : Fin 22) : Fin 11 × Fin 2 := finProdFinEquiv.symm r

theorem flat_pair (r : Fin 22) (e : Fin 2) :
    (finProdFinEquiv (r,e) : Fin 44)=
      finProdFinEquiv ((coreBits r).1,finProdFinEquiv ((coreBits r).2,e)) := by
  fin_cases r <;> fin_cases e <;> decide

def directScalar (kind : Fin 2) (v N Y : K) (i : Fin 8) (j : Fin 11) : K :=
  if h : j.val<10 then weightedIndex kind v N Y*incidentMatrix v N Y i ⟨j.val,h⟩ else 0

def childScalar (kind : Fin 2) (v N Y : K) (j : Fin 11) : K :=
  if j=10 then weightedIndex kind v N Y*RankFourPrimitive811.topMultiplier v N Y else 0

def scalarMatrix (kind : Fin 2) (v N Y : K) (i j : Fin 11) : K :=
  ![weightedReduced kind v N Y 0 j,
    directScalar kind v N Y 0 j,directScalar kind v N Y 1 j,
    directScalar kind v N Y 2 j,weightedReduced kind v N Y 1 j,
    directScalar kind v N Y 3 j,directScalar kind v N Y 4 j,
    directScalar kind v N Y 5 j,directScalar kind v N Y 6 j,
    directScalar kind v N Y 7 j,childScalar kind v N Y j] i

theorem canonical_separated (kind : Fin 2) (v N Y Z : K)
    (i j : Fin 11) (t u : Fin 4) :
    canonicalProduct kind v N Y Z (finProdFinEquiv (i,t)) (finProdFinEquiv (j,u)) =
      scalarMatrix kind v N Y i j*tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) t u := by
  fin_cases i <;>
    simp [canonicalProduct,scalarMatrix,remainingProduct,directProduct,childProduct,
      directScalar,childScalar,ite_mul]

theorem tail_bits_pair (i e : Fin 2) :
    Boundary13State811.tailBits (finProdFinEquiv (i,e)) = (i,e) := by
  fin_cases i <;> fin_cases e <;> decide

theorem tail_pair (M : Matrix (Fin 2) (Fin 2) K) (i j e f : Fin 2) :
    tailNodeMatrix M (finProdFinEquiv (i,e)) (finProdFinEquiv (j,f)) =
      M i j*(if e=f then 1 else 0) := by
  simp only [tailNodeMatrix]
  rw [tail_bits_pair,tail_bits_pair]

def coreProduct (kind : Fin 2) (v N Y Z : K) : Matrix (Fin 22) (Fin 22) K :=
  fun r s => scalarMatrix kind v N Y (coreBits r).1 (coreBits s).1*
    ThirdSourceIndex811.nodeFlat v N Z Y (coreBits r).2 (coreBits s).2

theorem actual_product_pair (kind : Fin 2) (v N Y Z : K) (r s : Fin 22) (e f : Fin 2) :
    canonicalProduct kind v N Y Z (finProdFinEquiv (r,e)) (finProdFinEquiv (s,f)) =
      coreProduct kind v N Y Z r s*(if e=f then 1 else 0) := by
  rw [flat_pair,flat_pair,canonical_separated,tail_pair]
  exact (mul_assoc _ _ _).symm

def coreWeight (kind : Fin 2) (v N Y Z : K) : Matrix (Fin 22) (Fin 22) K :=
  fun r s => coreProduct kind v N Y Z r s-(if s=r then primitive kind v N Y else 0)

theorem actual_weight_pair (kind : Fin 2) (v N Y Z : K) (r s : Fin 22) (e f : Fin 2) :
    canonicalWeight kind v N Y Z (finProdFinEquiv (r,e)) (finProdFinEquiv (s,f)) =
      coreWeight kind v N Y Z r s*(if e=f then 1 else 0) := by
  simp only [canonicalWeight,Pi.sub_apply,Pi.single_apply,actual_product_pair,
    Equiv.apply_eq_iff_eq,Prod.mk.injEq,coreWeight]
  by_cases hs : s=r <;> by_cases he : e=f <;> simp [hs,he,eq_comm]

#print axioms actual_weight_pair
end
end JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
