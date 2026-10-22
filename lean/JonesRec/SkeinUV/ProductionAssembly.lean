import JonesRec.SkeinUV.ProductionSlides
import JonesRec.SkeinUV.ProductionReduction
import JonesRec.SkeinUV.ProductionPolynomial
import JonesRec.SkeinUV.FramedColumns
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Actual U/V matrix assembly: finite slide differences, normalization,
coefficient transport, optional mirror, and the final surface/slope framing.
Geometric meaning of the input diagrams and the Lê basis remain separate inputs. -/
namespace JonesRec.SkeinUV.ProductionAssembly
open Polynomial ProductionConvention
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

local instance equivInvPair (σ : K ≃+* K) : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

inductive Side where | U | V deriving DecidableEq, Repr

def Side.defaultSlope : Side → ℤ | .U => 0 | .V => 1

structure Columns (K : Type*) [Field K] (rank : ℕ) where
  raw : Fin rank → K[X]
  diagramFraming : ℤ
  surfaceWrithe : ℤ
  mirror : Bool
  slope : Option ℤ := none

def Columns.slopeValue {n : ℕ} (D : Columns K n) (side : Side) := D.slope.getD side.defaultSlope

def Columns.prepared {n : ℕ} (D : Columns K n) (t : Kˣ) (ι : K ≃+* K) (j : Fin n) :=
  prepare t ι D.mirror D.diagramFraming (D.raw j)

def matrix (S : ProductionSlides K) (t : Kˣ) (ι : K ≃+* K)
    (side : Side) (D : Columns K S.rank) : Matrix (Fin S.rank) (Fin S.rank) K :=
  Framing.factor t (-D.surfaceWrithe-D.slopeValue side) • S.reducer.assemble (D.prepared t ι)

/-- Entry (i,j) is coefficient i of the reduced j-th input, with the final
scalar applied once. This is precisely SlideReducer.columns(...)*factor. -/
theorem matrix_entry (S : ProductionSlides K) (t : Kˣ) (ι : K ≃+* K)
    (side : Side) (D : Columns K S.rank) (i j : Fin S.rank) :
    matrix S t ι side D i j = Framing.factor t (-D.surfaceWrithe-D.slopeValue side) *
      (S.reducer.reduce (D.prepared t ι j)).coeff i.val := rfl

/-- Coefficient-conjugation transports a linear geometric insertion to the
mirrored convention. -/
def conjugate (σ : K ≃+* K) (ρ : M ≃ₛₗ[σ.toRingHom] M) (L : M →ₗ[K] M) : M →ₗ[K] M where
  toFun v := ρ (L (ρ.symm v))
  map_add' v w := by simp
  map_smul' c v := by simp [map_smulₛₗ]

def intended {n : ℕ} (D : Columns K n) (t : Kˣ) (side : Side) (ι : K ≃+* K)
    (ρ : M ≃ₛₗ[(sigma ι D.mirror).toRingHom] M) (L : M →ₗ[K] M) : M →ₗ[K] M :=
  Framing.factor t (totalFraming D.mirror D.diagramFraming D.surfaceWrithe (D.slopeValue side)) •
    conjugate (sigma ι D.mirror) ρ L

theorem reconstruct_single (S : ProductionSlides K) (j : Fin S.rank) :
    S.reducer.reconstruct (Pi.single j (1:K))=X^j.val := by
  classical
  simp [NormalizedSlides.reconstruct,Pi.single_apply]

theorem basis_fixed (S : ProductionSlides K) (meaning : K[X] →ₗ[K] M)
    (basis : (Fin S.rank → K) ≃ₗ[K] M)
    (hbasis : ∀ v, basis v=meaning (S.reducer.reconstruct v))
    (σ : K ≃+* K) (ρ : M ≃ₛₗ[σ.toRingHom] M)
    (htransport : ∀ p, meaning (p.map σ.toRingHom)=ρ (meaning p)) (j : Fin S.rank) :
    ρ (basis (Pi.single j 1))=basis (Pi.single j 1) := by
  have hb : basis (Pi.single j 1)=meaning (X^j.val) := by
    rw [hbasis]
    exact congrArg meaning (reconstruct_single S j)
  calc
    ρ (basis (Pi.single j 1)) = ρ (meaning (X^j.val)) := congrArg ρ hb
    _ = meaning ((X^j.val).map σ.toRingHom) := (htransport _).symm
    _ = meaning (X^j.val) := by simp
    _ = basis (Pi.single j 1) := hb.symm

/-- The normalized rows vanish because the actual left/right slide diagrams
have the same meaning; no normalized-row or computed-matrix equality is assumed. -/
theorem column_coordinates (S : ProductionSlides K) (t : Kˣ) (ι : K ≃+* K)
    (hι : ι (t:K)=(t:K)⁻¹) (side : Side) (D : Columns K S.rank)
    (meaning : K[X] →ₗ[K] M) (basis : (Fin S.rank → K) ≃ₗ[K] M)
    (hbasis : ∀ v, basis v=meaning (S.reducer.reconstruct v))
    (hslides : ∀ j, meaning (S.right j)=meaning (S.left j))
    (ρ : M ≃ₛₗ[(sigma ι D.mirror).toRingHom] M)
    (htransport : ∀ p, meaning (p.map (sigma ι D.mirror).toRingHom)=ρ (meaning p))
    (L : M →ₗ[K] M)
    (hdiagrams : ∀ j, meaning (D.raw j)=L (basis (Pi.single j 1)))
    (hdegree : ∀ j, (D.prepared t ι j).natDegree≤S.bound) (j : Fin S.rank) :
    (fun i => matrix S t ι side D i j)=
      basis.symm (intended D t side ι ρ L (basis (Pi.single j 1))) := by
  apply S.reducer.framed_insertion_coordinates meaning basis hbasis (S.normalized_relation meaning hslides)
    (D.prepared t ι) (Framing.factor t (-D.surfaceWrithe-D.slopeValue side)) (intended D t side ι ρ L) ?_ hdegree j
  intro k
  change Fin S.rank at k
  erw [Columns.prepared,prepare_eq t ι hι,← smul_eq_C_mul,map_smul,reflected,htransport,hdiagrams]
  change _ = Framing.factor t (totalFraming D.mirror D.diagramFraming D.surfaceWrithe (D.slopeValue side)) • ρ (L (ρ.symm (basis (Pi.single k 1))))
  have hfixed := basis_fixed S meaning basis hbasis _ ρ htransport k
  have hinv : ρ.symm (basis (Pi.single k 1))=basis (Pi.single k 1) := by
    calc
      ρ.symm (basis (Pi.single k 1)) = ρ.symm (ρ (basis (Pi.single k 1))) := congrArg ρ.symm hfixed.symm
      _ = basis (Pi.single k 1) := ρ.symm_apply_apply _
  rw [hinv,smul_smul]
  congr 1
  rw [← sigma_factor t ι hι D.mirror D.diagramFraming,combined_factor t ι hι]

/-- The output matrix represents the intended operator on every vector,
not merely on the tested basis columns. -/
theorem matrix_operator (S : ProductionSlides K) (t : Kˣ) (ι : K ≃+* K)
    (hι : ι (t:K)=(t:K)⁻¹) (side : Side) (D : Columns K S.rank)
    (meaning : K[X] →ₗ[K] M) (basis : (Fin S.rank → K) ≃ₗ[K] M)
    (hbasis : ∀ v, basis v=meaning (S.reducer.reconstruct v))
    (hslides : ∀ j, meaning (S.right j)=meaning (S.left j))
    (ρ : M ≃ₛₗ[(sigma ι D.mirror).toRingHom] M)
    (htransport : ∀ p, meaning (p.map (sigma ι D.mirror).toRingHom)=ρ (meaning p))
    (L : M →ₗ[K] M)
    (hdiagrams : ∀ j, meaning (D.raw j)=L (basis (Pi.single j 1)))
    (hdegree : ∀ j, (D.prepared t ι j).natDegree≤S.bound) :
    matrix S t ι side D = LinearMap.toMatrix'
      (basis.symm.toLinearMap.comp ((intended D t side ι ρ L).comp basis.toLinearMap)) := by
  ext i j
  exact congrFun (column_coordinates S t ι hι side D meaning basis hbasis hslides ρ htransport L hdiagrams hdegree j) i

end
end JonesRec.SkeinUV.ProductionAssembly
#print axioms JonesRec.SkeinUV.ProductionAssembly.column_coordinates
#print axioms JonesRec.SkeinUV.ProductionAssembly.matrix_operator

namespace JonesRec.SkeinUV.ProductionAssembly
open Polynomial
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

theorem matrix_entry_while (S : ProductionSlides K) (t : Kˣ) (ι : K ≃+* K)
    (side : Side) (D : Columns K S.rank) (i j : Fin S.rank)
    (hd : (D.prepared t ι j).natDegree≤S.bound) :
    matrix S t ι side D i j=Framing.factor t (-D.surfaceWrithe-D.slopeValue side) *
      (S.reducer.whileReduce (D.prepared t ι j)).coeff i.val := by
  rw [matrix_entry,NormalizedSlides.reduce_eq_while _ _ hd]

/-- Convert coordinate-matrix equality to equality of actions on arbitrary
skein vectors. The vector is a column vector throughout. -/
theorem coordinates_action {n : ℕ} (basis : (Fin n → K) ≃ₗ[K] M)
    (L : M →ₗ[K] M) (A : Matrix (Fin n) (Fin n) K)
    (h : A=LinearMap.toMatrix' (basis.symm.toLinearMap.comp (L.comp basis.toLinearMap)))
    (v : Fin n → K) : basis (Matrix.mulVec A v)=L (basis v) := by
  rw [h,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  simp

end
end JonesRec.SkeinUV.ProductionAssembly
#print axioms JonesRec.SkeinUV.ProductionAssembly.coordinates_action
