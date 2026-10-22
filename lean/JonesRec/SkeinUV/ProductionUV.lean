import JonesRec.SkeinUV.ProductionAssembly
import Mathlib.Data.List.GetD

/-! The checked final assembly consumes the finite serialized slide and
peripheral column arrays. Rank, row coverage and input degree bounds are
checked before either matrix is constructed. -/
namespace JonesRec.SkeinUV.ProductionAssembly
open Polynomial ProductionConvention
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

local instance assemblyInvPair (σ : K ≃+* K) : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ

structure Dataset where
  rows : List (List ProductionPolynomial.Term)
  diagramFraming : ℤ := 0
  surfaceWrithe : ℤ := 0
  mirror : Bool := false
  slope : Option ℤ := none

def Dataset.columns (D : Dataset) (t x : Kˣ) (n : ℕ) : Columns K n where
  raw j := ProductionPolynomial.realize t x (D.rows.getD j.val [])
  diagramFraming := D.diagramFraming
  surfaceWrithe := D.surfaceWrithe
  mirror := D.mirror
  slope := D.slope

theorem Dataset.column_index (D : Dataset) (t x : Kˣ) (n : ℕ) (h : n≤D.rows.length) (j : Fin n) :
    (D.columns t x n).raw j=ProductionPolynomial.realize t x D.rows[j.val] := by
  change ProductionPolynomial.realize t x (D.rows.getD j.val [])=_
  rw [List.getD_eq_getElem D.rows [] (by omega)]

structure Input where
  rank : ℕ
  left : Dataset
  right : Dataset
  leading : List ProductionSlides.LeadingUnit
  u : Dataset
  v : Dataset

/-- Store raw columns together with bounds on the prepared inputs to
SlideReducer, including diagram framing and coefficient reflection. -/
structure Checked (K : Type*) [Field K] (t : Kˣ) (ι : K ≃+* K) where
  slides : ProductionSlides K
  u : Columns K slides.rank
  v : Columns K slides.rank
  u_degree : ∀ j, (u.prepared t ι j).natDegree≤slides.bound
  v_degree : ∀ j, (v.prepared t ι j).natDegree≤slides.bound

def Input.accepted (D : Input) (t x : Kˣ) (ι : K ≃+* K) : Prop :=
  0<D.rank ∧ 2*D.rank-2≤D.left.rows.length ∧ 2*D.rank-2≤D.right.rows.length ∧
    D.rank≤D.u.rows.length ∧ D.rank≤D.v.rows.length ∧
    2*D.rank-2≤D.leading.length ∧
    (∀ j : Fin (2*D.rank-2),
      ((D.right.columns t x _).prepared t ι j-(D.left.columns t x _).prepared t ι j).leadingCoeff=
        (D.leading.getD j.val ⟨1,0,by decide⟩).value t) ∧
    (∀ j : Fin (2*D.rank-2),
      ((D.right.columns t x _).prepared t ι j-(D.left.columns t x _).prepared t ι j).natDegree=D.rank+j.val) ∧
    (∀ j : Fin D.rank, ((D.u.columns t x _).prepared t ι j).natDegree≤3*D.rank-3) ∧
    (∀ j : Fin D.rank, ((D.v.columns t x _).prepared t ι j).natDegree≤3*D.rank-3)

def Input.build (D : Input) (t x : Kˣ) (ι : K ≃+* K) : Option (Checked K t ι) := by
  classical
  exact if h : D.accepted t x ι then
    let S : ProductionSlides K := {
      rank := D.rank
      positive := h.1
      left := (D.left.columns t x _).prepared t ι
      right := (D.right.columns t x _).prepared t ι
      degree := h.2.2.2.2.2.2.2.1 }
    some ⟨S,D.u.columns t x _,D.v.columns t x _,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩
  else none

theorem Input.build_isSome (D : Input) (t x : Kˣ) (ι : K ≃+* K) :
    (D.build t x ι).isSome=true ↔ D.accepted t x ι := by
  classical
  unfold Input.build
  split <;> simp_all

variable {t : Kˣ} {ι : K ≃+* K}

def Checked.matrices (C : Checked K t ι) :
    Matrix (Fin C.slides.rank) (Fin C.slides.rank) K × Matrix (Fin C.slides.rank) (Fin C.slides.rank) K :=
  (matrix C.slides t ι .U C.u,matrix C.slides t ι .V C.v)

/-- Exact row-major serialization: outer index i, inner index j. -/
def rowMajor {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : List (List K) :=
  List.ofFn (fun i => List.ofFn (fun j => A i j))

theorem rowMajor_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ((rowMajor A).getD i.val []).getD j.val 0=A i j := by simp [rowMajor,List.getD_eq_getElem,i.isLt,j.isLt]

/-- Assemble both matrices from one independently evaluated slide family.
The hypotheses concern raw diagram meanings, the chosen basis and coefficient
reflection; none asserts correctness of a reduced column or computed matrix. -/
theorem Checked.correct (C : Checked K t ι) (hι : ι (t:K)=(t:K)⁻¹)
    (meaning : K[X] →ₗ[K] M) (basis : (Fin C.slides.rank → K) ≃ₗ[K] M)
    (hbasis : ∀ v, basis v=meaning (C.slides.reducer.reconstruct v))
    (hslides : ∀ j, meaning (C.slides.right j)=meaning (C.slides.left j))
    (ρu : M ≃ₛₗ[(sigma ι C.u.mirror).toRingHom] M)
    (ρv : M ≃ₛₗ[(sigma ι C.v.mirror).toRingHom] M)
    (htu : ∀ p, meaning (p.map (sigma ι C.u.mirror).toRingHom)=ρu (meaning p))
    (htv : ∀ p, meaning (p.map (sigma ι C.v.mirror).toRingHom)=ρv (meaning p))
    (U V : M →ₗ[K] M)
    (hu : ∀ j, meaning (C.u.raw j)=U (basis (Pi.single j 1)))
    (hv : ∀ j, meaning (C.v.raw j)=V (basis (Pi.single j 1))) :
    C.matrices =
      (LinearMap.toMatrix' (basis.symm.toLinearMap.comp
        ((intended C.u t .U ι ρu U).comp basis.toLinearMap)),
       LinearMap.toMatrix' (basis.symm.toLinearMap.comp
        ((intended C.v t .V ι ρv V).comp basis.toLinearMap))) := by
  exact Prod.ext
    (matrix_operator C.slides t ι hι .U C.u meaning basis hbasis hslides ρu htu U hu C.u_degree)
    (matrix_operator C.slides t ι hι .V C.v meaning basis hbasis hslides ρv htv V hv C.v_degree)

end
end JonesRec.SkeinUV.ProductionAssembly
#print axioms JonesRec.SkeinUV.ProductionAssembly.Input.build_isSome
#print axioms JonesRec.SkeinUV.ProductionAssembly.Checked.correct
#print axioms JonesRec.SkeinUV.ProductionAssembly.rowMajor_entry

namespace JonesRec.SkeinUV.ProductionAssembly
open Polynomial ProductionConvention
noncomputable section
variable {K : Type*} [Field K]

/-- The mirror flag is exactly the serialized a -> -a operation; x,y and the
column index are unchanged. Diagram framing changes sign under this operation. -/
theorem Dataset.prepared_terms (D : Dataset) (t x : Kˣ) (ι : K ≃+* K)
    (ht : ι (t:K)=(t:K)⁻¹) (hx : ι (x:K)=(x:K)) (n : ℕ) (j : Fin n) :
    (D.columns t x n).prepared t ι j =
      C (Framing.factor t (signedFraming D.mirror D.diagramFraming)) *
        ProductionPolynomial.realize t x
          (if D.mirror then (D.rows.getD j.val []).map ProductionPolynomial.Term.mirror
            else D.rows.getD j.val []) := by
  rw [Columns.prepared,prepare_eq t ι ht]
  change C _ * reflected ι D.mirror (ProductionPolynomial.realize t x _) = _
  cases hm : D.mirror with
  | false => simp [Dataset.columns,reflected,sigma,hm]
  | true =>
    simp only [Dataset.columns,reflected,sigma,hm,ite_true]
    rw [ProductionPolynomial.mirror_realize t x ι ht hx]

end
end JonesRec.SkeinUV.ProductionAssembly
#print axioms JonesRec.SkeinUV.ProductionAssembly.Dataset.prepared_terms
