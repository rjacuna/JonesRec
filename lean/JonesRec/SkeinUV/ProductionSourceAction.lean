import JonesRec.SkeinUV.ProducerAssembly
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Final assembly as an action of the retained source columns.

No separately supplied insertion operator or semilinear transport is needed:
we extend the prepared source columns linearly. Degree bounds come from the
accepted assembly. Unconditionally, the output differs from these insertions
by a finite combination of the original slide rows. The upstream geometric
slide identification then gives equality in the native TL target. -/
namespace JonesRec.SkeinUV.ProductionAssembly
open Polynomial ProductionConvention
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The unreduced, framed source insertion, extended linearly in its basis
index. This is defined before reduction and independently of either matrix. -/
def Columns.sourceAction {n : ℕ} (D : Columns K n) (t : Kˣ)
    (ι : K ≃+* K) (side : Side) (meaning : K[X] →ₗ[K] M) :
    (Fin n → K) →ₗ[K] M where
  toFun v := ∑ j, v j • (Framing.factor t (-D.surfaceWrithe-D.slopeValue side) •
    meaning (D.prepared t ι j))
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_smul,Finset.smul_sum,mul_assoc]

/-- Decode coordinates as the corresponding powers of the native meridian. -/
def coordinates (S : ProductionSlides K) (meaning : K[X] →ₗ[K] M) :
    (Fin S.rank → K) →ₗ[K] M where
  toFun v := ∑ i, v i • meaning (X^i.val)
  map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_smul,Finset.smul_sum]

@[simp] theorem coordinates_reconstruct (S : ProductionSlides K)
    (meaning : K[X] →ₗ[K] M) (v : Fin S.rank → K) :
    coordinates S meaning v=meaning (S.reducer.reconstruct v) := by
  change (∑ i, v i • meaning (X^i.val))=meaning (∑ i, C (v i)*X^i.val)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_C_mul,map_smul]

/-- Entire-vector correctness; source columns are not assumed to be columns
of an independently supplied operator. -/
theorem source_action (S : ProductionSlides K) (t : Kˣ) (ι : K ≃+* K)
    (side : Side) (D : Columns K S.rank) (meaning : K[X] →ₗ[K] M)
    (hslides : ∀ j, meaning (S.right j)=meaning (S.left j))
    (hdegree : ∀ j, (D.prepared t ι j).natDegree≤S.bound)
    (v : Fin S.rank → K) :
    coordinates S meaning (Matrix.mulVec (matrix S t ι side D) v)=
      D.sourceAction t ι side meaning v := by
  have hcolumn (j : Fin S.rank) :
      coordinates S meaning (fun i => matrix S t ι side D i j)=
        Framing.factor t (-D.surfaceWrithe-D.slopeValue side) •
          meaning (D.prepared t ι j) := by
    change coordinates S meaning
      (Framing.factor t (-D.surfaceWrithe-D.slopeValue side) •
        (fun i => S.reducer.assemble (D.prepared t ι) i j))=_
    erw [map_smul,coordinates_reconstruct]
    erw [S.reducer.column_semantics meaning (S.normalized_relation meaning hslides)
      (D.prepared t ι) j (hdegree j)]
  have hv : Matrix.mulVec (matrix S t ι side D) v=
      ∑ j, v j • (fun i => matrix S t ι side D i j) := by
    ext i
    simp [Matrix.mulVec,dotProduct,mul_comm]
  rw [hv,map_sum]
  simp only [map_smul,hcolumn,Columns.sourceAction,LinearMap.coe_mk,AddHom.coe_mk]

end
end JonesRec.SkeinUV.ProductionAssembly

namespace JonesRec.SkeinUV.ProductionAssembly
open Polynomial ProductionConvention
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable {t x : Kˣ} {ι : K ≃+* K}

/-- Both actions use the degree bounds already stored by acceptance. No
basis equivalence, coefficient-transport law, or operator binding is assumed. -/
theorem Checked.source_actions (C : Checked K t ι) (meaning : K[X] →ₗ[K] M)
    (hslides : ∀ j, meaning (C.slides.right j)=meaning (C.slides.left j))
    (v : Fin C.slides.rank → K) :
    coordinates C.slides meaning (Matrix.mulVec C.matrices.1 v)=
      C.u.sourceAction t ι .U meaning v ∧
    coordinates C.slides meaning (Matrix.mulVec C.matrices.2 v)=
      C.v.sourceAction t ι .V meaning v :=
  ⟨source_action C.slides t ι .U C.u meaning hslides C.u_degree v,
   source_action C.slides t ι .V C.v meaning hslides C.v_degree v⟩

/-- Accepted assembly reconstructed from the source arrays. -/
def Input.checked (D : Input) (t x : Kˣ) (ι : K ≃+* K)
    (h : D.accepted t x ι) : Checked K t ι :=
  let S : ProductionSlides K := {
    rank := D.rank
    positive := h.1
    left := (D.left.columns t x _).prepared t ι
    right := (D.right.columns t x _).prepared t ι
    degree := h.2.2.2.2.2.2.2.1 }
  ⟨S,D.u.columns t x _,D.v.columns t x _,
    h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩

/-- A returned assembly is exactly the one built from these source arrays;
its columns cannot be independently replaced. -/
theorem Input.build_source {D : Input} {C : Checked K t ι}
    (hb : D.build t x ι=some C) :
    ∃ h : D.accepted t x ι, C=D.checked t x ι h := by
  classical
  unfold Input.build at hb
  split at hb
  · rename_i h
    exact ⟨h,(Option.some.inj hb).symm⟩
  · simp at hb

end
end JonesRec.SkeinUV.ProductionAssembly

namespace JonesRec.SkeinUV.Producer.Certificate
open Polynomial ProductionAssembly
noncomputable section
variable {C K M : Type*} [DecidableEq C] [Field K] [AddCommGroup M] [Module K M]
variable {t x : Kˣ} {ι : K ≃+* K}

/-- Decode the actual published row-major array in its checked dimension. -/
def outputMatrix (rows : List (List K)) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => (rows.getD i.val []).getD j.val 0

@[simp] theorem outputMatrix_rowMajor {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    outputMatrix (rowMajor A) n=A := by
  ext i j
  exact rowMajor_entry A i j

/-- The public serialized matrices act as the unreduced source insertions
on every vector. All degree bounds, column arrays, conventions, and matrix
serialization come from this successful result. The remaining premise is
precisely the separately scoped geometric slide relation. -/
theorem Result.output_source_actions {R : Request C} (Z : Result R t x ι)
    (meaning : K[X] →ₗ[K] M)
    (hslides : ∀ j, meaning (Z.checked.slides.right j)=meaning (Z.checked.slides.left j)) :
    ∃ h : Z.source.input.accepted t x ι,
      ∀ v : Fin R.rank → K,
      coordinates (Z.source.input.checked t x ι h).slides meaning
          (Matrix.mulVec (outputMatrix Z.output.1 R.rank) v)=
        (Z.source.input.u.columns t x R.rank).sourceAction t ι .U meaning v ∧
      coordinates (Z.source.input.checked t x ι h).slides meaning
          (Matrix.mulVec (outputMatrix Z.output.2 R.rank) v)=
        (Z.source.input.v.columns t x R.rank).sourceAction t ι .V meaning v := by
  rcases Z with ⟨P,checked,hb⟩
  obtain ⟨h,rfl⟩ := Input.build_source hb
  refine ⟨h,fun v => ?_⟩
  let c := P.input.checked t x ι h
  change coordinates c.slides meaning
      (Matrix.mulVec (outputMatrix (rowMajor c.matrices.1) c.slides.rank) v)=
        c.u.sourceAction t ι .U meaning v ∧
    coordinates c.slides meaning
      (Matrix.mulVec (outputMatrix (rowMajor c.matrices.2) c.slides.rank) v)=
        c.v.sourceAction t ι .V meaning v
  simp only [outputMatrix_rowMajor]
  exact c.source_actions meaning hslides v

end
end JonesRec.SkeinUV.Producer.Certificate

#print axioms JonesRec.SkeinUV.ProductionAssembly.source_action
#print axioms JonesRec.SkeinUV.ProductionAssembly.Checked.source_actions
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.output_source_actions

namespace JonesRec.SkeinUV.Producer.Certificate
open Polynomial ProductionAssembly
noncomputable section
variable {C K M : Type*} [DecidableEq C] [Field K] [AddCommGroup M] [Module K M]
variable {t x : Kˣ} {ι : K ≃+* K}

/-- Source-only statement of both output actions, with no auxiliary acceptance
witness or independently chosen compiled columns in its conclusion. -/
theorem Result.output_actions {R : Request C} (Z : Result R t x ι)
    (meaning : K[X] →ₗ[K] M)
    (hslides : ∀ j, meaning (Z.checked.slides.right j)=meaning (Z.checked.slides.left j))
    (v : Fin R.rank → K) :
    (∑ i, (Matrix.mulVec (outputMatrix Z.output.1 R.rank) v) i • meaning (X^i.val))=
      (Z.source.input.u.columns t x R.rank).sourceAction t ι .U meaning v ∧
    (∑ i, (Matrix.mulVec (outputMatrix Z.output.2 R.rank) v) i • meaning (X^i.val))=
      (Z.source.input.v.columns t x R.rank).sourceAction t ι .V meaning v := by
  obtain ⟨h,haction⟩ := Z.output_source_actions meaning hslides
  exact haction v

/-- Source framing has already been included by the native producer. Assembly
only reflects its coefficients and applies the final surface/slope factor. -/
theorem Options.sourceAction (O : Options) (rows : List (List ProductionPolynomial.Term))
    (t x : Kˣ) (ι : K ≃+* K) (side : Side) (meaning : K[X] →ₗ[K] M)
    {n : ℕ} (v : Fin n → K) :
    ((O.dataset rows).columns t x n).sourceAction t ι side meaning v=
      ∑ j, v j • (Framing.factor t (-O.surfaceWrithe-O.slope.getD side.defaultSlope) •
        meaning (ProductionConvention.reflected ι O.mirror
          (ProductionPolynomial.realize t x (rows.getD j.val [])))) := by
  simp [ProductionAssembly.Columns.sourceAction,Options.dataset,Dataset.columns,
    Columns.slopeValue,Columns.prepared,ProductionConvention.prepare,Framing.factor,
    ProductionConvention.reflected]

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.output_actions
#print axioms JonesRec.SkeinUV.Producer.Certificate.Options.sourceAction

namespace JonesRec.SkeinUV.Producer.Certificate
open ProductionAssembly
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]
variable {t x : Kˣ} {ι : K ≃+* K}

/-- All source indices used by the two matrices and the slide reduction are
present in the retained source arrays. No missing row is justified by getD. -/
theorem Result.source_coverage {R : Request C} (Z : Result R t x ι) :
    2*R.rank-2≤Z.source.left.rows.length ∧
    2*R.rank-2≤Z.source.right.rows.length ∧
    R.rank≤Z.source.u.rows.length ∧ R.rank≤Z.source.v.rows.length := by
  obtain ⟨h,_⟩ := Input.build_source Z.binding
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

/-- Both published arrays are square, with the original requested rank. -/
theorem Result.output_shape {R : Request C} (Z : Result R t x ι) :
    Z.output.1.length=R.rank ∧ Z.output.2.length=R.rank ∧
    (∀ row∈Z.output.1, row.length=R.rank) ∧
    (∀ row∈Z.output.2, row.length=R.rank) := by
  rcases Z with ⟨P,checked,hb⟩
  obtain ⟨h,rfl⟩ := Input.build_source hb
  simp only [Result.output,rowMajor,List.length_ofFn,List.mem_ofFn]
  refine ⟨rfl,rfl,?_,?_⟩
  all_goals
    intro row hr
    obtain ⟨i,rfl⟩ := hr
    simp only [List.length_ofFn]
    rfl

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.source_coverage
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.output_shape

namespace JonesRec.SkeinUV
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Relations generated by the actual right-minus-left source polynomials.
This is a subspace of the existing TL polynomial algebra, not a new quotient. -/
def ProductionSlides.rawRelations (S : ProductionSlides K) : Submodule K K[X] :=
  Submodule.span K (Set.range S.raw)

theorem ProductionSlides.normalized_mem_rawRelations (S : ProductionSlides K)
    (d : ℕ) (hr : S.rank≤d) (hb : d≤S.bound) :
    S.reducer.row d ∈ S.rawRelations := by
  change S.normalizedRow d ∈ S.rawRelations
  rw [ProductionSlides.normalizedRow,dif_pos ⟨hr,hb⟩]
  change C (S.raw (S.index d hr hb)).leadingCoeff⁻¹ * S.raw (S.index d hr hb) ∈ _
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

theorem ProductionSlides.normalizedRelations_le (S : ProductionSlides K) :
    S.reducer.relations≤S.rawRelations := by
  apply Submodule.span_le.mpr
  rintro p ⟨d,hd,rfl⟩
  exact S.normalized_mem_rawRelations d hd.1 hd.2

end
end JonesRec.SkeinUV

namespace JonesRec.SkeinUV.ProductionAssembly
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Unconditional algebraic certificate: the original source action and
published coordinate action differ by actual source slide relations. -/
theorem source_action_relation (S : ProductionSlides K) (t : Kˣ) (ι : K ≃+* K)
    (side : Side) (D : Columns K S.rank)
    (hdegree : ∀ j, (D.prepared t ι j).natDegree≤S.bound)
    (v : Fin S.rank → K) :
    D.sourceAction t ι side (LinearMap.id : K[X] →ₗ[K] K[X]) v -
      coordinates S (LinearMap.id : K[X] →ₗ[K] K[X])
        (Matrix.mulVec (matrix S t ι side D) v) ∈ S.rawRelations := by
  let f := Framing.factor t (-D.surfaceWrithe-D.slopeValue side)
  have hc (j : Fin S.rank) :
      f • D.prepared t ι j -
        coordinates S (LinearMap.id : K[X] →ₗ[K] K[X])
          (fun i => matrix S t ι side D i j) ∈ S.rawRelations := by
    change f • D.prepared t ι j -
      coordinates S (LinearMap.id : K[X] →ₗ[K] K[X])
        (f • (fun i => S.reducer.assemble (D.prepared t ι) i j)) ∈ _
    erw [map_smul,coordinates_reconstruct]
    change f • D.prepared t ι j -
      f • S.reducer.reconstruct (fun i => S.reducer.assemble (D.prepared t ι) i j) ∈ _
    erw [S.reducer.column_reconstruct (D.prepared t ι) j (hdegree j)]
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (S.normalizedRelations_le
      (S.reducer.reduce_difference _ (hdegree j)))
  have hv : Matrix.mulVec (matrix S t ι side D) v=
      ∑ j, v j • (fun i => matrix S t ι side D i j) := by
    ext i
    simp [Matrix.mulVec,dotProduct,mul_comm]
  rw [hv,map_sum]
  simp only [map_smul]
  change (∑ j : Fin S.rank, v j • (f • D.prepared t ι j)) -
    (∑ j, v j • coordinates S (LinearMap.id : K[X] →ₗ[K] K[X])
      (fun i => matrix S t ι side D i j)) ∈ S.rawRelations
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro j _
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (hc j)

/-- Both final matrices have unconditional source-relation certificates;
all degree bounds come from the successful assembly. -/
theorem Checked.source_relations {t : Kˣ} {ι : K ≃+* K} (C : Checked K t ι)
    (v : Fin C.slides.rank → K) :
    C.u.sourceAction t ι .U (LinearMap.id : K[X] →ₗ[K] K[X]) v -
      coordinates C.slides (LinearMap.id : K[X] →ₗ[K] K[X])
        (Matrix.mulVec C.matrices.1 v) ∈ C.slides.rawRelations ∧
    C.v.sourceAction t ι .V (LinearMap.id : K[X] →ₗ[K] K[X]) v -
      coordinates C.slides (LinearMap.id : K[X] →ₗ[K] K[X])
        (Matrix.mulVec C.matrices.2 v) ∈ C.slides.rawRelations :=
  ⟨source_action_relation C.slides t ι .U C.u C.u_degree v,
   source_action_relation C.slides t ι .V C.v C.v_degree v⟩

end
end JonesRec.SkeinUV.ProductionAssembly
#print axioms JonesRec.SkeinUV.ProductionAssembly.source_action_relation
#print axioms JonesRec.SkeinUV.ProductionAssembly.Checked.source_relations

namespace JonesRec.SkeinUV.Producer.Certificate
open Polynomial ProductionAssembly
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]
variable {t x : Kˣ} {ι : K ≃+* K}

/-- Complete algebraic output certificate, with no geometric hypotheses:
for each input vector, both unreduced native-source insertions differ from
the published answers by finite combinations of the ORIGINAL slide rows.
No quotient, basis assertion, slide equality, or supplied residual is used. -/
theorem Result.output_slide_combinations {R : Request C} (Z : Result R t x ι)
    (v : Fin R.rank → K) :
    ∃ cu cv : Fin (2*R.rank-2) → K,
      (Z.source.input.u.columns t x R.rank).sourceAction t ι .U
          (LinearMap.id : K[X] →ₗ[K] K[X]) v -
        (∑ i, (Matrix.mulVec (outputMatrix Z.output.1 R.rank) v) i • X^i.val)=
        ∑ j, cu j • (((Z.source.input.right.columns t x (2*R.rank-2)).prepared t ι j)-
          ((Z.source.input.left.columns t x (2*R.rank-2)).prepared t ι j)) ∧
      (Z.source.input.v.columns t x R.rank).sourceAction t ι .V
          (LinearMap.id : K[X] →ₗ[K] K[X]) v -
        (∑ i, (Matrix.mulVec (outputMatrix Z.output.2 R.rank) v) i • X^i.val)=
        ∑ j, cv j • (((Z.source.input.right.columns t x (2*R.rank-2)).prepared t ι j)-
          ((Z.source.input.left.columns t x (2*R.rank-2)).prepared t ι j)) := by
  rcases Z with ⟨P,checked,hb⟩
  obtain ⟨h,rfl⟩ := Input.build_source hb
  let c := P.input.checked t x ι h
  obtain ⟨hu,hv⟩ := c.source_relations v
  obtain ⟨cu,hcu⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
  obtain ⟨cv,hcv⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
  refine ⟨cu,cv,?_,?_⟩
  · change c.u.sourceAction t ι .U (LinearMap.id : K[X] →ₗ[K] K[X]) v -
      coordinates c.slides (LinearMap.id : K[X] →ₗ[K] K[X])
        (Matrix.mulVec (outputMatrix (rowMajor c.matrices.1) c.slides.rank) v)=
        ∑ j, cu j • c.slides.raw j
    rw [outputMatrix_rowMajor]
    exact hcu.symm
  · change c.v.sourceAction t ι .V (LinearMap.id : K[X] →ₗ[K] K[X]) v -
      coordinates c.slides (LinearMap.id : K[X] →ₗ[K] K[X])
        (Matrix.mulVec (outputMatrix (rowMajor c.matrices.2) c.slides.rank) v)=
        ∑ j, cv j • c.slides.raw j
    rw [outputMatrix_rowMajor]
    exact hcv.symm

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.Result.output_slide_combinations
