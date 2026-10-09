import JonesRec.Character.BoundaryOrder
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# The obstruction to specializing a boundary kernel

Everything is over the commutative regular coefficient ring. The source
may be the underlying module of a noncommutative boundary algebra.
Specialization is quotient by the parameter `h` (in applications q-1 or t+1).
No fraction-field module, character ring, or commutative source is required.
-/
namespace JonesRec.Character.SpecializationObstruction
open LinearMap Submodule TensorProduct
noncomputable section
variable {R P S : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup S] [Module R S]

def parameterMap (h : R) (V : Type*) [AddCommGroup V] [Module R V] : V →ₗ[R] V :=
  h • LinearMap.id

def parameterRange (h : R) (V : Type*) [AddCommGroup V] [Module R V] : Submodule R V :=
  (parameterMap h V).range

abbrev Residue (h : R) (V : Type*) [AddCommGroup V] [Module R V] :=
  V ⧸ parameterRange h V

@[simp] theorem parameterMap_apply (h : R) (s : S) : parameterMap h S s = h • s := rfl

def residueMap (h : R) (f : P →ₗ[R] S) : Residue h P →ₗ[R] Residue h S :=
  (parameterRange h P).mapQ (parameterRange h S) f (by
    rintro x ⟨y, rfl⟩
    exact ⟨f y, by simp⟩)

@[simp] theorem residueMap_mk (h : R) (f : P →ₗ[R] S) (x : P) :
    residueMap h f ((parameterRange h P).mkQ x) = (parameterRange h S).mkQ (f x) := rfl

/-- The principal ideal acts by precisely the image of multiplication by h. -/
theorem principalIdeal_smul_top (h : R) :
    (Ideal.span ({h} : Set R)) • (⊤ : Submodule R S) = parameterRange h S := by
  apply le_antisymm
  · apply Submodule.smul_le.mpr
    intro r hr s _
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨a • s, by simp [smul_smul, mul_comm]⟩
  · rintro x ⟨s, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton h)) (Submodule.mem_top)

/-- Quotient specialization agrees with tensor specialization by R/(h). -/
def tensorResidueEquiv (h : R) :
    ((R ⧸ Ideal.span ({h} : Set R)) ⊗[R] S) ≃ₗ[R] Residue h S :=
  (TensorProduct.quotTensorEquivQuotSMul S (Ideal.span ({h} : Set R))).trans
    (Submodule.quotEquivOfEq _ _ (principalIdeal_smul_top h))

@[simp] theorem tensorResidueEquiv_one_tmul (h : R) (s : S) :
    tensorResidueEquiv h (TensorProduct.tmul R 1 s) = (parameterRange h S).mkQ s := by
  simp [tensorResidueEquiv, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]

/-- The tensor/quotient identifications intertwine the specialized maps. -/
theorem tensorResidueEquiv_natural (h : R) (f : P →ₗ[R] S) :
    (residueMap h f).comp (tensorResidueEquiv (S := P) h).toLinearMap =
      (tensorResidueEquiv (S := S) h).toLinearMap.comp
        (f.lTensor (R ⧸ Ideal.span ({h} : Set R))) := by
  apply TensorProduct.ext'
  intro a x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp [tensorResidueEquiv, TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
  rfl

/-- Relations after specialization, represented before taking the quotient. -/
def liftedRelations (h : R) (f : P →ₗ[R] S) : Submodule R P :=
  (parameterRange h S).comap f

/-- The h-torsion in the cokernel, with no hypothesis of a ring structure. -/
abbrev CokernelTorsion (h : R) (f : P →ₗ[R] S) :=
  LinearMap.ker (parameterMap h (S ⧸ f.range))

/-- Divide the boundary value by h, using h-torsion-freeness of the ambient module. -/
def dividedValue (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) : liftedRelations h f →ₗ[R] S :=
  (LinearEquiv.ofInjective (parameterMap h S) hf).symm.toLinearMap.comp
    ((f.comp (liftedRelations h f).subtype).codRestrict (parameterRange h S)
      (fun x => x.property))

@[simp] theorem dividedValue_spec (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) (x : liftedRelations h f) :
    h • dividedValue h f hf x = f x := by
  have he := (LinearEquiv.ofInjective (parameterMap h S) hf).apply_symm_apply
    (⟨f x, x.property⟩ : parameterRange h S)
  exact congrArg Subtype.val he

/-- The connecting map on representatives: f(x)=h*s is sent to [s]. -/
def representativeObstruction (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) :
    liftedRelations h f →ₗ[R] CokernelTorsion h f :=
  ((f.range.mkQ).comp (dividedValue h f hf)).codRestrict _ (by
    intro x
    change h • f.range.mkQ (dividedValue h f hf x) = 0
    rw [← map_smul, dividedValue_spec]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)

/-- Send a lifted relation to its residue class in the specialized kernel. -/
def relationReduction (h : R) (f : P →ₗ[R] S) :
    liftedRelations h f →ₗ[R] (residueMap h f).ker :=
  ((parameterRange h P).mkQ.comp (liftedRelations h f).subtype).codRestrict _ (by
    intro x
    change (parameterRange h S).mkQ (f x) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.property)

theorem relationReduction_surjective (h : R) (f : P →ₗ[R] S) :
    Function.Surjective (relationReduction h f) := by
  intro x
  obtain ⟨p, hp⟩ := (parameterRange h P).mkQ_surjective x.val
  have hm : p ∈ liftedRelations h f := by
    change f p ∈ parameterRange h S
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have hx := x.property
    rw [← hp] at hx
    exact hx
  exact ⟨⟨p, hm⟩, Subtype.ext hp⟩

theorem representativeObstruction_kills_reduction_kernel
    (h : R) (f : P →ₗ[R] S) (hf : Function.Injective (parameterMap h S)) :
    (relationReduction h f).ker ≤ (representativeObstruction h f hf).ker := by
  intro x hx
  have hx0 : (parameterRange h P).mkQ (x : P) = 0 := congrArg Subtype.val hx
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx0
  have hd : dividedValue h f hf x = f u := by
    apply hf
    change h • dividedValue h f hf x = h • f u
    rw [dividedValue_spec, ← map_smul]
    exact congrArg f hu.symm
  apply Subtype.ext
  change f.range.mkQ (dividedValue h f hf x) = 0
  rw [hd]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩

/-- The actual obstruction map on the specialized kernel. -/
def obstruction (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) :
    (residueMap h f).ker →ₗ[R] CokernelTorsion h f :=
  ((relationReduction h f).ker.liftQ (representativeObstruction h f hf)
    (representativeObstruction_kills_reduction_kernel h f hf)).comp
    ((relationReduction h f).quotKerEquivOfSurjective
      (relationReduction_surjective h f)).symm.toLinearMap

@[simp] theorem obstruction_reduction (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) (x : liftedRelations h f) :
    obstruction h f hf (relationReduction h f x) = representativeObstruction h f hf x := by
  change ((relationReduction h f).ker.liftQ (representativeObstruction h f hf)
    (representativeObstruction_kills_reduction_kernel h f hf))
    (((relationReduction h f).quotKerEquivOfSurjective
      (relationReduction_surjective h f)).symm (relationReduction h f x)) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

theorem obstruction_surjective (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) :
    Function.Surjective (obstruction h f hf) := by
  intro c
  obtain ⟨s, hs⟩ := f.range.mkQ_surjective c.val
  have hm : h • s ∈ f.range := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change f.range.mkQ (h • s) = 0
    rw [map_smul, hs]
    exact c.property
  obtain ⟨t, ht⟩ := hm
  let x : liftedRelations h f := ⟨t, ⟨s, ht.symm⟩⟩
  have hd : dividedValue h f hf x = s := by
    apply hf
    change h • dividedValue h f hf x = h • s
    rw [dividedValue_spec]
    exact ht
  refine ⟨relationReduction h f x, ?_⟩
  rw [obstruction_reduction]
  apply Subtype.ext
  change f.range.mkQ (dividedValue h f hf x) = c.val
  rw [hd, hs]

/-- Specialized old relations, mapped into the specialized kernel. -/
def oldRelations (h : R) (f : P →ₗ[R] S) :
    f.ker →ₗ[R] (residueMap h f).ker :=
  ((parameterRange h P).mkQ.comp f.ker.subtype).codRestrict _ (by
    intro x
    change (parameterRange h S).mkQ (f x) = 0
    rw [x.property, map_zero])

theorem obstruction_oldRelations (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) (x : f.ker) :
    obstruction h f hf (oldRelations h f x) = 0 := by
  let y : liftedRelations h f := ⟨x, by
    change f x ∈ parameterRange h S
    rw [x.property]; exact Submodule.zero_mem _⟩
  change obstruction h f hf (relationReduction h f y) = 0
  rw [obstruction_reduction]
  have hd : dividedValue h f hf y = 0 := by
    apply hf
    change h • dividedValue h f hf y = h • (0 : S)
    rw [dividedValue_spec, smul_zero]
    exact x.property
  apply Subtype.ext
  change f.range.mkQ (dividedValue h f hf y) = 0
  rw [hd, map_zero]

/-- Exactness: the obstruction vanishes precisely for specialized old relations. -/
theorem obstruction_kernel (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) :
    (obstruction h f hf).ker = (oldRelations h f).range := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := relationReduction_surjective h f x
    have hz : representativeObstruction h f hf t = 0 := by
      rw [← obstruction_reduction]; exact hx
    have hm : dividedValue h f hf t ∈ f.range :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hz)
    obtain ⟨u, hu⟩ := hm
    have hk : f (t.val - h • u) = 0 := by
      rw [map_sub, map_smul, hu, dividedValue_spec, sub_self]
    refine ⟨⟨t.val - h • u, hk⟩, ?_⟩
    apply Subtype.ext
    change (parameterRange h P).mkQ (t.val - h • u) = (parameterRange h P).mkQ t.val
    rw [map_sub]
    have hu0 : (parameterRange h P).mkQ (h • u) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
    rw [hu0, sub_zero]
  · rintro ⟨y, rfl⟩
    exact obstruction_oldRelations h f hf y

/-- The obstruction theorem, as an explicit isomorphism of modules. -/
def obstructionEquiv (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) :
    ((residueMap h f).ker ⧸ (oldRelations h f).range) ≃ₗ[R] CokernelTorsion h f :=
  (Submodule.quotEquivOfEq _ _ (obstruction_kernel h f hf).symm).trans
    ((obstruction h f hf).quotKerEquivOfSurjective (obstruction_surjective h f hf))

/-- Kernel formation commutes with specialization iff the obstruction vanishes. -/
theorem commutes_iff_no_cokernel_torsion (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) :
    (oldRelations h f).range = ⊤ ↔ ∀ c : CokernelTorsion h f, c = 0 := by
  constructor
  · intro he c
    obtain ⟨x, rfl⟩ := obstruction_surjective h f hf c
    have hx : x ∈ (obstruction h f hf).ker := by rw [obstruction_kernel, he]; trivial
    exact hx
  · intro hz
    rw [← obstruction_kernel h f hf]
    apply top_unique
    intro x _
    exact hz _

/-- Saturation of the boundary image is equivalent to absence of parameter torsion. -/
theorem no_torsion_iff_saturated (h : R) (f : P →ₗ[R] S) :
    (∀ c : CokernelTorsion h f, c = 0) ↔
      ∀ s : S, h • s ∈ f.range → s ∈ f.range := by
  constructor
  · intro hz s hs
    have hc : f.range.mkQ s ∈ CokernelTorsion h f := by
      change h • f.range.mkQ s = 0
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hs
    have he := congrArg Subtype.val (hz ⟨f.range.mkQ s, hc⟩)
    exact (Submodule.Quotient.mk_eq_zero _).mp he
  · intro hs c
    obtain ⟨s, he⟩ := f.range.mkQ_surjective c.val
    have hm : h • s ∈ f.range := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change f.range.mkQ (h • s) = 0
      rw [map_smul, he]
      exact c.property
    apply Subtype.ext
    rw [← he]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hs s hm)

/-- The map from the specialization of the old kernel. Its domain really
is K/hK; its image, rather than K/hK itself, enters the obstruction sequence. -/
def specializedOldRelations (h : R) (f : P →ₗ[R] S) :
    Residue h f.ker →ₗ[R] (residueMap h f).ker :=
  (parameterRange h f.ker).liftQ (oldRelations h f) (by
    rintro x ⟨y, rfl⟩
    apply Subtype.ext
    change (parameterRange h P).mkQ (h • (y : P)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩)

@[simp] theorem specializedOldRelations_range (h : R) (f : P →ₗ[R] S) :
    (specializedOldRelations h f).range = (oldRelations h f).range := by
  exact Submodule.range_liftQ _ _ _

/-- The actual specialized old-kernel map is exact with the obstruction map. -/
theorem obstruction_exact (h : R) (f : P →ₗ[R] S)
    (hf : Function.Injective (parameterMap h S)) :
    Function.Exact (specializedOldRelations h f) (obstruction h f hf) := by
  intro x
  change x ∈ (obstruction h f hf).ker ↔ x ∈ (specializedOldRelations h f).range
  rw [obstruction_kernel, specializedOldRelations_range]

/-- The obstruction theorem for a free ambient module over a domain.
No finite-rank or fraction-field hypothesis is needed. -/
def obstructionEquiv_of_free [IsDomain R] [Module.Free R S]
    (h : R) (hh : h ≠ 0) (f : P →ₗ[R] S) :
    ((residueMap h f).ker ⧸ (oldRelations h f).range) ≃ₗ[R] CokernelTorsion h f :=
  obstructionEquiv h f (smul_right_injective S hh)

end
end JonesRec.Character.SpecializationObstruction

#print axioms JonesRec.Character.SpecializationObstruction.obstructionEquiv
#print axioms JonesRec.Character.SpecializationObstruction.obstruction_kernel
#print axioms JonesRec.Character.SpecializationObstruction.obstruction_surjective
#print axioms JonesRec.Character.SpecializationObstruction.commutes_iff_no_cokernel_torsion
#print axioms JonesRec.Character.SpecializationObstruction.no_torsion_iff_saturated
#print axioms JonesRec.Character.SpecializationObstruction.obstructionEquiv_of_free


#print axioms JonesRec.Character.SpecializationObstruction.obstruction_exact

#print axioms JonesRec.Character.SpecializationObstruction.tensorResidueEquiv

#print axioms JonesRec.Character.SpecializationObstruction.tensorResidueEquiv_natural
