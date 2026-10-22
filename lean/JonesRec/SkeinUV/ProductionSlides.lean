import JonesRec.SkeinUV.RowNormalization

/-! The rows constructed by run.execute: right[j] - left[j], indexed by
rank+j for j < 2*rank-2. No independently chosen normalized row is assumed. -/
namespace JonesRec.SkeinUV
open Polynomial
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

structure ProductionSlides (K : Type*) [Field K] where
  rank : ℕ
  positive : 0 < rank
  left : Fin (2*rank-2) → K[X]
  right : Fin (2*rank-2) → K[X]
  degree : ∀ j, (right j-left j).natDegree=rank+j.val

namespace ProductionSlides

def raw (S : ProductionSlides K) (j : Fin (2*S.rank-2)) := S.right j-S.left j
def bound (S : ProductionSlides K) := 3*S.rank-3

theorem raw_ne_zero (S : ProductionSlides K) (j : Fin (2*S.rank-2)) : S.raw j≠0 := by
  intro h
  have hd := S.degree j
  change (S.raw j).natDegree=_ at hd
  rw [h,natDegree_zero] at hd
  have hp:=S.positive
  omega

def index (S : ProductionSlides K) (d : ℕ) (hr : S.rank≤d) (hb : d≤S.bound) : Fin (2*S.rank-2) :=
  ⟨d-S.rank,by have hp:=S.positive; unfold bound at hb; omega⟩

def normalizedRow (S : ProductionSlides K) (d : ℕ) : K[X] :=
  if h : S.rank≤d ∧ d≤S.bound then normalizeRow (S.raw (S.index d h.1 h.2)) else 0

def reducer (S : ProductionSlides K) : NormalizedSlides K where
  rank := S.rank
  bound := S.bound
  positive := S.positive
  row := S.normalizedRow
  monic := by
    intro d hr hb
    rw [normalizedRow,dif_pos ⟨hr,hb⟩]
    exact normalizeRow_monic _ (S.raw_ne_zero _)
  degree := by
    intro d hr hb
    rw [normalizedRow,dif_pos ⟨hr,hb⟩,normalizeRow_degree _ (S.raw_ne_zero _)]
    change (S.raw _).natDegree=d
    rw [show (S.raw _).natDegree=S.rank+(S.index d hr hb).val from S.degree _]
    simp only [index];omega

theorem normalized_relation (S : ProductionSlides K) (meaning : K[X] →ₗ[K] M)
    (hslides : ∀ j, meaning (S.right j)=meaning (S.left j))
    (d : ℕ) (hr : S.rank≤d) (hb : d≤S.bound) : meaning (S.reducer.row d)=0 := by
  change meaning (S.normalizedRow d)=0
  rw [normalizedRow,dif_pos ⟨hr,hb⟩]
  apply normalizeRow_relation
  rw [raw,map_sub,hslides,sub_self]

/-- Every required degree comes from precisely its runtime list index. -/
theorem indexed_row (S : ProductionSlides K) (j : Fin (2*S.rank-2)) :
    S.reducer.row (S.rank+j.val)=normalizeRow (S.right j-S.left j) := by
  have hb : S.rank+j.val≤S.bound := by
    have hp:=S.positive;have hj:=j.isLt;unfold bound;omega
  change S.normalizedRow _=_
  rw [normalizedRow,dif_pos ⟨by omega,hb⟩]
  congr 2
  apply Fin.ext
  simp [index]

end ProductionSlides
end
end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.ProductionSlides.normalized_relation
#print axioms JonesRec.SkeinUV.ProductionSlides.indexed_row

namespace JonesRec.SkeinUV.ProductionSlides
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- The source's leading-unit check excludes x-dependent leading coefficients.
Its witness has no denominator involving t+1 and is regular at t=-1. -/
structure LeadingUnit where
  scalar : ℚ
  exponent : ℤ
  nonzero : scalar≠0

def LeadingUnit.value (w : LeadingUnit) (t : Kˣ) : K := (w.scalar:K)*(t:K)^w.exponent

theorem LeadingUnit.regular_at_minus_one (w : LeadingUnit) :
    w.scalar * (-1:ℚ)^w.exponent ≠ 0 :=
  mul_ne_zero w.nonzero (zpow_ne_zero _ (by norm_num))

theorem normalized_coefficient (S : ProductionSlides K) (j : Fin (2*S.rank-2))
    (t : Kˣ) (w : LeadingUnit) (hw : (S.raw j).leadingCoeff=w.value t) (n : ℕ) :
    (S.reducer.row (S.rank+j.val)).coeff n =
      ((w.scalar:K)⁻¹ * (t:K)^(-w.exponent)) * (S.raw j).coeff n := by
  rw [S.indexed_row]
  change (C (S.raw j).leadingCoeff⁻¹ * S.raw j).coeff n=_
  rw [coeff_C_mul,hw,LeadingUnit.value,mul_inv_rev,zpow_neg]
  ring

end
end JonesRec.SkeinUV.ProductionSlides
#print axioms JonesRec.SkeinUV.ProductionSlides.normalized_coefficient
