import JonesRec.SkeinUV.CharacterDescent
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite exponent dictionary is partitioned by absolute boundary
exponents. The fibers contain one, two, or four keys; zero is never counted
as two signs. All coefficients, including absent (zero) entries, are checked. -/
namespace JonesRec.SkeinUV.CharacterDescent.WeylDictionary
open scoped BigOperators
noncomputable section

abbrev Key := ℤ × ℤ × ℤ
abbrev OrbitKey := ℤ × ℕ × ℕ

def canonical (k : Key) : OrbitKey := (k.1,k.2.1.natAbs,k.2.2.natAbs)
def representative (r : OrbitKey) : Key := (r.1,(r.2.1:ℤ),(r.2.2:ℤ))
def signs (n : ℕ) : Finset ℤ := {(n:ℤ),-(n:ℤ)}
def orbit (r : OrbitKey) : Finset Key :=
  ((signs r.2.1) ×ˢ (signs r.2.2)).image (fun ij => (r.1,ij))

@[simp] theorem canonical_representative (r : OrbitKey) :
    canonical (representative r)=r := by rcases r with ⟨e,i,j⟩; simp [canonical,representative]

theorem natAbs_eq (i : ℤ) (n : ℕ) : i.natAbs=n ↔ i=(n:ℤ) ∨ i=-(n:ℤ) := by
  simpa using (Int.natAbs_eq_natAbs_iff (a:=i) (b:=(n:ℤ)))

@[simp] theorem mem_orbit (k : Key) (r : OrbitKey) : k ∈ orbit r ↔ canonical k=r := by
  rcases k with ⟨e,i,j⟩
  rcases r with ⟨f,a,b⟩
  simp only [orbit, Finset.mem_image, Finset.mem_product, signs, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, canonical, natAbs_eq]
  aesop

variable {K : Type*} [CommRing K]

def keys (d : Key →₀ K) : Finset OrbitKey := d.support.image canonical

def invariant (d : Key →₀ K) : Prop := ∀ k, d k=d (representative (canonical k))

/-- Precisely the finite sign-orbit check: missing dictionary entries read as
zero. The A exponent remains fixed while each boundary exponent changes sign. -/
def accepts (d : Key →₀ K) : Prop :=
  ∀ r ∈ keys d, ∀ k ∈ orbit r, d k=d (representative r)

theorem accepts_iff (d : Key →₀ K) : accepts d ↔ invariant d := by
  classical
  constructor
  · intro h k
    by_cases hr : canonical k ∈ keys d
    · exact h _ hr k (mem_orbit _ _ |>.mpr rfl)
    · have hk : k ∉ d.support := by
        intro hk
        exact hr (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
      have hp : representative (canonical k) ∉ d.support := by
        intro hp
        exact hr (Finset.mem_image.mpr ⟨_,hp,canonical_representative _⟩)
      rw [Finsupp.notMem_support_iff.mp hk,Finsupp.notMem_support_iff.mp hp]
  · intro h r hr k hk
    rw [h k,mem_orbit k r |>.mp hk]

/-- Complete partition of an arbitrary sparse dictionary, before assuming
invariance. Extra orbit entries contribute zero rather than disappearing. -/
theorem partition {M : Type*} [AddCommMonoid M] (d : Key →₀ K)
    (term : Key → K → M) (hz : ∀ k, term k 0=0) :
    d.sum term = ∑ r ∈ keys d, ∑ k ∈ orbit r, term k (d k) := by
  classical
  rw [Finsupp.sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s:=d.support) (t:=keys d)
    (g:=canonical) (fun k hk => Finset.mem_image.mpr ⟨k,hk,rfl⟩)]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_subset
  · intro k hk
    exact (mem_orbit _ _).mpr (Finset.mem_filter.mp hk).2
  · intro k hk hn
    have hns : k ∉ d.support := by
      intro hs
      exact hn (Finset.mem_filter.mpr ⟨hs,(mem_orbit _ _).mp hk⟩)
    rw [Finsupp.notMem_support_iff.mp hns,hz]

theorem invariant_partition (d : Key →₀ K) (h : accepts d) (weight : Key → K) :
    d.sum (fun k c => c*weight k) =
      ∑ r ∈ keys d, d (representative r) * ∑ k ∈ orbit r, weight k := by
  classical
  rw [partition d (fun k c => c*weight k) (by simp)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [h r hr k hk]

/-- A sign set is a genuine set: the fixed exponent zero contributes once. -/
theorem signs_sum (z : Kˣ) (n : ℕ) :
    (∑ i ∈ signs n, ((z^i:Kˣ):K)) = if n=0 then 1 else (z:K)^n+((z⁻¹:Kˣ):K)^n := by
  classical
  by_cases hn : n=0
  · subst n; simp [signs]
  · have hne : (n:ℤ) ≠ -(n:ℤ) := by omega
    simp [signs,Finset.sum_insert,hne,hn,zpow_neg,zpow_natCast]

def monomial (A z w : Kˣ) (k : Key) : K := ((A^k.1:Kˣ):K)*((z^k.2.1:Kˣ):K)*((w^k.2.2:Kˣ):K)

theorem orbit_sum (A z w : Kˣ) (r : OrbitKey) :
    (∑ k ∈ orbit r, monomial A z w k) =
      ((A^r.1:Kˣ):K) *
        (if r.2.1=0 then 1 else (z:K)^r.2.1+((z⁻¹:Kˣ):K)^r.2.1) *
        (if r.2.2=0 then 1 else (w:K)^r.2.2+((w⁻¹:Kˣ):K)^r.2.2) := by
  classical
  rw [orbit,Finset.sum_image]
  · simp only [Finset.sum_product,monomial]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,← Finset.mul_sum,signs_sum,signs_sum]
  · intro a ha b hb hab
    exact Prod.mk.inj hab |>.2

/-- Dictionary-to-character equality, with the orbit list derived from support.
No orbit completeness or pre-grouped expansion is supplied by the caller. -/
theorem descent (d : Key →₀ K) (h : accepts d) (A z w : Kˣ) :
    d.sum (fun k c => c*monomial A z w k) =
      ∑ r ∈ keys d, d (representative r) * ((A^r.1:Kˣ):K) *
        (orbitPolynomial r.2.1).eval (-((z:K)+((z⁻¹:Kˣ):K))) *
        (orbitPolynomial r.2.2).eval (-((w:K)+((w⁻¹:Kˣ):K))) := by
  rw [invariant_partition d h]
  apply Finset.sum_congr rfl
  intro r hr
  rw [orbit_sum,orbitPolynomial_eval _ _ (Units.mul_inv z),
    orbitPolynomial_eval _ _ (Units.mul_inv w)]
  ring

end
end JonesRec.SkeinUV.CharacterDescent.WeylDictionary
#print axioms JonesRec.SkeinUV.CharacterDescent.WeylDictionary.partition
#print axioms JonesRec.SkeinUV.CharacterDescent.WeylDictionary.accepts_iff
#print axioms JonesRec.SkeinUV.CharacterDescent.WeylDictionary.descent

namespace JonesRec.SkeinUV.CharacterDescent.WeylDictionary
noncomputable section
variable {K : Type*} [CommRing K]

/-- Equivalent whole-boundary-dictionary formulation: for each fixed A
exponent the two inversions are independent, including absent zero entries. -/
theorem accepts_iff_reflections (d : Key →₀ K) : accepts d ↔
    ∀ e i j, d (e,i,j)=d (e,-i,j) ∧ d (e,i,j)=d (e,i,-j) := by
  rw [accepts_iff]
  constructor
  · intro h e i j
    constructor
    · rw [h (e,i,j),h (e,-i,j)]
      simp [canonical]
    · rw [h (e,i,j),h (e,i,-j)]
      simp [canonical]
  · intro h k
    rcases k with ⟨e,i,j⟩
    change d (e,i,j)=d (e,(i.natAbs:ℤ),(j.natAbs:ℤ))
    have hi : d (e,i,j)=d (e,(i.natAbs:ℤ),j) := by
      rcases Int.natAbs_eq i with hp | hn
      · exact congrArg (fun a => d (e,a,j)) hp
      · exact (congrArg (fun a => d (e,a,j)) hn).trans (h e (i.natAbs:ℤ) j).1.symm
    rw [hi]
    rcases Int.natAbs_eq j with hp | hn
    · exact congrArg (fun b => d (e,(i.natAbs:ℤ),b)) hp
    · exact (congrArg (fun b => d (e,(i.natAbs:ℤ),b)) hn).trans
        (h e (i.natAbs:ℤ) (j.natAbs:ℤ)).2.symm

end
end JonesRec.SkeinUV.CharacterDescent.WeylDictionary
#print axioms JonesRec.SkeinUV.CharacterDescent.WeylDictionary.accepts_iff_reflections
