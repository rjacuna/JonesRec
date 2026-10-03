import JonesRec.Holonomic.SourceQuotientLift
import Mathlib.Algebra.BigOperators.Intervals

/-! Finite quotient assembly with explicit flux endpoints, point defects and
new support. No endpoint, shell or residual is silently set to zero. -/
namespace JonesRec.Holonomic.QuotientRangeAssembly
open scoped BigOperators
variable {V : Type*} [AddCommGroup V]

/-- A local quotient law summed over its valid fixed range. -/
theorem fixed_range (T : V →+ V) (old next flux defect : ℕ → V) (m : ℕ)
    (h : ∀ k < m, next k = T (old k) + (flux (k+1)-flux k) + defect k) :
    (∑ k ∈ Finset.range m, next k) = T (∑ k ∈ Finset.range m, old k) +
      (flux m-flux 0) + ∑ k ∈ Finset.range m, defect k := by
  calc
    _ = ∑ k ∈ Finset.range m, (T (old k)+(flux (k+1)-flux k)+defect k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact h k (Finset.mem_range.mp hk)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_range_sub, map_sum]

/-- The growing interval adds its new terms after both flux endpoints. -/
theorem growing_range (T : V →+ V) (old next flux defect : ℕ → V) (m b : ℕ)
    (h : ∀ k < m, next k = T (old k) + (flux (k+1)-flux k) + defect k) :
    (∑ k ∈ Finset.range (m+b), next k) =
      T (∑ k ∈ Finset.range m, old k) + (flux m-flux 0) +
        (∑ k ∈ Finset.range m, defect k) +
        ∑ j ∈ Finset.range b, next (m+j) := by
  rw [Finset.sum_range_add,fixed_range T old next flux defect m h]

/-- Corrections added in one color step. A top-cell defect belongs in `defect`,
whereas newly created cells belong in the final sum. -/
def correction (next flux defect : ℕ → V) (m b : ℕ) : V :=
  (flux m-flux 0) + (∑ k ∈ Finset.range m, defect k) +
    ∑ j ∈ Finset.range b, next (m+j)

/-- Later transports act on the left. -/
def ordered (T : ℕ → V →+ V) (n : ℕ) : ℕ → V →+ V
  | 0 => AddMonoidHom.id V
  | r+1 => (T (n+r)).comp (ordered T n r)

/-- Every earlier endpoint/birth correction is itself transported at the next
step; replacing this with an unweighted sum would be incorrect. -/
def accumulated (T : ℕ → V →+ V) (b : ℕ → V) (n : ℕ) : ℕ → V
  | 0 => 0
  | r+1 => T (n+r) (accumulated T b n r) + b (n+r)

theorem ordered_affine (T : ℕ → V →+ V) (b y : ℕ → V)
    (h : ∀ n, y (n+1) = T n (y n)+b n) (n r : ℕ) :
    y (n+r) = ordered T n r (y n) + accumulated T b n r := by
  induction r with
  | zero => simp [ordered,accumulated]
  | succ r ih =>
    rw [Nat.add_succ,h,ih,map_add]
    simp only [ordered,accumulated,AddMonoidHom.comp_apply]
    abel

/-- The complete growing-source identity iterated in color. Its right-hand
side retains the transported lower/upper fluxes, defects and birth terms. -/
theorem growing_ordered (T : ℕ → V →+ V) (source flux defect : ℕ → ℕ → V)
    (size births : ℕ → ℕ) (hsize : ∀ n, size (n+1) = size n+births n)
    (hlocal : ∀ n k, k < size n → source (n+1) k =
      T n (source n k) + (flux n (k+1)-flux n k) + defect n k)
    (n r : ℕ) :
    (∑ k ∈ Finset.range (size (n+r)), source (n+r) k) =
      ordered T n r (∑ k ∈ Finset.range (size n), source n k) +
      accumulated T (fun j => correction (source (j+1)) (flux j) (defect j)
        (size j) (births j)) n r := by
  refine ordered_affine T _ (fun j => ∑ k ∈ Finset.range (size j), source j k) ?_ n r
  intro j
  rw [hsize]
  simpa [correction,add_assoc] using growing_range (T j) (source j)
    (source (j+1)) (flux j) (defect j) (size j) (births j) (hlocal j)

/-- Nonzero endpoint differences must survive finite summation. -/
theorem endpoint_regression :
    (∑ k ∈ Finset.range 3, (((k+1 : ℕ) : ℤ)+2 - ((k : ℤ)+2))) = 3 := by
  decide

/-- A zero old interval does not imply a zero newly created cell. -/
theorem birth_regression : (∑ _k ∈ Finset.range (0+1), (1 : ℤ)) ≠
    (∑ _k ∈ Finset.range 0, (1 : ℤ)) := by decide

/-- Later color transport also acts on earlier boundary corrections. -/
theorem transported_correction_regression :
    accumulated (fun _ => (2 : ℤ) • AddMonoidHom.id ℤ) (fun _ => 1) 0 2 = 3 := by
  norm_num [accumulated]

#print axioms growing_range
#print axioms growing_ordered
#print axioms endpoint_regression
#print axioms birth_regression
end JonesRec.Holonomic.QuotientRangeAssembly
