import JonesRec.SkeinUV.SlideReduction
import Mathlib.Data.Matrix.Basic

/-! Column orientation and semantic preservation of SlideReducer.columns.
The supplied insertion polynomial in column j is reduced once; entry (i,j)
is its coefficient of y^i. No transpose or guessed coordinate system is used.
-/
namespace JonesRec.SkeinUV.NormalizedSlides
open Polynomial
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable (R : NormalizedSlides K)

def assemble (input : Fin R.rank → K[X]) : Matrix (Fin R.rank) (Fin R.rank) K :=
  fun i j => (R.reduce (input j)).coeff i.val

def reconstruct (v : Fin R.rank → K) : K[X] :=
  ∑ i, C (v i) * X^i.val

theorem column_reconstruct (input : Fin R.rank → K[X]) (j : Fin R.rank)
    (hb : (input j).natDegree ≤ R.bound) :
    R.reconstruct (fun i => R.assemble input i j) = R.reduce (input j) := by
  unfold reconstruct assemble
  exact (Fin.sum_univ_eq_sum_range
    (fun n => C ((R.reduce (input j)).coeff n) * X^n) R.rank).trans
    ((R.reduce (input j)).as_sum_range_C_mul_X_pow' (R.reduce_degree _ hb)).symm

theorem reduce_semantics (meaning : K[X] →ₗ[K] M)
    (hrows : ∀ d, R.rank ≤ d → d ≤ R.bound → meaning (R.row d) = 0)
    (p : K[X]) (hb : p.natDegree ≤ R.bound) : meaning (R.reduce p) = meaning p := by
  have hspan : R.relations ≤ LinearMap.ker meaning := by
    apply Submodule.span_le.mpr
    rintro q ⟨d, hd, rfl⟩
    exact hrows d hd.1 hd.2
  have hz := hspan (R.reduce_difference p hb)
  change meaning (p-R.reduce p) = 0 at hz
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

/-- Matrix column j represents its independently evaluated insertion, provided
the supplied slide rows vanish in the intended module. -/
theorem column_semantics (meaning : K[X] →ₗ[K] M)
    (hrows : ∀ d, R.rank ≤ d → d ≤ R.bound → meaning (R.row d) = 0)
    (input : Fin R.rank → K[X]) (j : Fin R.rank)
    (hb : (input j).natDegree ≤ R.bound) :
    meaning (R.reconstruct (fun i => R.assemble input i j)) = meaning (input j) := by
  rw [R.column_reconstruct input j hb]
  exact R.reduce_semantics meaning hrows (input j) hb

end
end JonesRec.SkeinUV.NormalizedSlides
#print axioms JonesRec.SkeinUV.NormalizedSlides.column_reconstruct
#print axioms JonesRec.SkeinUV.NormalizedSlides.column_semantics
