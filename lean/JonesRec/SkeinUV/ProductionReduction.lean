import JonesRec.SkeinUV.ProductionSlides

/-! Agreement with the leading-degree while loop in SlideReducer.reduce. -/
namespace JonesRec.SkeinUV.NormalizedSlides
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def whileReduce (R : NormalizedSlides K) (p : K[X]) : K[X] :=
  if h : R.rank≤p.natDegree ∧ p.natDegree≤R.bound then whileReduce R (R.cancel p) else p
termination_by p.natDegree
decreasing_by exact R.cancel_decreases p h.1 h.2

theorem reduceAux_eq_while (R : NormalizedSlides K) (fuel : ℕ) (p : K[X])
    (hb : p.natDegree≤R.bound) (hf : p.natDegree<fuel) : R.reduceAux fuel p=R.whileReduce p := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    by_cases hr : R.rank≤p.natDegree
    · rw [reduceAux,if_pos hr,whileReduce, dif_pos ⟨hr,hb⟩]
      have hd:=R.cancel_decreases p hr hb
      exact ih _ (by omega) (by omega)
    · rw [reduceAux,if_neg hr,whileReduce,dif_neg (by tauto)]

theorem reduce_eq_while (R : NormalizedSlides K) (p : K[X]) (hb : p.natDegree≤R.bound) :
    R.reduce p=R.whileReduce p := R.reduceAux_eq_while _ _ hb (by omega)

end
end JonesRec.SkeinUV.NormalizedSlides
#print axioms JonesRec.SkeinUV.NormalizedSlides.reduce_eq_while
