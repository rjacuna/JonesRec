import JonesRec.Holonomic.ProjectedClearedCertificate811
import JonesRec.Holonomic.ThirdSourceGuard811
import JonesRec.Ore.BoundedKernelWindow

/-! Reuse only the algebraic specialization lemma: a nonzero cleared leading
polynomial cannot vanish beyond its base-variable degree. No sequence
recurrence, sampled zero, or rank assertion is assumed by the guard proof.
The outer variable of p is v and its inner variable is N. -/
namespace JonesRec.Holonomic.ProjectedCertificate811
open Polynomial JonesRec.Ore.Check.Ann
noncomputable section

def clearedLeading (p : ℚ[X][X]) (n : ℕ) : Scalar :=
  Polynomial.aeval A811StoredBraidAction.formalV (Ore.specializeQ n p)

theorem clearedLeading_ne_zero (p : ℚ[X][X]) (hp : p ≠ 0)
    (n : ℕ) (hn : p.natDegree < n) : clearedLeading p n ≠ 0 := by
  have hv : Transcendental ℚ A811StoredBraidAction.formalV :=
    ThirdSourceGuard811.formal_parameter_transcendental
  intro hz
  have hzero : Ore.specializeQ n p = 0 := by
    apply transcendental_iff_injective.mp hv
    simpa only [clearedLeading, map_zero] using hz
  exact Ore.specializeQ_ne_zero p hp n hn hzero

/-- Once the actual cleared identity is checked, its polynomial degree
supplies the propagation guard. Only initial and prefix values remain
finite checks; no independent residual recurrence is requested. -/
theorem assemble_polynomial_cleared_ann_all (c : Data) (p : ℚ[X][X])
    (hp0 : p ≠ 0) (hfirst : p.natDegree < c.firstIndex)
    (hp : ActualPullback c) (hc : ClearedCoefficientClosure c (clearedLeading p))
    (hg : ActualRelations c) (hr : RawReadout c) (ht : TargetInclusion c)
    (hi : InitialInvariants c) (hb : PrefixChecks c) :
    ∀ n : ℕ, A811StoredOperator.action A811StoredBraidAction.formalQ
      A811StoredBraidAction.braidSequence n = 0 :=
  assemble_cleared_ann_all c (clearedLeading p) hp hc
    (fun n hn => clearedLeading_ne_zero p hp0 n (lt_of_lt_of_le hfirst hn))
    hg hr ht hi hb

end
end JonesRec.Holonomic.ProjectedCertificate811
#print axioms JonesRec.Holonomic.ProjectedCertificate811.clearedLeading_ne_zero
#print axioms JonesRec.Holonomic.ProjectedCertificate811.assemble_polynomial_cleared_ann_all
