import JonesRec.Recon.RationalCircuit

/-! Kernel-reduced regression check for a rational identity and its excluded
internal pole. The modular proof checks all symbolic values, not samples of a
sequence; original-expression regularity remains a separate obligation. -/
namespace JonesRec.Recon.RationalCircuitCheck
open RationalCircuit

theorem checked_cross :
    PolynomialCircuit.check (cross singularLeft singularRight) 4 8 [11] 10 = true := by
  decide

theorem checked_rational_identity {K : Type*} [Field K] (x : K)
    (hx : x ≠ 0) (hs : 1+x ≠ 0) :
    (x⁻¹+1)⁻¹ = x*(1+x)⁻¹ := by
  have hl : Regular (fun _ : Fin 1 => x) singularLeft := by
    simp only [singularLeft,Regular,eval,Int.cast_one,true_and,and_true]
    refine ⟨hx,?_⟩
    intro hz
    apply hs
    have h := congrArg (fun z : K => x*z) hz
    field_simp [hx] at h
    linear_combination h
  have hr : Regular (fun _ : Fin 1 => x) singularRight := by
    simpa [singularRight,Regular,eval] using hs
  simpa only [singularLeft,singularRight,eval,Int.cast_one] using
    eq_of_check singularLeft singularRight 4 8 [11] 10 checked_cross
    (fun _ => x) hl hr

/-- The very same cleared checker passes at x=0, but the original expression
is rejected by its recursive regularity condition and its evaluations differ. -/
theorem internal_pole_rejected :
    PolynomialCircuit.check (cross singularLeft singularRight) 4 8 [11] 10 = true ∧
    ¬ Regular (fun _ : Fin 1 => (0 : ℚ)) singularLeft ∧
    eval (fun _ : Fin 1 => (0 : ℚ)) singularLeft ≠
      eval (fun _ : Fin 1 => (0 : ℚ)) singularRight := by
  refine ⟨checked_cross,?_,?_⟩ <;>
    norm_num [Regular,eval,singularLeft,singularRight]

end JonesRec.Recon.RationalCircuitCheck
