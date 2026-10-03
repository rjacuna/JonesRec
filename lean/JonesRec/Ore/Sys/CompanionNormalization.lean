import JonesRec.Ore.Native.Phi0Div

/-! Integral source normalization for quotient companion computations.
Constant scaling and substitution commute with companion products, so
integer-normalized computations can later be transported back exactly. -/
namespace JonesRec.Ore.DCurv
open Polynomial
variable {k : Type*} [Field k]

 theorem C0poly_scaled_substitute (rb : ℕ → k[X]) (n : ℕ) (α b : k) :
    C0poly (fun i => C α * shiftPoly b (rb i)) n =
      C α • (C0poly rb n).map (shiftPoly b) := by
  ext i j
  simp only [C0poly, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> simp

 theorem shiftPoly_commute (a b : k) (p : k[X]) :
    shiftPoly a (shiftPoly b p) = shiftPoly b (shiftPoly a p) := by
  simp only [shiftPoly, coe_compRingHom_apply, comp_assoc, mul_comp, C_comp, X_comp]
  congr 1
  ring

 theorem Phi0_scaled_substitute (rb : ℕ → k[X]) (n : ℕ) (α a b : k) :
    ∀ w, Phi0 (fun i => C α * shiftPoly b (rb i)) n a w =
      C (α^w) • (Phi0 rb n a w).map (shiftPoly b)
  | 0 => by
    rw [Phi0, Phi0, Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  | w+1 => by
    rw [Phi0, Phi0_scaled_substitute rb n α a b w,
      C0poly_scaled_substitute]
    rw [Matrix.map_smul' _ _ _ (map_mul (shiftPoly a))]
    have hC : shiftPoly a (C (α^w)) = C (α^w) := by simp [shiftPoly]
    rw [hC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hm : ((Phi0 rb n a w).map (shiftPoly b)).map (shiftPoly a) =
        ((Phi0 rb n a w).map (shiftPoly a)).map (shiftPoly b) := by
      apply Matrix.ext
      intro i j
      exact shiftPoly_commute a b _
    rw [hm, ← Matrix.map_mul]
    simp only [Phi0, pow_succ, C_mul]
    rw [mul_comm (C α)]
end JonesRec.Ore.DCurv
#print axioms JonesRec.Ore.DCurv.C0poly_scaled_substitute
#print axioms JonesRec.Ore.DCurv.shiftPoly_commute
#print axioms JonesRec.Ore.DCurv.Phi0_scaled_substitute
