import JonesRec.Holonomic.Born23CoefficientSquare811

/-! The literal original coefficient of the actual square moment.
Only the regular self pole is divided; coefficient12 remains the original
source fraction already bound before its retained color factor cancels. -/
namespace JonesRec.Holonomic.Born23SquareBinding811
open Born23CoefficientRecipes811 Born23FluxFactors811 Born23LowerCancellation811
open JonesRec.Ore.Check.A811Born23Scalar Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]

private theorem weighted_square_fraction (v X t a : K) (hv : v ≠ 0)
    (hδ : X-v^(-2 : ℤ) ≠ 0) (hw : t*(v^2*X-1)^2= -a*v^4) :
    t= -a/(X-v^(-2 : ℤ))^2 := by
  have hp : (X-v^(-2 : ℤ))*v^2=v^2*X-1 := by
    rw [zpow_neg,zpow_ofNat]
    field_simp [hv]
  apply (eq_div_iff (pow_ne_zero 2 hδ)).2
  apply mul_right_cancel₀ (pow_ne_zero 4 hv)
  calc
    (t*(X-v^(-2 : ℤ))^2)*v^4=t*(v^2*X-1)^2 := by rw [← hp]; ring
    _= -a*v^4 := hw

theorem original_term_eighteen (v N X : K) (h : Regular v N X) (h1 : Regular v N 1)
    (r : Fin 3) (c : Fin 2) : originalTerm v N X r c 18=
      (![0,-squareCoefficient v N r/(X-v^(-2 : ℤ))^2] : Fin 2 → K) c := by
  fin_cases c
  · fin_cases r
    · simp [originalTerm,originalNumerator,FULLINCIDENT_N_2_C1.originalNumeratorCircuits,
        FULLINCIDENT_N_2_C1.p2,eval]
    · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C1.originalNumeratorCircuits,
        FULLINCIDENT_N_8_C1.p1,eval]
    · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C1.originalNumeratorCircuits,
        FULLINCIDENT_N_11_C1.p1,eval]
  · change originalTerm v N X r 1 18= -squareCoefficient v N r/(X-v^(-2 : ℤ))^2
    apply weighted_square_fraction v X _ _ h.v_ne
      (RankFourPrimitive811.original_guards v N X h.toSourceRegular.toRegular).2.2
    fin_cases r
    · exact Born23CoefficientSquare811.R0.fraction_binding v N X h h1
    · exact Born23CoefficientSquare811.R1.fraction_binding v N X h h1
    · exact Born23CoefficientSquare811.R2.fraction_binding v N X h h1

#print axioms original_term_eighteen
end
end JonesRec.Holonomic.Born23SquareBinding811
