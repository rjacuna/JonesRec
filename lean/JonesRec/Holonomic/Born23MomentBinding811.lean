import JonesRec.Holonomic.Born23CoefficientMoments811

/-! Literal original constant and self-moment coefficients.
The canceled self pole is regular on the actual finite old range. -/
namespace JonesRec.Holonomic.Born23MomentBinding811
open Born23CoefficientRecipes811 Born23CoefficientMoments811 Born23FluxFactors811
open JonesRec.Ore.Check.A811Born23Scalar Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]

theorem original_term_eight (v N X : K) (h : Regular v N X) (h1 : Regular v N 1)
    (r : Fin 3) (c : Fin 2) : originalTerm v N X r c 8=(![-a0 v N r,0] : Fin 2 → K) c := by
  fin_cases r <;> fin_cases c
  · change originalTerm v N X 0 0 8= -(-originalTerm v N 1 0 0 8)
    simpa only [neg_neg] using R0C0T8.fraction_binding v N X h h1
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_2_C3.originalNumeratorCircuits,
      FULLINCIDENT_N_2_C3.p2,eval]
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_8_C1.p1,eval,a0]
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C3.originalNumeratorCircuits,
      FULLINCIDENT_N_8_C3.p2,eval]
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_11_C1.p1,eval,a0]
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C3.originalNumeratorCircuits,
      FULLINCIDENT_N_11_C3.p2,eval]

theorem original_term_fourteen (v N X : K) (h : Regular v N X) (h1 : Regular v N 1)
    (r : Fin 3) (c : Fin 2) : originalTerm v N X r c 14=(![0,-a1 v N r] : Fin 2 → K) c := by
  fin_cases r <;> fin_cases c
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_2_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_2_C1.p2,eval]
  · change originalTerm v N X 0 1 14= -(-originalTerm v N 1 0 1 14)
    simpa only [neg_neg] using R0C1T14.fraction_binding v N X h h1
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_8_C1.p1,eval]
  · change originalTerm v N X 1 1 14= -(-originalTerm v N 1 1 1 14)
    simpa only [neg_neg] using R1C1T14.fraction_binding v N X h h1
  · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C1.originalNumeratorCircuits,
      FULLINCIDENT_N_11_C1.p1,eval]
  · change originalTerm v N X 2 1 14= -(-originalTerm v N 1 2 1 14)
    simpa only [neg_neg] using R2C1T14.fraction_binding v N X h h1

private theorem weighted_pole_fraction (v X t t1 : K) (hv : v ≠ 0)
    (hδ : X-v^(-2 : ℤ) ≠ 0) (hw : t*(v^2*X-1)=t1*(v^2-1)) :
    t=(1-v^(-2 : ℤ))*t1/(X-v^(-2 : ℤ)) := by
  have hp : (X-v^(-2 : ℤ))*v^2=v^2*X-1 := by
    rw [zpow_neg,zpow_ofNat]
    field_simp [hv]
  have hp1 : (1-v^(-2 : ℤ))*v^2=v^2-1 := by
    rw [zpow_neg,zpow_ofNat]
    field_simp [hv]
  apply (eq_div_iff hδ).2
  apply mul_right_cancel₀ (pow_ne_zero 2 hv)
  calc
    (t*(X-v^(-2 : ℤ)))*v^2=t*(v^2*X-1) := by rw [← hp]; ring
    _=t1*(v^2-1) := hw
    _=((1-v^(-2 : ℤ))*t1)*v^2 := by rw [← hp1]; ring

theorem original_term_seventeen (v N X : K) (h : Regular v N X) (h1 : Regular v N 1)
    (r : Fin 3) (c : Fin 2) :
    originalTerm v N X r c 17=(![0,-a2 v N r/(X-v^(-2 : ℤ))] : Fin 2 → K) c := by
  fin_cases c
  · fin_cases r
    · simp [originalTerm,originalNumerator,FULLINCIDENT_N_2_C1.originalNumeratorCircuits,
        FULLINCIDENT_N_2_C1.p2,eval]
    · simp [originalTerm,originalNumerator,FULLINCIDENT_N_8_C1.originalNumeratorCircuits,
        FULLINCIDENT_N_8_C1.p1,eval]
    · simp [originalTerm,originalNumerator,FULLINCIDENT_N_11_C1.originalNumeratorCircuits,
        FULLINCIDENT_N_11_C1.p1,eval]
  · have hw : originalTerm v N X r 1 17*(v^2*X-1)=
        originalTerm v N 1 r 1 17*(v^2-1) := by
      fin_cases r
      · exact R0C1T17.fraction_binding v N X h h1
      · exact R1C1T17.fraction_binding v N X h h1
      · exact R2C1T17.fraction_binding v N X h h1
    have hδ := (RankFourPrimitive811.original_guards v N X h.toSourceRegular.toRegular).2.2
    change originalTerm v N X r 1 17= -a2 v N r/(X-v^(-2 : ℤ))
    simpa only [a2,neg_mul,neg_neg] using
      weighted_pole_fraction v X _ _ h.v_ne hδ hw

#print axioms original_term_eight
#print axioms original_term_fourteen
#print axioms original_term_seventeen
end
end JonesRec.Holonomic.Born23MomentBinding811
