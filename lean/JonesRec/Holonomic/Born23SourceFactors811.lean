import JonesRec.Holonomic.Born23IncidentRational811

/-! Compact factors of the selected original born23 source fractions.
The original denominator factors stay explicit, including the color factor
which cancels only under proved genericity. -/
namespace JonesRec.Holonomic.Born23SourceFactors811
open QSeries QSeries.RacahNewton Born23Incident811 Born23IncidentRational811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

structure Regular (v N X : K) : Prop extends RankFourPrimitive811.Regular v N X where
  odd : v^6*N^4-1 ≠ 0
  forward : v^4*N^2-X ≠ 0

theorem regular_at (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    Regular v (v^n) ((v^k)^2) := by
  refine ⟨RankFourPrimitive811.regular_lattice v n k,?_,?_⟩
  · rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  · rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)

def scalarZero (v N X : K) : K :=
  -((v^2*N^2-X)*(v^10*N^4-1))/(v^6*N^2*(v^6*N^4-1)*(v^4*N^2-X))
def scalarOne (v N X : K) : K :=
  -(N^2*(v^10*N^4-1)^2*(v^2*N^2-X)*(v^4*N^2*X-1))/
    ((v^6*N^4-1)^2*(v^4*N^2-X)^2)
def scalarTwo (v N X : K) : K := scalarOne v N X*v^2/(v^2*X-1)

private theorem top_factor (v N V : K) (h : Regular v N (V^2)) (hV : V ≠ 0) :
    topQuantumRatio v N V=
      (v^10*N^4-1)*(v^4*N^2*V^2-1)/(v^2*(v^6*N^4-1)*(v^4*N^2-V^2)) := by
  unfold topQuantumRatio Q
  field_simp [h.v_ne,h.N_ne,hV,h.quantum,h.odd,h.forward]

theorem source_zero_factor (v N V : K) (h : Regular v N (V^2)) (hV : V ≠ 0)
    (c : Fin 2) : originalSourceZero v N V c=scalarZero v N (V^2) := by
  unfold originalSourceZero negativeTopColor
  rw [top_factor v N V h hV]
  unfold fr scalarZero
  simp only [zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.N_ne,h.mixed,h.odd,h.forward]

theorem source_one_factor (v N V : K) (h : Regular v N (V^2)) (hV : V ≠ 0) :
    originalSourceOne v N V 1=scalarOne v N (V^2) := by
  simp only [originalSourceOne,Matrix.cons_val_one,Matrix.cons_val_zero]
  unfold positiveTopColor negativeTopColor
  rw [top_factor v N V h hV]
  unfold fr scalarOne
  simp only [zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.N_ne,h.mixed,h.odd,h.forward]

theorem source_two_factor (v N V : K) (h : Regular v N (V^2)) (hV : V ≠ 0) :
    originalSourceTwo v N V 1=scalarTwo v N (V^2) := by
  change originalSourceOne v N V 1/(V^2-v^(-2:ℤ))=scalarTwo v N (V^2)
  rw [source_one_factor v N V h hV]
  unfold scalarTwo
  simp only [zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.self]

/-- The expanded original source fractions each retain this color factor
before specializing and proving its nonvanishing. -/
def originalNumeratorZero (v N X : K) : K :=
  (v^2*N^2-X)*(v^10*N^4-1)*(v^4*N^2-1)
def originalDenominatorZero (v N X : K) : K :=
  -v^6*N^2*(v^6*N^4-1)*(v^4*N^2-X)*(v^4*N^2-1)
def originalNumeratorOne (v N X : K) : K :=
  -(N^2*(v^10*N^4-1)^2*(v^2*N^2-X)*(v^4*N^2*X-1)*(v^4*N^2-1))
def originalDenominatorOne (v N X : K) : K :=
  (v^6*N^4-1)^2*(v^4*N^2-X)^2*(v^4*N^2-1)
def originalNumeratorTwo (v N X : K) : K := originalNumeratorOne v N X*v^2
def originalDenominatorTwo (v N X : K) : K := originalDenominatorOne v N X*(v^2*X-1)

theorem original_denominators_ne (v N X : K) (h : Regular v N X) :
    originalDenominatorZero v N X ≠ 0 ∧ originalDenominatorOne v N X ≠ 0 ∧
      originalDenominatorTwo v N X ≠ 0 := by
  have h0 : originalDenominatorZero v N X ≠ 0 := by
    unfold originalDenominatorZero
    apply_rules [mul_ne_zero,neg_ne_zero.mpr,pow_ne_zero,h.v_ne,h.N_ne,h.odd,h.forward,h.color2]
  have h1 : originalDenominatorOne v N X ≠ 0 := by
    unfold originalDenominatorOne
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.odd) (pow_ne_zero _ h.forward)) h.color2
  exact ⟨h0,h1,mul_ne_zero h1 h.self⟩

theorem original_zero_fraction (v N X : K) (h : Regular v N X) :
    originalNumeratorZero v N X/originalDenominatorZero v N X=scalarZero v N X := by
  unfold originalNumeratorZero originalDenominatorZero scalarZero
  field_simp [h.v_ne,h.N_ne,h.odd,h.forward,h.color2]

theorem original_one_fraction (v N X : K) (h : Regular v N X) :
    originalNumeratorOne v N X/originalDenominatorOne v N X=scalarOne v N X := by
  unfold originalNumeratorOne originalDenominatorOne scalarOne
  simp only [neg_div]
  congr 1
  exact mul_div_mul_right _ _ h.color2

theorem original_two_fraction (v N X : K) (h : Regular v N X) :
    originalNumeratorTwo v N X/originalDenominatorTwo v N X=scalarTwo v N X := by
  unfold originalNumeratorTwo originalDenominatorTwo
  rw [div_mul_eq_div_mul_one_div,mul_div_right_comm,original_one_fraction v N X h]
  unfold scalarTwo
  ring

#print axioms regular_at
#print axioms source_zero_factor
#print axioms source_one_factor
#print axioms source_two_factor
#print axioms original_denominators_ne
#print axioms original_zero_fraction
#print axioms original_one_fraction
#print axioms original_two_fraction
end
end JonesRec.Holonomic.Born23SourceFactors811
