import JonesRec.Holonomic.Born23SourceSnapshot811
import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_2_C1

/-! Literal original first-incident fluxes on the joint-born stratum.
Only X2=1 is specialized. Original scalar term5 numerators and denominators
are bound separately before any cancellation of their retained color factor. -/
namespace JonesRec.Holonomic.Born23FluxFactors811
open Born23SourceFactors811 Recon.PolynomialCircuit JonesRec.Ore.Check.A811Born23Scalar
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

structure Regular (v N X : K) : Prop extends toSourceRegular : Born23SourceFactors811.Regular v N X where
  color3 : v^6*N^2-1 ≠ 0

theorem regular_at (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    Regular v (v^n) ((v^k)^2) := by
  refine ⟨Born23SourceFactors811.regular_at v n k hk,?_⟩
  rw [← pow_mul,← pow_add]
  exact QSeries.RacahNewton.power_minus_ne v _ (by omega)

def P (v N X : K) : K := -v^12*N^6+v^6*N^4*X+2*v^4*N^2-v^2*N^2-X
def Q (v N X : K) : K :=
  -2*v^18*N^8+v^16*N^8+v^14*N^6*X+v^12*N^6+3*v^10*N^4-2*v^8*N^4-
    v^6*N^4*X-2*v^6*N^2*X+v^4*N^2*X-2*v^4*N^2+v^2*N^2+X

def numeratorZeroZero (v N X : K) : K := (X-1)*(X-v^2*N^2)*(v^10*N^4-1)
def denominatorZeroZero (v N X : K) : K := N^2*v^6*(v^4*N^2-1)*(v^6*N^4-1)*(X-v^4*N^2)

def literalNumeratorZeroZero (v N X : K) : K :=
  eval (FULLINCIDENT_N_2_C1.atOne ![v,N,X]) (FULLINCIDENT_N_2_C1.originalNumeratorCircuits 5)

theorem literal_numerator_zerozero (v N X : K) :
    literalNumeratorZeroZero v N X=numeratorZeroZero v N X*(v^4*N^2-1) := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_2_C1.p4 = _
  simp [FULLINCIDENT_N_2_C1.p4, FULLINCIDENT_N_2_C1.p4_chunk0, FULLINCIDENT_N_2_C1.p4_chunk1, FULLINCIDENT_N_2_C1.p4_chunk2,eval,numeratorZeroZero]
  ring

def literalDenominatorZeroZero (v N X : K) : K :=
  eval (FULLINCIDENT_N_2_C1.atOne ![v,N,X]) (FULLINCIDENT_N_2_C1.originalDenominatorCircuits 5)

theorem literal_denominator_zerozero (v N X : K) :
    literalDenominatorZeroZero v N X=denominatorZeroZero v N X*(v^4*N^2-1) := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_2_C1.p0 = _
  simp [FULLINCIDENT_N_2_C1.p0, FULLINCIDENT_N_2_C1.p0_chunk0, FULLINCIDENT_N_2_C1.p0_chunk1, FULLINCIDENT_N_2_C1.p0_chunk2, FULLINCIDENT_N_2_C1.p0_chunk3,eval,denominatorZeroZero]
  ring

theorem literal_flux_zerozero (v N X : K) (h : Regular v N X) :
    literalNumeratorZeroZero v N X/literalDenominatorZeroZero v N X=
      numeratorZeroZero v N X/denominatorZeroZero v N X := by
  rw [literal_numerator_zerozero,literal_denominator_zerozero]
  exact mul_div_mul_right _ _ h.color2

def numeratorZeroOne (v N X : K) : K := (X-v^2*N^2)^2*(v^10*N^4-1)
def denominatorZeroOne (v N X : K) : K := (v^2-1)*N^4*v^8*(v^6*N^4-1)*(X-v^4*N^2)

def literalNumeratorZeroOne (v N X : K) : K :=
  eval (FULLINCIDENT_N_2_C3.atOne ![v,N,X]) (FULLINCIDENT_N_2_C3.originalNumeratorCircuits 5)

theorem literal_numerator_zeroone (v N X : K) :
    literalNumeratorZeroOne v N X=numeratorZeroOne v N X*(v^4*N^2-1) := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_2_C3.p5 = _
  simp [FULLINCIDENT_N_2_C3.p5, FULLINCIDENT_N_2_C3.p5_chunk0, FULLINCIDENT_N_2_C3.p5_chunk1,eval,numeratorZeroOne]
  ring

def literalDenominatorZeroOne (v N X : K) : K :=
  eval (FULLINCIDENT_N_2_C3.atOne ![v,N,X]) (FULLINCIDENT_N_2_C3.originalDenominatorCircuits 5)

theorem literal_denominator_zeroone (v N X : K) :
    literalDenominatorZeroOne v N X=denominatorZeroOne v N X*(v^4*N^2-1) := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_2_C3.p13 = _
  simp [FULLINCIDENT_N_2_C3.p13, FULLINCIDENT_N_2_C3.p13_chunk0, FULLINCIDENT_N_2_C3.p13_chunk1, FULLINCIDENT_N_2_C3.p13_chunk2, FULLINCIDENT_N_2_C3.p13_chunk3,eval,denominatorZeroOne]
  ring

theorem literal_flux_zeroone (v N X : K) (h : Regular v N X) :
    literalNumeratorZeroOne v N X/literalDenominatorZeroOne v N X=
      numeratorZeroOne v N X/denominatorZeroOne v N X := by
  rw [literal_numerator_zeroone,literal_denominator_zeroone]
  exact mul_div_mul_right _ _ h.color2

def numeratorOneOne (v N X : K) : K := (X-v^2*N^2)^2*(v^10*N^4-1)^2*P v N X
def denominatorOneOne (v N X : K) : K := N^2*(v^2-1)^2*v^4*(v^6*N^4-1)^2*(X-v^4*N^2)^2

def literalNumeratorOneOne (v N X : K) : K :=
  eval (FULLINCIDENT_N_8_C3.atOne ![v,N,X]) (FULLINCIDENT_N_8_C3.originalNumeratorCircuits 5)

theorem literal_numerator_oneone (v N X : K) :
    literalNumeratorOneOne v N X=numeratorOneOne v N X*(v^4*N^2-1) := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_8_C3.p4 = _
  simp [FULLINCIDENT_N_8_C3.p4, FULLINCIDENT_N_8_C3.p4_chunk0, FULLINCIDENT_N_8_C3.p4_chunk1, FULLINCIDENT_N_8_C3.p4_chunk10, FULLINCIDENT_N_8_C3.p4_chunk11, FULLINCIDENT_N_8_C3.p4_chunk12, FULLINCIDENT_N_8_C3.p4_chunk13, FULLINCIDENT_N_8_C3.p4_chunk14, FULLINCIDENT_N_8_C3.p4_chunk15, FULLINCIDENT_N_8_C3.p4_chunk2, FULLINCIDENT_N_8_C3.p4_chunk3, FULLINCIDENT_N_8_C3.p4_chunk4, FULLINCIDENT_N_8_C3.p4_chunk5, FULLINCIDENT_N_8_C3.p4_chunk6, FULLINCIDENT_N_8_C3.p4_chunk7, FULLINCIDENT_N_8_C3.p4_chunk8, FULLINCIDENT_N_8_C3.p4_chunk9,eval,numeratorOneOne,P]
  ring

def literalDenominatorOneOne (v N X : K) : K :=
  eval (FULLINCIDENT_N_8_C3.atOne ![v,N,X]) (FULLINCIDENT_N_8_C3.originalDenominatorCircuits 5)

theorem literal_denominator_oneone (v N X : K) :
    literalDenominatorOneOne v N X=denominatorOneOne v N X*(v^4*N^2-1) := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_8_C3.p11 = _
  simp [FULLINCIDENT_N_8_C3.p11, FULLINCIDENT_N_8_C3.p11_chunk0, FULLINCIDENT_N_8_C3.p11_chunk1, FULLINCIDENT_N_8_C3.p11_chunk10, FULLINCIDENT_N_8_C3.p11_chunk11, FULLINCIDENT_N_8_C3.p11_chunk12, FULLINCIDENT_N_8_C3.p11_chunk13, FULLINCIDENT_N_8_C3.p11_chunk2, FULLINCIDENT_N_8_C3.p11_chunk3, FULLINCIDENT_N_8_C3.p11_chunk4, FULLINCIDENT_N_8_C3.p11_chunk5, FULLINCIDENT_N_8_C3.p11_chunk6, FULLINCIDENT_N_8_C3.p11_chunk7, FULLINCIDENT_N_8_C3.p11_chunk8, FULLINCIDENT_N_8_C3.p11_chunk9,eval,denominatorOneOne]
  ring

theorem literal_flux_oneone (v N X : K) (h : Regular v N X) :
    literalNumeratorOneOne v N X/literalDenominatorOneOne v N X=
      numeratorOneOne v N X/denominatorOneOne v N X := by
  rw [literal_numerator_oneone,literal_denominator_oneone]
  exact mul_div_mul_right _ _ h.color2

def numeratorTwoOne (v N X : K) : K := (X-v^2*N^2)^2*(v^10*N^4-1)^2*Q v N X
def denominatorTwoOne (v N X : K) : K := N^2*(v^2-1)^2*v^2*(v^6*N^2-1)^2*(v^6*N^4-1)^2*(X-v^4*N^2)^2

def literalNumeratorTwoOne (v N X : K) : K :=
  eval (FULLINCIDENT_N_11_C3.atOne ![v,N,X]) (FULLINCIDENT_N_11_C3.originalNumeratorCircuits 5)

theorem literal_numerator_twoone (v N X : K) :
    literalNumeratorTwoOne v N X=numeratorTwoOne v N X*(v^4*N^2-1) := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_11_C3.p4 = _
  simp [FULLINCIDENT_N_11_C3.p4, FULLINCIDENT_N_11_C3.p4_chunk0, FULLINCIDENT_N_11_C3.p4_chunk1, FULLINCIDENT_N_11_C3.p4_chunk10, FULLINCIDENT_N_11_C3.p4_chunk11, FULLINCIDENT_N_11_C3.p4_chunk12, FULLINCIDENT_N_11_C3.p4_chunk13, FULLINCIDENT_N_11_C3.p4_chunk14, FULLINCIDENT_N_11_C3.p4_chunk15, FULLINCIDENT_N_11_C3.p4_chunk16, FULLINCIDENT_N_11_C3.p4_chunk17, FULLINCIDENT_N_11_C3.p4_chunk18, FULLINCIDENT_N_11_C3.p4_chunk19, FULLINCIDENT_N_11_C3.p4_chunk2, FULLINCIDENT_N_11_C3.p4_chunk20, FULLINCIDENT_N_11_C3.p4_chunk21, FULLINCIDENT_N_11_C3.p4_chunk22, FULLINCIDENT_N_11_C3.p4_chunk23, FULLINCIDENT_N_11_C3.p4_chunk24, FULLINCIDENT_N_11_C3.p4_chunk25, FULLINCIDENT_N_11_C3.p4_chunk26, FULLINCIDENT_N_11_C3.p4_chunk27, FULLINCIDENT_N_11_C3.p4_chunk28, FULLINCIDENT_N_11_C3.p4_chunk29, FULLINCIDENT_N_11_C3.p4_chunk3, FULLINCIDENT_N_11_C3.p4_chunk30, FULLINCIDENT_N_11_C3.p4_chunk31, FULLINCIDENT_N_11_C3.p4_chunk32, FULLINCIDENT_N_11_C3.p4_chunk33, FULLINCIDENT_N_11_C3.p4_chunk34, FULLINCIDENT_N_11_C3.p4_chunk4, FULLINCIDENT_N_11_C3.p4_chunk5, FULLINCIDENT_N_11_C3.p4_chunk6, FULLINCIDENT_N_11_C3.p4_chunk7, FULLINCIDENT_N_11_C3.p4_chunk8, FULLINCIDENT_N_11_C3.p4_chunk9,eval,numeratorTwoOne,Q]
  ring

def literalDenominatorTwoOne (v N X : K) : K :=
  eval (FULLINCIDENT_N_11_C3.atOne ![v,N,X]) (FULLINCIDENT_N_11_C3.originalDenominatorCircuits 5)

theorem literal_denominator_twoone (v N X : K) :
    literalDenominatorTwoOne v N X=denominatorTwoOne v N X*(v^4*N^2-1) := by
  change eval (![v,N,X,1] : Fin 4 → K) FULLINCIDENT_N_11_C3.p11 = _
  simp [FULLINCIDENT_N_11_C3.p11, FULLINCIDENT_N_11_C3.p11_chunk0, FULLINCIDENT_N_11_C3.p11_chunk1, FULLINCIDENT_N_11_C3.p11_chunk10, FULLINCIDENT_N_11_C3.p11_chunk11, FULLINCIDENT_N_11_C3.p11_chunk12, FULLINCIDENT_N_11_C3.p11_chunk13, FULLINCIDENT_N_11_C3.p11_chunk14, FULLINCIDENT_N_11_C3.p11_chunk15, FULLINCIDENT_N_11_C3.p11_chunk16, FULLINCIDENT_N_11_C3.p11_chunk17, FULLINCIDENT_N_11_C3.p11_chunk18, FULLINCIDENT_N_11_C3.p11_chunk19, FULLINCIDENT_N_11_C3.p11_chunk2, FULLINCIDENT_N_11_C3.p11_chunk20, FULLINCIDENT_N_11_C3.p11_chunk21, FULLINCIDENT_N_11_C3.p11_chunk22, FULLINCIDENT_N_11_C3.p11_chunk23, FULLINCIDENT_N_11_C3.p11_chunk24, FULLINCIDENT_N_11_C3.p11_chunk25, FULLINCIDENT_N_11_C3.p11_chunk26, FULLINCIDENT_N_11_C3.p11_chunk27, FULLINCIDENT_N_11_C3.p11_chunk28, FULLINCIDENT_N_11_C3.p11_chunk29, FULLINCIDENT_N_11_C3.p11_chunk3, FULLINCIDENT_N_11_C3.p11_chunk30, FULLINCIDENT_N_11_C3.p11_chunk31, FULLINCIDENT_N_11_C3.p11_chunk32, FULLINCIDENT_N_11_C3.p11_chunk33, FULLINCIDENT_N_11_C3.p11_chunk34, FULLINCIDENT_N_11_C3.p11_chunk35, FULLINCIDENT_N_11_C3.p11_chunk36, FULLINCIDENT_N_11_C3.p11_chunk4, FULLINCIDENT_N_11_C3.p11_chunk5, FULLINCIDENT_N_11_C3.p11_chunk6, FULLINCIDENT_N_11_C3.p11_chunk7, FULLINCIDENT_N_11_C3.p11_chunk8, FULLINCIDENT_N_11_C3.p11_chunk9,eval,denominatorTwoOne]
  ring

theorem literal_flux_twoone (v N X : K) (h : Regular v N X) :
    literalNumeratorTwoOne v N X/literalDenominatorTwoOne v N X=
      numeratorTwoOne v N X/denominatorTwoOne v N X := by
  rw [literal_numerator_twoone,literal_denominator_twoone]
  exact mul_div_mul_right _ _ h.color2

def flux (v N X : K) : Fin 3 → Fin 2 → K := ![
  ![numeratorZeroZero v N X/denominatorZeroZero v N X,
    numeratorZeroOne v N X/denominatorZeroOne v N X],
  ![0,numeratorOneOne v N X/denominatorOneOne v N X],
  ![0,numeratorTwoOne v N X/denominatorTwoOne v N X]]

theorem denominators_ne (v N X : K) (h : Regular v N X) :
    denominatorZeroZero v N X ≠ 0 ∧ denominatorZeroOne v N X ≠ 0 ∧
      denominatorOneOne v N X ≠ 0 ∧ denominatorTwoOne v N X ≠ 0 := by
  have hf : X-v^4*N^2 ≠ 0 := by
    intro he
    apply h.forward
    linear_combination -he
  unfold denominatorZeroZero denominatorZeroOne denominatorOneOne denominatorTwoOne
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply_rules [h.N_ne,h.v_ne,h.color2,h.odd,h.quantum,h.color3,hf,mul_ne_zero,pow_ne_zero]

theorem literal_denominators_ne (v N X : K) (h : Regular v N X) :
    literalDenominatorZeroZero v N X ≠ 0 ∧ literalDenominatorZeroOne v N X ≠ 0 ∧
      literalDenominatorOneOne v N X ≠ 0 ∧ literalDenominatorTwoOne v N X ≠ 0 := by
  rw [literal_denominator_zerozero,literal_denominator_zeroone,
    literal_denominator_oneone,literal_denominator_twoone]
  rcases denominators_ne v N X h with ⟨h0,h1,h2,h3⟩
  exact ⟨mul_ne_zero h0 h.color2,mul_ne_zero h1 h.color2,
    mul_ne_zero h2 h.color2,mul_ne_zero h3 h.color2⟩

theorem lower_first_zero (v N : K) (r : Fin 3) : flux v N 1 r 0=0 := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;> simp [flux,numeratorZeroZero]

theorem terminal_shift_zero (v N : K) (r : Fin 3) (c : Fin 2) :
    flux v N (v^2*N^2) r c=0 := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  have hc : c=0 ∨ c=1 := by omega
  rcases hr with rfl | rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [flux,numeratorZeroZero,numeratorZeroOne,numeratorOneOne,numeratorTwoOne]

#print axioms regular_at
#print axioms literal_numerator_zerozero
#print axioms literal_denominator_zerozero
#print axioms literal_flux_zerozero
#print axioms literal_numerator_zeroone
#print axioms literal_denominator_zeroone
#print axioms literal_flux_zeroone
#print axioms literal_numerator_oneone
#print axioms literal_denominator_oneone
#print axioms literal_flux_oneone
#print axioms literal_numerator_twoone
#print axioms literal_denominator_twoone
#print axioms literal_flux_twoone
#print axioms denominators_ne
#print axioms literal_denominators_ne
#print axioms lower_first_zero
#print axioms terminal_shift_zero
end
end JonesRec.Holonomic.Born23FluxFactors811
