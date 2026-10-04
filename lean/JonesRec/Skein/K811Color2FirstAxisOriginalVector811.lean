import JonesRec.Skein.K811Color2FirstAxisVectorTransport811
import JonesRec.Skein.K811Color2FirstAxisUpper811
import JonesRec.Skein.K811Color2FirstAxisMovingPoleActual811

namespace JonesRec.Skein.K811Color2FirstAxisOriginalVector811
open K811Color2FirstAxisVectorTransport811 Recon.PolynomialCircuit
noncomputable section
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

/-- All four original moving-pole flux entries, with term5's positive sign. -/
def originalFlux (v N X Y : K) : Fin 2 → Fin 2 → K := fun i j =>
  if i=0 then
    if j=0 then K811Color2FirstAxisMovingPole811.flux v N X Y else
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits 5) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits 5)
  else if j=0 then
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits 5) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits 5)
  else
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 5) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 5)

theorem original_flux_upper_zero (v N Y : K) :
    originalFlux v N (v^2*N^2) Y=0 := by
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [originalFlux,ite_true,Pi.zero_apply]
    simp [K811Color2FirstAxisMovingPole811.flux]
  · change eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits 5) /
      eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits 5) = 0
    rw [K811Color2FirstAxisUpper811.numerator1_upper_zero,zero_div]
  · change eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits 5) /
      eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits 5) = 0
    rw [K811Color2FirstAxisUpper811.numerator2_upper_zero,zero_div]
  · change eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 5) /
      eval ![v,N,v^2*N^2,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 5) = 0
    rw [K811Color2FirstAxisUpper811.numerator3_upper_zero,zero_div]

/-- Every original flux entry is multiplied by its actual weighted source
coordinate; this is not a scalar quotient evaluation. -/
def originalFluxState (v : K) (n k1 k2 k3 : ℕ) (a b : Fin 2) : K :=
  fluxState v n k1 k2 k3 a b
    (originalFlux v (v^n) ((v^k1)^2) ((v^k2)^2))

theorem actual_original_upper_state_zero (v : K) (n k2 k3 : ℕ) (a b : Fin 2) :
    originalFluxState v n (n+1) k2 k3 a b=0 := by
  have he : (v^(n+1))^2=v^2*(v^n)^2 := by rw [pow_succ']; ring
  simp only [originalFluxState,he,original_flux_upper_zero,fluxState,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero]

/-- Complete original flux difference in the strict old first-index box. -/
theorem actual_original_flux_difference (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (hk : k1<n) (a b : Fin 2) :
    originalFluxState v n (k1+1) k2 k3 a b-originalFluxState v n k1 k2 k3 a b =
    fluxState v n k1 k2 k3 a b
      (fun p q => transported v (v^n) (v^k1) (v^k2)
        (originalFlux v (v^n) ((v^(k1+1))^2) ((v^k2)^2)) p q-
          originalFlux v (v^n) ((v^k1)^2) ((v^k2)^2) p q) :=
  actual_flux_difference v n k1 k2 k3 hk a b _ _

/-- Genuine old-box boundary terms remain at k1=n and k1=0. The separately
proved zero at n+1 does not replace the singular old endpoint at n. -/
theorem actual_original_finite_flux (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (a b : Fin 2) :
    (∑ k ∈ Finset.range n, fluxState v n k k2 k3 a b
      (fun p q => transported v (v^n) (v^k) (v^k2)
        (originalFlux v (v^n) ((v^(k+1))^2) ((v^k2)^2)) p q-
          originalFlux v (v^n) ((v^k)^2) ((v^k2)^2) p q)) =
    originalFluxState v n n k2 k3 a b-originalFluxState v n 0 k2 k3 a b :=
  actual_finite_flux v n k2 k3 a b
    (fun k => originalFlux v (v^n) ((v^k)^2) ((v^k2)^2))

#print axioms original_flux_upper_zero
#print axioms actual_original_upper_state_zero
#print axioms actual_original_flux_difference
#print axioms actual_original_finite_flux
end
end JonesRec.Skein.K811Color2FirstAxisOriginalVector811
