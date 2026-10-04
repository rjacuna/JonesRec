import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811

/-! Contract the already checked coefficient balances with the actual state.
No source transition, coefficient identity, source-zero or Ann premise is
supplied. The incident transport stays in the strict old first-index box.
The finite theorem retains its genuine upper and lower flux states. -/
namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleStateBalance811
open K811Color2FirstAxisMovingPoleProducts811
open K811Color2FirstAxisSavedIncident811 K811Color2FirstAxisSavedBasis811
open K811Color2FirstAxisOriginalVector811 K811Color2FirstAxisVectorTransport811
open K811Color2FirstAxisFactorDomain811
open Holonomic.Boundary13State811 (tailBits)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

private theorem incident_first_column (v N X Y : K) (j : Fin 4) :
    savedIncident v N X Y j 0 =
      if j=0 then K811Color2FirstAxisLiteral811.literal1 v N X Y else 0 := by
  fin_cases j
  · exact incident00_literal _ _ _ _
  · simp [savedIncident,numerator,denominator,numerator10]
  · simp [savedIncident,numerator,denominator,numerator20]
  · simp [savedIncident,numerator,denominator,numerator30]

/-- The complete four-coordinate coefficient law, with literal coefficients
independent of the first index. The three packed balances are reused. -/
theorem actual_coefficient_balance (v : K) [Ore.QGeneric v]
    (n k1 k2 : ℕ) (h1 : k1<n) (h2 : k2≤n) (c : Fin 4) :
    K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k1)^2) ((v^k2)^2) =
      (∑ j : Fin 4, shiftedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) j *
        savedIncident v (v^n) ((v^k1)^2) ((v^k2)^2) j c) -
      originalFlux v (v^n) ((v^k1)^2) ((v^k2)^2) (tailBits c).1 (tailBits c).2 +
      ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
        savedBasis v (v^n) ((v^k1)^2) ((v^k2)^2) i c := by
  have hF := actual_factor_nonzero v n k1 k2 h1 h2
  fin_cases c
  · have hR := K811Color2FirstAxisMovingPoleActual811.regular_at v n k1 k2 h1 h2
    have hs := K811Color2FirstAxisMovingPoleActual811.actual_scalar_telescope
      v n k1 k2 h1 h2
    have hp : K811Color2FirstAxisSavedBasis811.literal2
        v (v^n) ((v^k1)^2) ((v^k2)^2) =
        1/((v^k1)^2-1/(v^4*(v^n)^2)) := by
      calc
        _ = K811Color2FirstAxisLiteral811.literal6
            v (v^n) ((v^k1)^2) ((v^k2)^2) := by
          unfold K811Color2FirstAxisSavedBasis811.literal2
            K811Color2FirstAxisLiteral811.literal6
          apply congrArg₂ (fun a b : K => a/b)
          · unfold K811Color2FirstAxisLiteral811.numerator6; ring
          · unfold K811Color2FirstAxisLiteral811.denominator6; ring
        _ = _ := K811Color2FirstAxisLiteral811.literal6_alias _ _ _ _ hR
    simp only [Fin.sum_univ_succ,incident_first_column] at ⊢
    simp [incident_first_column,savedBasis,K811Color2FirstAxisSavedBasis811.literal0,
      K811Color2FirstAxisSavedBasis811.literal1,shifted_flux_alias,
      coefficient0_alias,coefficient1_alias,hp,originalFlux,tailBits,
      K811Color2FirstAxisLiteral811.literal0_alias _ _ _ _ hR,
      K811Color2FirstAxisLiteral811.literal1_alias _ _ _ _ hR]
    linear_combination hs
  · have hs := K811Color2FirstAxisOriginalActual811.actual_original_balance1
      v n k1 k2 h1 h2
    simp_rw [original_terms1_alias _ _ _ _ hF] at hs
    simp only [termMeaning,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] at hs
    simp only [Fin.sum_univ_succ]
    norm_num only [Fin.succ,Fin.isValue] at hs ⊢
    linear_combination hs
  · have hs := K811Color2FirstAxisOriginalActual811.actual_original_balance2
      v n k1 k2 h1 h2
    simp_rw [original_terms2_alias _ _ _ _ hF] at hs
    simp only [termMeaning,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] at hs
    simp only [Fin.sum_univ_succ]
    norm_num only [Fin.succ,Fin.isValue] at hs ⊢
    linear_combination hs
  · have hs := K811Color2FirstAxisOriginalActual811.actual_original_balance3
      v n k1 k2 h1 h2
    simp_rw [original_terms3_alias _ _ _ _ hF] at hs
    simp only [termMeaning,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] at hs
    simp only [Fin.sum_univ_succ]
    norm_num only [Fin.succ,Fin.isValue] at hs ⊢
    linear_combination hs

def firstState (v : K) (n k1 k2 k3 : ℕ) (t c : Fin 4) : K :=
  Holonomic.WeightedChannelState811.state v n k1 k2 k3
    (Holonomic.FirstAxisSourceRow811.coord
      (tailBits c).1 (tailBits c).2 (tailBits t).1 (tailBits t).2)

/-- The literal saved flux contraction is the actual next-minus-current flux.
All four first-pair coordinates and both tail bits are retained. -/
theorem actual_saved_flux_difference (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1<n) (h2 : k2≤n) (t : Fin 4) :
    (∑ c : Fin 4,
      ((∑ j : Fin 4, shiftedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) j *
        savedIncident v (v^n) ((v^k1)^2) ((v^k2)^2) j c) -
        originalFlux v (v^n) ((v^k1)^2) ((v^k2)^2) (tailBits c).1 (tailBits c).2) *
      firstState v n k1 k2 k3 t c) =
    originalFluxState v n (k1+1) k2 k3 (tailBits t).1 (tailBits t).2 -
      originalFluxState v n k1 k2 k3 (tailBits t).1 (tailBits t).2 := by
  rw [actual_original_flux_difference v n k1 k2 k3 h1]
  have he : (v^(k1+1))^2 = v^2*(v^k1)^2 := by rw [pow_succ']; ring
  rw [he]
  simp_rw [shifted_flux_alias,actual_saved_incident v n k1 k2 h1 h2]
  simp [fluxState,transported,firstState,Fin.sum_univ_succ,tailBits]
  ring

/-- The complete actual moving-pole state balance in the strict old box.
This uses proved coefficient identities and actual index transport, rather
than assuming that a chosen source relation vanishes. -/
theorem actual_state_balance (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1<n) (h2 : k2≤n) (t : Fin 4) :
    K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k1)^2) ((v^k2)^2) *
      (∑ c : Fin 4, firstState v n k1 k2 k3 t c) =
    originalFluxState v n (k1+1) k2 k3 (tailBits t).1 (tailBits t).2 -
      originalFluxState v n k1 k2 k3 (tailBits t).1 (tailBits t).2 +
    ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
      Holonomic.Boundary13State811.state v n k1 k2 k3 (i,t) := by
  calc
    _ = ∑ c : Fin 4,
        (((∑ j : Fin 4, shiftedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) j *
          savedIncident v (v^n) ((v^k1)^2) ((v^k2)^2) j c) -
          originalFlux v (v^n) ((v^k1)^2) ((v^k2)^2) (tailBits c).1 (tailBits c).2) +
          ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
            savedBasis v (v^n) ((v^k1)^2) ((v^k2)^2) i c) *
        firstState v n k1 k2 k3 t c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [actual_coefficient_balance v n k1 k2 h1 h2 c]
    _ = (∑ c : Fin 4,
        ((∑ j : Fin 4, shiftedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) j *
          savedIncident v (v^n) ((v^k1)^2) ((v^k2)^2) j c) -
          originalFlux v (v^n) ((v^k1)^2) ((v^k2)^2) (tailBits c).1 (tailBits c).2) *
        firstState v n k1 k2 k3 t c) +
        ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
          (∑ c : Fin 4, savedBasis v (v^n) ((v^k1)^2) ((v^k2)^2) i c *
            firstState v n k1 k2 k3 t c) := by
      simp only [add_mul,Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_mul,mul_assoc,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [actual_saved_flux_difference v n k1 k2 k3 h1 h2 t]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simpa only [firstState] using congrArg
        (fun z : K => savedCoefficient v (v^n) ((v^k2)^2) i * z)
        (actual_saved_basis_state v n k1 k2 k3 i t)

/-- Strict finite reduction with the literal coefficients pulled outside the
first-index sum. Both real old-box boundary states remain in the conclusion. -/
theorem actual_strict_finite_balance (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (t : Fin 4) :
    (∑ k ∈ Finset.range n,
      K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
        (∑ c : Fin 4, firstState v n k k2 k3 t c)) =
    originalFluxState v n n k2 k3 (tailBits t).1 (tailBits t).2 -
      originalFluxState v n 0 k2 k3 (tailBits t).1 (tailBits t).2 +
    ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
      (∑ k ∈ Finset.range n, Holonomic.Boundary13State811.state v n k k2 k3 (i,t)) := by
  calc
    _ = ∑ k ∈ Finset.range n,
        (originalFluxState v n (k+1) k2 k3 (tailBits t).1 (tailBits t).2 -
          originalFluxState v n k k2 k3 (tailBits t).1 (tailBits t).2 +
          ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
            Holonomic.Boundary13State811.state v n k k2 k3 (i,t)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact actual_state_balance v n k k2 k3 (Finset.mem_range.mp hk) h2 t
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_range_sub
        (fun k => originalFluxState v n k k2 k3 (tailBits t).1 (tailBits t).2) n]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

#print axioms actual_coefficient_balance
#print axioms actual_saved_flux_difference
#print axioms actual_state_balance
#print axioms actual_strict_finite_balance
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleStateBalance811
