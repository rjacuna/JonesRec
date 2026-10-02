import JonesRec.QSeries.RacahNewtonProduct
/-! Endpoint-regular product certificate for the q-Racah Newton sum. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000

noncomputable def denominator (q N : K) (k : ℕ) : K :=
  (poch q q k)^2 * poch q N⁻¹ k * poch q (q^2*N) k
noncomputable def amplitude (q E N : K) (k : ℕ) : K :=
  q^k * channel q E k / denominator q N k
noncomputable def term (q C E N : K) (k : ℕ) : K :=
  amplitude q E N k * channel q C k
noncomputable def common (q C E N : K) (k : ℕ) : K :=
  amplitude q E N k * envelope q C k
noncomputable def flux (q C E N : K) : ℕ → K
  | 0 => 0
  | k+1 => channel q C k * channel q E (k+1) / denominator q N k

@[simp] theorem flux_zero (q C E N : K) : flux q C E N 0 = 0 := rfl

theorem denominator_succ (q N : K) (k : ℕ) :
    denominator q N (k+1) = denominator q N k * (1-q^(k+1))^2 *
      (1-N⁻¹*q^k)*(1-q^2*N*q^k) := by
  unfold denominator
  simp only [poch_succ,pow_succ]
  ring

theorem channel_succ (q C : K) (k : ℕ) :
    channel q C (k+1) = channel q C k*(1-C⁻¹*q^k)*(1-q*C*q^k) := by
  unfold channel
  rw [poch_succ,poch_succ]
  ring

/-- The next flux uses only the current denominator, even at the upper endpoint. -/
theorem flux_next (q C E N : K) (hq : q ≠ 0) (hE : E ≠ 0)
    (k : ℕ) (hd : denominator q N k ≠ 0) :
    flux q C E N (k+1) = term q C E N k * shiftedFluxRatio q E (q^k) := by
  simp only [flux,channel_succ,term,amplitude,shiftedFluxRatio]
  field_simp

/-- The regular product certificate agrees with its common-envelope form. -/
theorem flux_common (q C E N : K) (hq : q ≠ 0) (hC : C ≠ 0) (hN : N ≠ 0)
    (hqm : q*C-1 ≠ 0) (hm : 1-C ≠ 0)
    (k : ℕ) (hd : ∀ j ≤ k, denominator q N j ≠ 0) :
    flux q C E N k = common q C E N k * regularFlux q C N (q^k) := by
  cases k with
  | zero => simp [flux,regularFlux]
  | succ k =>
    have hd0 := hd k (by omega)
    have hd1 := hd (k+1) (by omega)
    rw [denominator_succ] at hd1
    have hf1 : 1-q^(k+1) ≠ 0 := by
      simp only [mul_ne_zero_iff] at hd1
      intro hz
      apply hd1.1.1.2
      rw [hz]
      simp
    have hf2 : 1-N⁻¹*q^k ≠ 0 := by
      simp only [mul_ne_zero_iff] at hd1
      exact hd1.1.2
    have hf3 : 1-q^2*N*q^k ≠ 0 := by
      simp only [mul_ne_zero_iff] at hd1
      exact hd1.2
    unfold common amplitude regularFlux
    rw [envelope_succ q C hq hC,denominator_succ]
    have hnsub : N-q^k ≠ 0 := by
      intro hz
      apply hf2
      field_simp
      linear_combination hz
    simp only [flux]
    field_simp [hq,hC,hN,hd0,hf1,hf2,hf3,hnsub]
    simp only [pow_succ]
    have hf3' : 1-N*q^2*q^k ≠ 0 := by
      simpa only [mul_comm,mul_left_comm,mul_assoc] using hf3
    field_simp [hf3']
    linear_combination -(channel q C k * channel q E (k+1)) * (mul_inv_cancel₀ hf3')

/-- Pointwise telescoping with no artificial support-pole assumptions. -/
theorem term_certificate (q C E N : K)
    (hq : q ≠ 0) (hC : C ≠ 0) (hE : E ≠ 0) (hN : N ≠ 0)
    (hCC : 1-q*C^2 ≠ 0) (hCp : 1+q*C ≠ 0) (hCm : 1-q*C ≠ 0)
    (hC1 : C-1 ≠ 0) (hCplus : 1+C ≠ 0)
    (hqm : q*C-1 ≠ 0) (hm : 1-C ≠ 0)
    (k : ℕ) (hd : ∀ j ≤ k, denominator q N j ≠ 0) :
    rise q C N * term q (q*C) E N k + fall q C N * term q (C/q) E N k -
      (rise q C N + fall q C N + eigen q E) * term q C E N k =
    flux q C E N (k+1) - flux q C E N k := by
  have hw := channel_envelope q C hq hC hqm hm k
  have hp := next_channel_envelope q C hm hCm k
  have hm' := prev_channel_envelope q C hq hC hqm hC1 k
  have hs := regular_scalar q C E N (q^k) hN hE (pow_ne_zero _ hq)
    hCC hCp hCm hC1 hCplus hqm hm
  rw [flux_next q C E N hq hE k (hd k (by omega)),
    flux_common q C E N hq hC hN hqm hm k hd]
  simp only [term,common]
  rw [hw,hp,hm']
  linear_combination (amplitude q E N k * envelope q C k)*hs

#print axioms flux_next
#print axioms flux_common
#print axioms term_certificate
end JonesRec.QSeries.RacahNewton
