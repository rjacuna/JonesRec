import JonesRec.QSeries.RacahNewtonCert
/-! Product envelopes for the terminating q-Racah Newton expansion.
These identities never divide by a channel term or by its moving zeros. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
open scoped Classical
set_option maxHeartbeats 1000000

noncomputable def poch (q a : K) (k : ℕ) : K :=
  ∏ j ∈ Finset.range k, (1-a*q^j)
noncomputable def channel (q C : K) (k : ℕ) : K :=
  poch q C⁻¹ k * poch q (q*C) k
noncomputable def envelope (q C : K) (k : ℕ) : K :=
  poch q (q*C)⁻¹ k * poch q C k

@[simp] theorem poch_zero (q a : K) : poch q a 0 = 1 := by simp [poch]
theorem poch_succ (q a : K) (k : ℕ) :
    poch q a (k+1) = poch q a k*(1-a*q^k) := by
  simp only [poch,Finset.prod_range_succ]

theorem poch_shift (q a : K) (k : ℕ) :
    (1-a)*poch q (q*a) k = (1-a*q^k)*poch q a k := by
  have h := Finset.prod_range_succ' (fun j => 1-a*q^j) k
  rw [Finset.prod_range_succ] at h
  have he : (∏ j ∈ Finset.range k, (1-a*q^(j+1))) = poch q (q*a) k := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [pow_succ]
    ring
  simp only [pow_zero,mul_one] at h
  rw [he] at h
  simpa only [poch,mul_comm] using h.symm

theorem poch_shift_two (q a : K) (k : ℕ) :
    (1-a)*(1-q*a)*poch q (q*(q*a)) k =
    (1-a*q^k)*(1-q*a*q^k)*poch q a k := by
  calc
    _ = (1-a)*((1-q*a)*poch q (q*(q*a)) k) := by ring
    _ = (1-a)*((1-q*a*q^k)*poch q (q*a) k) := by rw [poch_shift]
    _ = (1-q*a*q^k)*((1-a)*poch q (q*a) k) := by ring
    _ = _ := by rw [poch_shift]; ring

private theorem inv_shift (q C : K) (hq : q ≠ 0) (hC : C ≠ 0) (k : ℕ) :
    (q*C-1)*poch q C⁻¹ k = (q*C-q^k)*poch q (q*C)⁻¹ k := by
  have he : q*(q*C)⁻¹ = C⁻¹ := by field_simp
  have h := poch_shift q (q*C)⁻¹ k
  rw [he] at h
  field_simp at h
  simp only [one_div] at h
  linear_combination h

/-- Channel products are a regular weight times a common envelope. -/
theorem channel_envelope (q C : K) (hq : q ≠ 0) (hC : C ≠ 0)
    (hqm : q*C-1 ≠ 0) (hm : 1-C ≠ 0) (k : ℕ) :
    channel q C k = weight q C (q^k)*envelope q C k := by
  have h1 := inv_shift q C hq hC k
  have h2 := poch_shift q C k
  have h : (q*C-1)*(1-C)*channel q C k =
      (q*C-q^k)*(1-C*q^k)*envelope q C k := by
    unfold channel envelope
    calc
      _ = ((q*C-1)*poch q C⁻¹ k)*((1-C)*poch q (q*C) k) := by ring
      _ = _ := by rw [h1,h2]; ring
  unfold weight
  field_simp
  linear_combination h

/-- The next channel uses the same envelope, even at k=c+1. -/
theorem next_channel_envelope (q C : K) (hm : 1-C ≠ 0)
    (hqm : 1-q*C ≠ 0) (k : ℕ) :
    channel q (q*C) k = nextWeight q C (q^k)*envelope q C k := by
  have h := poch_shift_two q C k
  rw [show q*(q*C)=q^2*C by ring] at h
  unfold channel nextWeight envelope
  field_simp
  simp only [one_div]
  linear_combination (poch q (q*C)⁻¹ k)*h

/-- The previous channel uses the same envelope without moving divisors. -/
theorem prev_channel_envelope (q C : K) (hq : q ≠ 0) (hC : C ≠ 0)
    (hqm : q*C-1 ≠ 0) (hm : C-1 ≠ 0) (k : ℕ) :
    channel q (C/q) k = prevWeight q C (q^k)*envelope q C k := by
  have hx : (C/q)⁻¹=q*C⁻¹ := by field_simp
  have hy : q*(C/q)=C := by field_simp
  have ha : q*(q*C)⁻¹=C⁻¹ := by field_simp
  have hb : q*(q*(q*C)⁻¹)=q*C⁻¹ := by rw [ha]
  have h := poch_shift_two q (q*C)⁻¹ k
  rw [hb,ha] at h
  field_simp at h
  simp only [div_eq_mul_inv,one_mul] at h
  unfold channel prevWeight envelope
  rw [hx,hy]
  field_simp
  simp only [div_eq_mul_inv,one_mul]
  linear_combination (poch q C k)*h

/-- Envelope at k+1 is an endpoint-regular multiple of the channel at k. -/
theorem envelope_succ (q C : K) (hq : q ≠ 0) (hC : C ≠ 0) (k : ℕ) :
    envelope q C (k+1) = channel q C k * (1-(q*C)⁻¹)*(1-C) := by
  have he : q*(q*C)⁻¹ = C⁻¹ := by field_simp
  unfold envelope channel
  rw [poch_succ,poch_succ]
  have h1 := poch_shift q (q*C)⁻¹ k
  rw [he] at h1
  have h2 := poch_shift q C k
  calc
    _ = ((1-(q*C)⁻¹*q^k)*poch q (q*C)⁻¹ k)*
      ((1-C*q^k)*poch q C k) := by ring
    _ = _ := by rw [← h1,← h2]; ring

#print axioms channel_envelope
#print axioms next_channel_envelope
#print axioms prev_channel_envelope
#print axioms envelope_succ
end JonesRec.QSeries.RacahNewton
