import JonesRec.QSeries.RacahNewtonTerm
import JonesRec.Ore.Germ
/-! Finite telescoping for the proposed q-Racah Newton expansion.
The source is the explicit product sum, not an assumed annihilated sequence. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
open scoped Classical
set_option maxHeartbeats 1000000

noncomputable def series (q C E N : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1), term q C E N k

/-- Product support includes every k past the channel bound. -/
theorem channel_support (q : K) (hq : q ≠ 0) (e k : ℕ) (hek : e < k) :
    channel q (q^e) k = 0 := by
  have hz : poch q (q^e)⁻¹ k = 0 := by
    unfold poch
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hek)
    rw [inv_mul_cancel₀ (pow_ne_zero _ hq),sub_self]
  unfold channel
  rw [hz,zero_mul]

/-- The upper certificate vanishes from the original finite support. -/
theorem flux_top (q C N : K) (hq : q ≠ 0) (n e : ℕ) (he : e ≤ n) :
    flux q C (q^e) N (n+1) = 0 := by
  simp only [flux,channel_support q hq e (n+1) (by omega),mul_zero,zero_div]

private theorem telescope (f : ℕ → K) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k+1)-f k)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- All-index finite-sum recurrence, including the exact upper and lower flux. -/
theorem series_recurrence (q C N : K)
    (hq : q ≠ 0) (hC : C ≠ 0) (hN : N ≠ 0)
    (hCC : 1-q*C^2 ≠ 0) (hCp : 1+q*C ≠ 0) (hCm : 1-q*C ≠ 0)
    (hC1 : C-1 ≠ 0) (hCplus : 1+C ≠ 0)
    (hqm : q*C-1 ≠ 0) (hm : 1-C ≠ 0)
    (n e : ℕ) (he : e ≤ n) (hd : ∀ j ≤ n, denominator q N j ≠ 0) :
    rise q C N * series q (q*C) (q^e) N n +
      fall q C N * series q (C/q) (q^e) N n =
    (rise q C N + fall q C N + eigen q (q^e)) * series q C (q^e) N n := by
  have ht : (∑ k ∈ Finset.range (n+1),
      (rise q C N * term q (q*C) (q^e) N k +
        fall q C N * term q (C/q) (q^e) N k -
        (rise q C N + fall q C N + eigen q (q^e)) * term q C (q^e) N k)) = 0 := by
    calc
      _ = ∑ k ∈ Finset.range (n+1),
          (flux q C (q^e) N (k+1)-flux q C (q^e) N k) := by
        apply Finset.sum_congr rfl
        intro k hk
        apply term_certificate q C (q^e) N hq hC (pow_ne_zero _ hq) hN
          hCC hCp hCm hC1 hCplus hqm hm k
        intro j hj
        exact hd j (by have := Finset.mem_range.mp hk; omega)
      _ = 0 := by rw [telescope,flux_top q C N hq n e he,flux_zero,sub_self]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at ht
  exact sub_eq_zero.mp ht

/-- Every denominator used by the finite source is regular for generic q. -/
theorem denominator_ne (q : K) [Ore.QGeneric q] (n k : ℕ) (hk : k ≤ n) :
    denominator q (q^n) k ≠ 0 := by
  have hq := Ore.QGeneric.ne_zero (q := q)
  have h0 : poch q q k ≠ 0 := by
    unfold poch
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [show q*q^j=q^(j+1) by rw [pow_succ]; ring]
    exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (j+1) (by omega)))
  have h1 : poch q (q^n)⁻¹ k ≠ 0 := by
    unfold poch
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj hz
    have hn := pow_ne_zero n hq
    have he : q^n=q^j := by
      field_simp at hz
      linear_combination hz
    have hh := Ore.qpow_injective q he
    have := Finset.mem_range.mp hj
    omega
  have h2 : poch q (q^2*q^n) k ≠ 0 := by
    unfold poch
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [show (q^2*q^n)*q^j=q^(n+j+2) by
      rw [← pow_add,← pow_add]; congr 1; omega]
    exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (n+j+2) (by omega)))
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) h1) h2

private theorem one_add_pow_ne (q : K) [Ore.QGeneric q] (r : ℕ) (hr : 0 < r) :
    1+q^r ≠ 0 := by
  intro hz
  have he : q^r = -1 := by linear_combination hz
  have hh : q^(r+r)=1 := by rw [pow_add,he]; ring
  exact Ore.QGeneric.pow_ne_one (r+r) (by omega) hh

/-- Recurrence at every positive channel for a generic q, with all
regularity obligations discharged from the explicit finite product source. -/
theorem channel_recurrence (q : K) [Ore.QGeneric q] (n c e : ℕ)
    (hc : 0 < c) (he : e ≤ n) :
    rise q (q^c) (q^n) * series q (q^(c+1)) (q^e) (q^n) n +
      fall q (q^c) (q^n) * series q (q^(c-1)) (q^e) (q^n) n =
    (rise q (q^c) (q^n) + fall q (q^c) (q^n) + eigen q (q^e)) *
      series q (q^c) (q^e) (q^n) n := by
  have hq := Ore.QGeneric.ne_zero (q := q)
  have hC1 : q^c-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one c (by omega))
  have hm : 1-q^c ≠ 0 := sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one c (by omega)))
  have hCm : 1-q*q^c ≠ 0 := by
    rw [← pow_succ']
    exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (c+1) (by omega)))
  have hqm : q*q^c-1 ≠ 0 := by
    rw [← pow_succ']
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (c+1) (by omega))
  have hCC : 1-q*(q^c)^2 ≠ 0 := by
    rw [← pow_mul,← pow_succ']
    exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (c*2+1) (by omega)))
  have hCp : 1+q*q^c ≠ 0 := by
    rw [← pow_succ']
    exact one_add_pow_ne q (c+1) (by omega)
  have hp : q^c/q=q^(c-1) := by
    have hc' : c=(c-1)+1 := by omega
    conv_lhs => rw [hc',pow_succ]
    field_simp
  have h := series_recurrence q (q^c) (q^n) hq (pow_ne_zero _ hq) (pow_ne_zero _ hq)
    hCC hCp hCm hC1 (one_add_pow_ne q c hc) hqm hm n e he
    (fun j hj => denominator_ne q n j hj)
  simpa only [← pow_succ',hp] using h

@[simp] theorem term_at_zero (q C E N : K) : term q C E N 0 = 1 := by
  simp [term,amplitude,denominator,channel]

/-- The expansion's channel-zero row is identically one, for every color. -/
theorem series_at_one (q E N : K) (hq : q ≠ 0) (n : ℕ) :
    series q 1 E N n = 1 := by
  unfold series
  rw [Finset.sum_eq_single 0]
  · exact term_at_zero q 1 E N
  · intro k hk hk0
    have hz := channel_support q hq 0 k (by omega)
    simp only [pow_zero] at hz
    simp only [term,hz,mul_zero]
  · simp

/-- The first positive channel has just the k=0 and k=1 contributions. -/
theorem series_at_q (q E N : K) (hq : q ≠ 0) (n : ℕ) (hn : 0 < n) :
    series q q E N n = 1+term q q E N 1 := by
  have hs : (∑ k ∈ Finset.range 2, term q q E N k) = series q q E N n := by
    unfold series
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k hk hsmall
    have hbig : 1 < k := by simp only [Finset.mem_range] at hsmall; omega
    have hz := channel_support q hq 1 k hbig
    simp only [pow_one] at hz
    simp only [term,hz,mul_zero]
  rw [← hs]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,term_at_zero,zero_add]

private theorem first_row_scalar (q E N : K)
    (hq : q ≠ 0) (hE : E ≠ 0) (hN : N ≠ 0)
    (hqm : 1-q ≠ 0) (hqp : 1+q ≠ 0)
    (hNm : N-1 ≠ 0) (hNq : 1-q^2*N ≠ 0) :
    rise q 1 N * term q q E N 1 = eigen q E := by
  simp only [term,amplitude,channel,denominator,rise,eigen,
    poch,Finset.prod_range_succ,Finset.prod_range_zero,pow_zero,pow_one,mul_one,one_mul]
  field_simp
  ring

/-- The singular channel-zero recurrence follows by evaluating two terms,
with no division by the zero weight 1-C. -/
theorem channel_initial (q : K) [Ore.QGeneric q] (n e : ℕ) (hn : 0 < n) :
    rise q 1 (q^n) * series q q (q^e) (q^n) n =
      (rise q 1 (q^n)+eigen q (q^e)) * series q 1 (q^e) (q^n) n := by
  have hq := Ore.QGeneric.ne_zero (q := q)
  have hqm : 1-q ≠ 0 := by
    simpa only [pow_one] using
      sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one 1 (by omega)))
  have hNm : q^n-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one n (by omega))
  have hNq : 1-q^2*q^n ≠ 0 := by
    rw [← pow_add]
    exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (2+n) (by omega)))
  have hs := first_row_scalar q (q^e) (q^n) hq (pow_ne_zero _ hq) (pow_ne_zero _ hq)
    hqm (by simpa only [pow_one] using one_add_pow_ne q 1 (by omega)) hNm hNq
  rw [series_at_one q (q^e) (q^n) hq n,series_at_q q (q^e) (q^n) hq n hn]
  linear_combination hs

#print axioms channel_support
#print axioms flux_top
#print axioms series_recurrence
#print axioms denominator_ne
#print axioms channel_recurrence
#print axioms series_at_one
#print axioms channel_initial
end JonesRec.QSeries.RacahNewton
