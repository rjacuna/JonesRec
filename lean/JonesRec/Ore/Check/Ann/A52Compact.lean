import JonesRec.Ore.Check.Ann.A52Data

/-! Assembly of the fixed Ahat for the compact 5_2 source.
This module must not be presented as the plat Jones theorem until the
separate compact-to-plat source identification is proved. -/
namespace JonesRec.Ore.Check.A52Compact
open TwistKernel A52Data TwistInner
variable {K : Type*} [Field K] [CharZero K] (q : K)

private theorem pow_left (n s : ℕ) : q^(n+s) = q^s*q^n := by
  rw [Nat.add_comm,pow_add]

private theorem regular (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n s : ℕ) (hs : 0 < s) :
    1-q^s*q^n ≠ 0 := by
  rw [← pow_add]
  exact sub_ne_zero.mpr (Ne.symm (hn (s+n) (by omega)))

private theorem regular2 (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n k s : ℕ) (hs : 0 < s) :
    1-q^s*q^n*q^k ≠ 0 := by
  rw [← pow_add,← pow_add]
  exact sub_ne_zero.mpr (Ne.symm (hn (s+n+k) (by omega)))

private theorem relatives (hq : q ≠ 0) (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n k : ℕ) :
    kernel q n k = r0 q (q^n) (q^k)*kernel q (n+4) k ∧
    kernel q (n+1) k = r1 q (q^n) (q^k)*kernel q (n+4) k ∧
    kernel q (n+2) k = r2 q (q^n) (q^k)*kernel q (n+4) k ∧
    kernel q (n+3) k = r3 q (q^n) (q^k)*kernel q (n+4) k := by
  have h3 := color_backward q hq hn (n+3) k
  rw [show n+3+1 = n+4 by omega,pow_left q n 3] at h3
  have h2 := color_backward q hq hn (n+2) k
  rw [show n+2+1 = n+3 by omega,pow_left q n 2,h3] at h2
  have h1 := color_backward q hq hn (n+1) k
  rw [show n+1+1 = n+2 by omega,pow_left q n 1,pow_one,h2] at h1
  have h0 := color_backward q hq hn n k
  rw [h1] at h0
  exact ⟨by simpa [r0,r1,r2,r3,mul_assoc] using h0,
    by simpa [r1,r2,r3,mul_assoc] using h1,
    by simpa [r2,r3,mul_assoc] using h2,
    by simpa [r3] using h3⟩

private theorem state (hq : q ≠ 0) (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (k : ℕ) :
    inner q (k+2) = beta q (q^k)*inner q k + alpha q (q^k)*inner q (k+1) := by
  have h := inner_recurrence q hq hn k
  have e2 : q^(k+2) = q^2*q^k := pow_left q k 2
  have e4 : q^(2*k+4) = q^4*(q^k)^2 := by
    rw [← pow_mul,← pow_add]; congr 1; omega
  rw [e2,e4] at h
  unfold alpha beta
  linear_combination h

def flux (n k : ℕ) : K := kernel q (n+4) k *
  (b0 q (q^n) (q^k)*inner q k+b1 q (q^n) (q^k)*inner q (k+1))

/-- The local identity holds at every index, including zero summands. -/
theorem local_identity (hq : q ≠ 0) (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n k : ℕ) :
    a0 q (q^n) (q^k)*kernel q n k*inner q k +
    a1 q (q^n) (q^k)*kernel q (n+1) k*inner q k +
    a2 q (q^n) (q^k)*kernel q (n+2) k*inner q k +
    a3 q (q^n) (q^k)*kernel q (n+3) k*inner q k +
    a4 q (q^n) (q^k)*kernel q (n+4) k*inner q k =
      flux q n (k+1)-flux q n k := by
  have hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*q^n ≠ 0 := by
    intro s hs _; exact regular q hn n s (by omega)
  have hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*q^n*q^k ≠ 0 := by
    intro s hs _; exact regular2 q hn n k s (by omega)
  have h0 := coordinate0 q (q^n) (q^k) hq (pow_ne_zero n hq) (pow_ne_zero k hq) hu hv
  have h1 := coordinate1 q (q^n) (q^k) hq (pow_ne_zero n hq) (pow_ne_zero k hq) hu hv
  obtain ⟨r0h,r1h,r2h,r3h⟩ := relatives q hq hn n k
  have hk := step q hq (n+4) k
  rw [pow_left q n 4] at hk
  have es : q^(k+1) = q*q^k := by rw [pow_succ]; ring
  unfold flux
  rw [r0h,r1h,r2h,r3h,hk,es,state q hq hn k]
  unfold rho at h0 h1
  simp only [r4] at h0
  linear_combination kernel q (n+4) k*inner q k*h0 -
    kernel q (n+4) k*inner q (k+1)*h1

 theorem flux_top (n : ℕ) : flux q n (n+5) = 0 := by
  unfold flux
  rw [support q (n+4) (n+5) (by omega),zero_mul]

 theorem flux_bottom (hq : q ≠ 0) (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n : ℕ) :
    flux q n 0 = 0 := by
  have hv : ∀ s : ℕ, 2 ≤ s → s ≤ 5 → 1-q^s*q^n ≠ 0 := by
    intro s hs _; exact regular q hn n s (by omega)
  have h := bottom q (q^n) hq (pow_ne_zero n hq) hv
  have s0 : inner q 0 = 1 := by simp [TwistInner.inner,TwistInner.term]
  have s1 : inner q 1 = 1+q^2 := by
    simp [TwistInner.inner,TwistInner.term,Finset.sum_range_succ,JonesRec.Recon.CoeffP.gb]
  simpa [flux,s0,s1] using h

/-- Fixed Ahat annihilates the compact source at every index. Identification
with the actual plat Jones polynomial is deliberately a separate theorem. -/
theorem annihilates_compact (hq : q ≠ 0) (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n : ℕ) :
    a0 q (q^n) 1*source q n + a1 q (q^n) 1*source q (n+1) +
    a2 q (q^n) 1*source q (n+2) + a3 q (q^n) 1*source q (n+3) +
    a4 q (q^n) 1*source q (n+4) = 0 := by
  calc
    _ = ∑ k ∈ Finset.range (n+5),
      (a0 q (q^n) (q^k)*kernel q n k*inner q k +
      a1 q (q^n) (q^k)*kernel q (n+1) k*inner q k +
      a2 q (q^n) (q^k)*kernel q (n+2) k*inner q k +
      a3 q (q^n) (q^k)*kernel q (n+3) k*inner q k +
      a4 q (q^n) (q^k)*kernel q (n+4) k*inner q k) := by
      have e0 (V : K) : a0 q (q^n) V = a0 q (q^n) 1 := rfl
      have e1 (V : K) : a1 q (q^n) V = a1 q (q^n) 1 := rfl
      have e2 (V : K) : a2 q (q^n) V = a2 q (q^n) 1 := rfl
      have e3 (V : K) : a3 q (q^n) V = a3 q (q^n) 1 := rfl
      have e4 (V : K) : a4 q (q^n) V = a4 q (q^n) 1 := rfl
      simp_rw [e0,e1,e2,e3,e4]
      simp only [source_extend q n (n+5) (by omega),
        source_extend q (n+1) (n+5) (by omega),
        source_extend q (n+2) (n+5) (by omega),
        source_extend q (n+3) (n+5) (by omega),
        source_extend q (n+4) (n+5) (by omega),
        Finset.sum_add_distrib, ← Finset.mul_sum,mul_assoc]
    _ = flux q n (n+5)-flux q n 0 := by
      simp_rw [local_identity q hq hn]
      exact Finset.sum_range_sub _ _
    _ = 0 := by rw [flux_top,flux_bottom q hq hn,sub_self]

#print axioms annihilates_compact
end JonesRec.Ore.Check.A52Compact
