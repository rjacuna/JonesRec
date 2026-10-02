import JonesRec.QSeries.RacahNewtonGeneric
/-! Regular certificates for the two twisted Newton channel sums.
The finite source and its flux use reciprocal factorials at support transitions. -/
namespace JonesRec.QSeries.TwistedChannel
open RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

noncomputable def a0 (positive : Bool) (v N V : K) : K :=
  if positive then v*(N^2-V^2)*(v^2*V^2-1)*(v^4*N^2*V^2-1)
  else v^3*(N^2-V^2)*(v^4*N^2*V^2-1)
noncomputable def a1 (positive : Bool) (v N V : K) : K :=
  if positive then -(v^2-1)^2*
    (v^6*N^2*V^4-v^4*N^4*V^2+v^4*N^2*V^4-v^2*N^2*V^2+N^2-V^2)
  else -V^2*(v^2-1)^2*(-v^6*N^4*V^2+v^6*N^2*V^4+v^2*N^2-v^2*V^2+N^2)
noncomputable def a2 (positive : Bool) (v N V : K) : K :=
  if positive then -v*V^2*N^2*(v^2-1)^4 else -v*N^2*V^4*(v^2-1)^4
noncomputable def shiftWeight (positive : Bool) (v D : K) : K :=
  if positive then v^4*D^4 else -v^(-6 : ℤ)*D^(-6 : ℤ)
noncomputable def fluxCoefficient (positive : Bool) (v N V D : K) : K :=
  (if positive then -V*D^(-5 : ℤ)*(D^2-1) else v^6*V^5*D) *
    (D^2-v^2*N^2)*(v^2*N^2*D^2-1)

/-- Regular scalar identity has no moving support denominators. -/
theorem scalar (positive : Bool) (v N V D : K)
    (hv : v ≠ 0) (hV : V ≠ 0) (hD : D ≠ 0) (hd : v-v⁻¹ ≠ 0) :
    Q v (v*D^2) * (a0 positive v N V +
      a1 positive v N V*Q v (v*D*V)*Q v (D/V) +
      a2 positive v N V*Q v (v*D*V)*Q v (D/V)*Q v (v^2*D*V)*Q v (D/(v*V))) =
    shiftWeight positive v D*Q v (v*D*V)*fluxCoefficient positive v N V (v*D) -
      Q v (D/V)*fluxCoefficient positive v N V D := by
  have hv2 : v^2-1 ≠ 0 := by
    intro hz
    apply hd
    field_simp
    linear_combination hz
  cases positive <;>
    simp only [a0,a1,a2,shiftWeight,fluxCoefficient,Bool.false_eq_true,
      ↓reduceIte,zpow_neg,zpow_natCast,Q] <;>
    field_simp [hv,hV,hD,hd] <;> ring_nf <;> field_simp [hv2] <;> ring

noncomputable def weight (positive : Bool) (v : K) (j : ℕ) : K :=
  if positive then v^((2 : ℤ)*j*(j+1))
  else (-1)^j*v^(-((3 : ℤ)*j*(j+1)))
noncomputable def term (positive : Bool) (v : K) (k j : ℕ) : K :=
  weight positive v j * qfac v (j+k) * rf v ((j : ℤ)-k) * qn v (2*(j : ℤ)+1)
noncomputable def flux (positive : Bool) (v : K) (n k j : ℕ) : K :=
  weight positive v j * qfac v (j+k) * rf v ((j : ℤ)-k-1) *
    fluxCoefficient positive v (v^n) (v^k) (v^j)
noncomputable def source (positive : Bool) (v : K) (n k : ℕ) : K :=
  ∑ j ∈ Finset.range (n+1), term positive v k j

theorem rf_prev (v : K) [Ore.QGeneric v] (m : ℤ) :
    rf v (m-1) = qn v m*rf v m := by
  have h := rf_eq_mul_succ v (m-1) (fun hm => by
    have hn : 0 < m.toNat := by omega
    have hq := quantum_generic v m.toNat m.toNat (by omega) (by omega)
    rw [show (m.toNat : ℤ) = m by omega] at hq
    simpa only [sub_add_cancel] using hq)
  simpa only [sub_add_cancel] using h

theorem power_affine (v : K) (hv : v ≠ 0) (a b : ℤ) (j : ℕ) :
    v^(a*(j : ℤ)+b) = v^b*(v^j)^a := by
  rw [zpow_add₀ hv, mul_comm a, zpow_mul, zpow_natCast]
  ring

theorem weight_succ (positive : Bool) (v : K) (hv : v ≠ 0) (j : ℕ) :
    weight positive v (j+1) = weight positive v j*shiftWeight positive v (v^j) := by
  cases positive
  · simp only [weight,shiftWeight,Bool.false_eq_true,↓reduceIte,
      Nat.cast_add,Nat.cast_one,pow_succ]
    rw [show -((3 : ℤ)*(j+1)*(j+1+1)) = -((3 : ℤ)*j*(j+1))+(-6*j-6) by ring,
      zpow_add₀ hv]
    rw [show (-6 : ℤ)*j-6=(-6 : ℤ)*j+(-6) by ring, power_affine v hv]
    ring
  · simp only [weight,shiftWeight,↓reduceIte,Nat.cast_add,Nat.cast_one]
    rw [show (2 : ℤ)*(j+1)*(j+1+1) = (2 : ℤ)*j*(j+1)+(4*j+4) by ring,
      zpow_add₀ hv, power_affine v hv]
    norm_num only [zpow_ofNat]

/-- A k-shift is polynomial even at the moving factorial support boundary. -/
theorem term_k_succ (positive : Bool) (v : K) [Ore.QGeneric v] (k j : ℕ) :
    term positive v (k+1) j = term positive v k j *
      qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)-k) := by
  unfold term
  rw [show j+(k+1)=(j+k)+1 by omega,qfac_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (j : ℤ)-(k+1)=((j : ℤ)-k)-1 by omega,rf_prev]
  ring

theorem qn_sum_nat (v : K) (hv : v ≠ 0) (j k : ℕ) (r : ℤ) :
    qn v ((j : ℤ)+k+r) = Q v (v^r*v^j*v^k) := by
  rw [qn_eq_Q,zpow_add₀ hv,zpow_add₀ hv]
  simp only [zpow_natCast]
  congr 1
  ring

theorem qn_difference_nat (v : K) (hv : v ≠ 0) (j k : ℕ) (r : ℤ) :
    qn v ((j : ℤ)-k+r) = Q v (v^r*(v^j)/(v^k)) := by
  rw [qn_eq_Q,zpow_add₀ hv,zpow_sub₀ hv]
  simp only [zpow_natCast]
  congr 1
  ring

theorem qn_double_nat (v : K) (hv : v ≠ 0) (j : ℕ) :
    qn v (2*(j : ℤ)+1) = Q v (v*(v^j)^2) := by
  rw [show (2 : ℤ)*j+1=(j : ℤ)+j+1 by ring,qn_sum_nat v hv]
  norm_num only [zpow_one]
  congr 1
  ring

theorem scalar_indices (positive : Bool) (v : K) [Ore.QGeneric v] (n k j : ℕ) :
    qn v (2*(j : ℤ)+1) * (a0 positive v (v^n) (v^k) +
      a1 positive v (v^n) (v^k)*qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)-k) +
      a2 positive v (v^n) (v^k)*qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)-k)*
        qn v ((j : ℤ)+k+2)*qn v ((j : ℤ)-k-1)) =
    shiftWeight positive v (v^j)*qn v ((j : ℤ)+k+1)*
        fluxCoefficient positive v (v^n) (v^k) (v^(j+1)) -
      qn v ((j : ℤ)-k)*fluxCoefficient positive v (v^n) (v^k) (v^j) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v-v⁻¹ ≠ 0 := by
    intro hz
    have hh := quantum_generic v 1 1 (by omega) (by omega)
    simp [qn,hz] at hh
  have hp1 := qn_sum_nat v hv j k 1
  have hp2 := qn_sum_nat v hv j k 2
  change qn v ((j : ℤ)+k+2) = Q v (v^((2 : ℕ) : ℤ)*v^j*v^k) at hp2
  rw [zpow_natCast] at hp2
  have hm0 := qn_difference_nat v hv j k 0
  norm_num at hp1 hp2 hm0
  have hm1 : qn v ((j : ℤ)-k-1) = Q v ((v^j)/(v*v^k)) := by
    rw [show (j : ℤ)-k-1=(j : ℤ)-k+(-1) by ring,qn_difference_nat v hv]
    simp only [zpow_neg_one]
    congr 1
    field_simp
  have hpow : v^(j+1)=v*v^j := by rw [pow_succ]; ring
  rw [qn_double_nat v hv,hp1,hp2,hm0,hm1,hpow]
  have h := scalar positive v (v^n) (v^k) (v^j) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd
  convert h using 1 <;> norm_num

/-- Pointwise telescoping includes all moving support transitions. -/
theorem pointwise (positive : Bool) (v : K) [Ore.QGeneric v] (n k j : ℕ) :
    a0 positive v (v^n) (v^k)*term positive v k j +
      a1 positive v (v^n) (v^k)*term positive v (k+1) j +
      a2 positive v (v^n) (v^k)*term positive v (k+2) j =
        flux positive v n k (j+1)-flux positive v n k j := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hs := scalar_indices positive v n k j
  rw [show k+2=(k+1)+1 by omega,term_k_succ positive v (k+1) j]
  simp only [term_k_succ positive v k j]
  unfold term flux
  rw [weight_succ positive v hv]
  rw [show j+1+k=(j+k)+1 by omega,qfac_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (j : ℤ)+1-k-1=(j : ℤ)-k by ring,
    show (j : ℤ)-k-1=((j : ℤ)-k)-1 by ring,rf_prev]
  rw [show (j : ℤ)+(k+1)+1=(j : ℤ)+k+2 by ring,
    show (j : ℤ)-(k+1)=(j : ℤ)-k-1 by ring]
  linear_combination (weight positive v j*qfac v (j+k)*rf v ((j : ℤ)-k))*hs

theorem term_support (positive : Bool) (v : K) (k j : ℕ) (hj : j < k) :
    term positive v k j = 0 := by
  unfold term
  rw [rf_of_neg v (by omega),mul_zero,zero_mul]

theorem term_factorial (positive : Bool) (v : K) (k j : ℕ) (hj : k ≤ j) :
    term positive v k j =
      weight positive v j*qn v (2*(j : ℤ)+1)*qfac v (j+k)/qfac v (j-k) := by
  unfold term
  rw [rf_of_nonneg v (by omega),show ((j : ℤ)-k).toNat=j-k by omega]
  simp only [div_eq_mul_inv]
  ring

theorem flux_zero (positive : Bool) (v : K) (n k : ℕ) :
    flux positive v n k 0 = 0 := by
  unfold flux
  rw [rf_of_neg v (by omega),mul_zero,zero_mul]

theorem flux_top (positive : Bool) (v : K) (n k : ℕ) :
    flux positive v n k (n+1) = 0 := by
  unfold flux fluxCoefficient
  rw [pow_succ]
  cases positive <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

/-- Independently derived all-index channel source law, with both endpoints. -/
theorem recurrence (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    a0 positive v (v^n) (v^k)*source positive v n k +
      a1 positive v (v^n) (v^k)*source positive v n (k+1) +
      a2 positive v (v^n) (v^k)*source positive v n (k+2) = 0 := by
  calc
    _ = ∑ j ∈ Finset.range (n+1),
        (a0 positive v (v^n) (v^k)*term positive v k j +
          a1 positive v (v^n) (v^k)*term positive v (k+1) j +
          a2 positive v (v^n) (v^k)*term positive v (k+2) j) := by
      simp only [source,Finset.sum_add_distrib,Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (n+1),
        (flux positive v n k (j+1)-flux positive v n k j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact pointwise positive v n k j
    _ = flux positive v n k (n+1)-flux positive v n k 0 := by
      have ht := Finset.sum_range_sub' (fun j => -flux positive v n k j) (n+1)
      simpa only [neg_sub_neg] using ht
    _ = 0 := by rw [flux_top,flux_zero,sub_self]

theorem source_support (positive : Bool) (v : K) (n k : ℕ) (hn : n < k) :
    source positive v n k = 0 := by
  unfold source
  apply Finset.sum_eq_zero
  intro j hj
  have hjn : j ≤ n := by simp only [Finset.mem_range] at hj; omega
  exact term_support positive v k j (by omega)

/-- The outer transition is supplied by the actual upper summand. -/
theorem source_n_succ (positive : Bool) (v : K) (n k : ℕ) :
    source positive v (n+1) k = source positive v n k + term positive v k (n+1) := by
  exact Finset.sum_range_succ _ _

theorem a2_ne (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    a2 positive v (v^n) (v^k) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hV : v^k ≠ 0 := pow_ne_zero _ hv
  have hd : v^2-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one 2 (by omega))
  cases positive <;> simp only [a2,Bool.false_eq_true,↓reduceIte]
  all_goals
    apply_rules [mul_ne_zero,pow_ne_zero,neg_ne_zero.mpr]

#print axioms recurrence
#print axioms a2_ne
#print axioms scalar
#print axioms pointwise
end JonesRec.QSeries.TwistedChannel
