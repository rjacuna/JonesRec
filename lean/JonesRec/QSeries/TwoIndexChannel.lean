import JonesRec.QSeries.TwistedChannel
/-! Regular two-incident-index channel certificates for twists −1 and 2.
`positive = false` selects −1; `true` selects 2. The finite source and flux
use reciprocal factorials at both moving support boundaries. -/
namespace JonesRec.QSeries.TwoIndexChannel
open RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

noncomputable def a0 (positive : Bool) (v N V W : K) : K :=
  if positive then v*(N^2-V^2)*(v^4*N^2*V^2-1)*(v^2*V^2*W^2-1)
  else v^3*(N^2-V^2)*(v^2*V^2-1)*(v^4*N^2*V^2-1)*(v^2*V^2*W^2-1)
noncomputable def a1 (positive : Bool) (v N V W : K) : K :=
  if positive then -(v^2-1)^2*
    (-N^4*V^2*W^2*v^4+N^2*V^4*W^2*v^6+N^2*V^4*W^2*v^4-N^2*V^2*v^2+N^2*W^2-V^2*W^2)
  else -V^2*(v^2-1)^2*
    (-N^4*V^2*v^6+N^2*V^4*W^2*v^8+N^2*V^4*v^6-N^2*V^2*W^2*v^4-N^2*V^2*v^4+N^2*v^2+N^2-V^2*v^2)
noncomputable def a2 (positive : Bool) (v N V W : K) : K :=
  if positive then -v*N^2*V^2*W^2*(v^2-1)^4 else -v*N^2*V^4*(v^2-1)^4
noncomputable def shiftWeight (positive : Bool) (v D : K) : K :=
  if positive then v^4*D^4 else -v^(-2 : ℤ)*D^(-2 : ℤ)
noncomputable def fluxCoefficient (positive : Bool) (v N V W D : K) : K :=
  (if positive then -V*W*D^(-4 : ℤ)*(v-v⁻¹)
   else v^6*V^5*W*D^(-2 : ℤ)*(v-v⁻¹)*(D^2-1)) *
    (D^2-v^2*N^2)*(v^2*N^2*D^2-1)

/-- Regular scalar identity has no moving support denominators. -/
theorem scalar (positive : Bool) (v N V W D : K)
    (hv : v ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0) (hD : D ≠ 0) (hd : v-v⁻¹ ≠ 0) :
    Q v (v*D^2) * (a0 positive v N V W +
      a1 positive v N V W*Q v (v*D*V)*Q v (D/V) +
      a2 positive v N V W*Q v (v*D*V)*Q v (D/V)*Q v (v^2*D*V)*Q v (D/(v*V))) =
    shiftWeight positive v D*Q v (v*D*V)*Q v (v*D*W)*fluxCoefficient positive v N V W (v*D) -
      Q v (D/V)*Q v (D/W)*fluxCoefficient positive v N V W D := by
  have hv2 : v^2-1 ≠ 0 := by
    intro hz
    apply hd
    field_simp
    linear_combination hz
  cases positive <;>
    simp only [a0,a1,a2,shiftWeight,fluxCoefficient,Bool.false_eq_true,
      ↓reduceIte,zpow_neg,zpow_natCast,Q] <;>
    field_simp [hv,hV,hW,hD,hd] <;> ring_nf <;> field_simp [hv2] <;> ring

noncomputable def weight (positive : Bool) (v : K) (j : ℕ) : K :=
  if positive then v^((2 : ℤ)*j*(j+1))
  else (-1)^j*v^(-((1 : ℤ)*j*(j+1)))
noncomputable def term (positive : Bool) (v : K) (k l j : ℕ) : K :=
  weight positive v j * qfac v (j+k) * qfac v (j+l) * rf v ((j : ℤ)-k) * rf v ((j : ℤ)-l) * qn v (2*(j : ℤ)+1)
noncomputable def flux (positive : Bool) (v : K) (n k l j : ℕ) : K :=
  weight positive v j * qfac v (j+k) * qfac v (j+l) * rf v ((j : ℤ)-k-1) * rf v ((j : ℤ)-l-1) *
    fluxCoefficient positive v (v^n) (v^k) (v^l) (v^j)
noncomputable def source (positive : Bool) (v : K) (n k l : ℕ) : K :=
  ∑ j ∈ Finset.range (n+1), term positive v k l j

open TwistedChannel (rf_prev power_affine qn_sum_nat qn_difference_nat qn_double_nat)

theorem weight_succ (positive : Bool) (v : K) (hv : v ≠ 0) (j : ℕ) :
    weight positive v (j+1) = weight positive v j*shiftWeight positive v (v^j) := by
  cases positive
  · simp only [weight,shiftWeight,Bool.false_eq_true,↓reduceIte,
      Nat.cast_add,Nat.cast_one,pow_succ]
    rw [show -((1 : ℤ)*(j+1)*(j+1+1)) = -((1 : ℤ)*j*(j+1))+(-2*j-2) by ring,
      zpow_add₀ hv]
    rw [show (-2 : ℤ)*j-2=(-2 : ℤ)*j+(-2) by ring, power_affine v hv]
    ring
  · simp only [weight,shiftWeight,↓reduceIte,Nat.cast_add,Nat.cast_one]
    rw [show (2 : ℤ)*(j+1)*(j+1+1) = (2 : ℤ)*j*(j+1)+(4*j+4) by ring,
      zpow_add₀ hv, power_affine v hv]
    norm_num only [zpow_ofNat]

/-- A k-shift is polynomial even at the moving factorial support boundary. -/
theorem term_k_succ (positive : Bool) (v : K) [Ore.QGeneric v] (k l j : ℕ) :
    term positive v (k+1) l j = term positive v k l j *
      qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)-k) := by
  unfold term
  rw [show j+(k+1)=(j+k)+1 by omega,qfac_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (j : ℤ)-(k+1)=((j : ℤ)-k)-1 by omega,rf_prev]
  ring

theorem scalar_indices (positive : Bool) (v : K) [Ore.QGeneric v] (n k l j : ℕ) :
    qn v (2*(j : ℤ)+1) * (a0 positive v (v^n) (v^k) (v^l) +
      a1 positive v (v^n) (v^k) (v^l)*qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)-k) +
      a2 positive v (v^n) (v^k) (v^l)*qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)-k)*
        qn v ((j : ℤ)+k+2)*qn v ((j : ℤ)-k-1)) =
    shiftWeight positive v (v^j)*qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)+l+1)*
        fluxCoefficient positive v (v^n) (v^k) (v^l) (v^(j+1)) -
      qn v ((j : ℤ)-k)*qn v ((j : ℤ)-l)*fluxCoefficient positive v (v^n) (v^k) (v^l) (v^j) := by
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
  have hlp := qn_sum_nat v hv j l 1
  have hlm := qn_difference_nat v hv j l 0
  norm_num at hlp hlm
  rw [qn_double_nat v hv,hp1,hp2,hm0,hm1,hpow,hlp,hlm]
  have h := scalar positive v (v^n) (v^k) (v^l) (v^j) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd
  exact h

/-- Pointwise telescoping includes all moving support transitions. -/
theorem pointwise (positive : Bool) (v : K) [Ore.QGeneric v] (n k l j : ℕ) :
    a0 positive v (v^n) (v^k) (v^l)*term positive v k l j +
      a1 positive v (v^n) (v^k) (v^l)*term positive v (k+1) l j +
      a2 positive v (v^n) (v^k) (v^l)*term positive v (k+2) l j =
        flux positive v n k l (j+1)-flux positive v n k l j := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hs := scalar_indices positive v n k l j
  rw [show k+2=(k+1)+1 by omega,term_k_succ positive v (k+1) l j]
  simp only [term_k_succ positive v k l j]
  unfold term flux
  rw [weight_succ positive v hv]
  rw [show j+1+k=(j+k)+1 by omega,qfac_succ,
    show j+1+l=(j+l)+1 by omega,qfac_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (j : ℤ)+1-k-1=(j : ℤ)-k by ring,
    show (j : ℤ)+1-l-1=(j : ℤ)-l by ring,
    rf_prev v ((j : ℤ)-k),rf_prev v ((j : ℤ)-l)]
  rw [show (j : ℤ)+(k+1)+1=(j : ℤ)+k+2 by ring,
    show (j : ℤ)-(k+1)=(j : ℤ)-k-1 by ring]
  linear_combination (weight positive v j*qfac v (j+k)*qfac v (j+l)*rf v ((j : ℤ)-k)*rf v ((j : ℤ)-l))*hs

theorem term_support (positive : Bool) (v : K) (k l j : ℕ) (hj : j < k) :
    term positive v k l j = 0 := by
  unfold term
  rw [rf_of_neg v (by omega)]; ring

theorem flux_zero (positive : Bool) (v : K) (n k l : ℕ) :
    flux positive v n k l 0 = 0 := by
  unfold flux
  rw [rf_of_neg v (by omega)]; ring

theorem flux_top (positive : Bool) (v : K) (n k l : ℕ) :
    flux positive v n k l (n+1) = 0 := by
  unfold flux fluxCoefficient
  rw [pow_succ]
  cases positive <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

/-- Independently derived all-index channel source law, with both endpoints. -/
theorem recurrence (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    a0 positive v (v^n) (v^k) (v^l)*source positive v n k l +
      a1 positive v (v^n) (v^k) (v^l)*source positive v n (k+1) l +
      a2 positive v (v^n) (v^k) (v^l)*source positive v n (k+2) l = 0 := by
  calc
    _ = ∑ j ∈ Finset.range (n+1),
        (a0 positive v (v^n) (v^k) (v^l)*term positive v k l j +
          a1 positive v (v^n) (v^k) (v^l)*term positive v (k+1) l j +
          a2 positive v (v^n) (v^k) (v^l)*term positive v (k+2) l j) := by
      simp only [source,Finset.sum_add_distrib,Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (n+1),
        (flux positive v n k l (j+1)-flux positive v n k l j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact pointwise positive v n k l j
    _ = flux positive v n k l (n+1)-flux positive v n k l 0 := by
      have ht := Finset.sum_range_sub' (fun j => -flux positive v n k l j) (n+1)
      simpa only [neg_sub_neg] using ht
    _ = 0 := by rw [flux_top,flux_zero,sub_self]

theorem source_support (positive : Bool) (v : K) (n k l : ℕ) (hn : n < k) :
    source positive v n k l = 0 := by
  unfold source
  apply Finset.sum_eq_zero
  intro j hj
  have hjn : j ≤ n := by simp only [Finset.mem_range] at hj; omega
  exact term_support positive v k l j (by omega)

/-- The outer transition is supplied by the actual upper summand. -/
theorem source_n_succ (positive : Bool) (v : K) (n k l : ℕ) :
    source positive v (n+1) k l = source positive v n k l + term positive v k l (n+1) := by
  exact Finset.sum_range_succ _ _

theorem a2_ne (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    a2 positive v (v^n) (v^k) (v^l) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hV : v^k ≠ 0 := pow_ne_zero _ hv
  have hW : v^l ≠ 0 := pow_ne_zero _ hv
  have hd : v^2-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one 2 (by omega))
  cases positive <;> simp only [a2,Bool.false_eq_true,↓reduceIte]
  all_goals
    apply_rules [mul_ne_zero,pow_ne_zero,neg_ne_zero.mpr]


theorem term_symm (positive : Bool) (v : K) (k l j : ℕ) :
    term positive v k l j = term positive v l k j := by
  unfold term
  ring

theorem source_symm (positive : Bool) (v : K) (n k l : ℕ) :
    source positive v n k l = source positive v n l k := by
  apply Finset.sum_congr rfl
  intro j _
  exact term_symm positive v k l j

theorem term_support_right (positive : Bool) (v : K) (k l j : ℕ) (hj : j < l) :
    term positive v k l j = 0 := by
  rw [term_symm]
  exact term_support positive v l k j hj

theorem source_support_right (positive : Bool) (v : K) (n k l : ℕ) (hn : n < l) :
    source positive v n k l = 0 := by
  rw [source_symm]
  exact source_support positive v n l k hn

/-- Swapping the two actual incident indices gives the second channel law. -/
theorem recurrence_right (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    a0 positive v (v^n) (v^l) (v^k)*source positive v n k l +
      a1 positive v (v^n) (v^l) (v^k)*source positive v n k (l+1) +
      a2 positive v (v^n) (v^l) (v^k)*source positive v n k (l+2) = 0 := by
  simpa only [source_symm positive v n k] using recurrence positive v n l k

/-- The zero-extended presentation agrees with the factorial quotient throughout
its nonempty support. -/
theorem term_factorial (positive : Bool) (v : K) (k l j : ℕ)
    (hk : k ≤ j) (hl : l ≤ j) :
    term positive v k l j = weight positive v j*qn v (2*(j : ℤ)+1)*
      qfac v (j+k)*qfac v (j+l)/(qfac v (j-k)*qfac v (j-l)) := by
  unfold term
  rw [rf_of_nonneg v (show 0 ≤ (j : ℤ)-k by omega),
    rf_of_nonneg v (show 0 ≤ (j : ℤ)-l by omega)]
  rw [show ((j : ℤ)-k).toNat=j-k by omega,
    show ((j : ℤ)-l).toNat=j-l by omega]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end JonesRec.QSeries.TwoIndexChannel
