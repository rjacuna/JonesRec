import JonesRec.QSeries.TwoIndexChannel
/-! Direct first-order boundary telescopes identify the two-dimensional source
chart without relying on rational compatibility calculations. -/
namespace JonesRec.QSeries.TwoIndexChannel
open RacahNewton
open TwistedChannel (rf_prev qn_sum_nat qn_difference_nat qn_double_nat)
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
noncomputable def b0 (positive : Bool) (v V W : K) : K :=
  if positive then v*(v^2*V^2*W^2-1)
  else v*(v^2*V^2-1)*(v^2*V^2*W^2-1)
noncomputable def b1 (positive : Bool) (v V W : K) : K :=
  if positive then W^2*(v^2-1)^2 else V^2*(v^2-1)^2
noncomputable def firstCoefficient (positive : Bool) (v V W D : K) : K :=
  if positive then W/V*D^(-2 : ℤ)*(v-v⁻¹)
  else -v^4*V^3*W*(D^2-1)*(v-v⁻¹)
noncomputable def firstFlux (positive : Bool) (v : K) (k l j : ℕ) : K :=
  weight positive v j*qfac v (j+k)*qfac v (j+l)*
    rf v ((j : ℤ)-k-1)*rf v ((j : ℤ)-l-1)*
    firstCoefficient positive v (v^k) (v^l) (v^j)

/-- First-order telescope supplies the missing boundary-coordinate relation. -/
theorem first_scalar (positive : Bool) (v V W D : K)
    (hv : v ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0) (hD : D ≠ 0) (hd : v-v⁻¹ ≠ 0) :
    Q v (v*D^2)*(b0 positive v V W+b1 positive v V W*Q v (v*D*V)*Q v (D/V)) =
      shiftWeight positive v D*Q v (v*D*V)*Q v (v*D*W)*firstCoefficient positive v V W (v*D) -
        Q v (D/V)*Q v (D/W)*firstCoefficient positive v V W D := by
  have hv2 : v^2-1 ≠ 0 := by
    intro hz
    apply hd
    field_simp
    linear_combination hz
  cases positive <;>
    simp only [b0,b1,shiftWeight,firstCoefficient,Bool.false_eq_true,
      ↓reduceIte,zpow_neg,Q] <;>
    field_simp [hv,hV,hW,hD,hd] <;> ring_nf <;> field_simp [hv2] <;> ring

theorem first_scalar_indices (positive : Bool) (v : K) [Ore.QGeneric v] (k l j : ℕ) :
    qn v (2*(j : ℤ)+1)*(b0 positive v (v^k) (v^l)+
      b1 positive v (v^k) (v^l)*qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)-k)) =
    shiftWeight positive v (v^j)*qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)+l+1)*
      firstCoefficient positive v (v^k) (v^l) (v^(j+1)) -
        qn v ((j : ℤ)-k)*qn v ((j : ℤ)-l)*firstCoefficient positive v (v^k) (v^l) (v^j) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v-v⁻¹ ≠ 0 := by
    intro hz
    have hh := quantum_generic v 1 1 (by omega) (by omega)
    simp [qn,hz] at hh
  have hp := qn_sum_nat v hv j k 1
  have hm := qn_difference_nat v hv j k 0
  norm_num at hp hm
  have hpow : v^(j+1)=v*v^j := by rw [pow_succ]; ring
  have hlp := qn_sum_nat v hv j l 1
  have hlm := qn_difference_nat v hv j l 0
  norm_num at hlp hlm
  rw [qn_double_nat v hv,hp,hm,hpow,hlp,hlm]
  exact first_scalar positive v (v^k) (v^l) (v^j) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd

theorem first_pointwise (positive : Bool) (v : K) [Ore.QGeneric v] (k l j : ℕ) :
    b0 positive v (v^k) (v^l)*term positive v k l j +
      b1 positive v (v^k) (v^l)*term positive v (k+1) l j =
      firstFlux positive v k l (j+1)-firstFlux positive v k l j := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hs := first_scalar_indices positive v k l j
  rw [term_k_succ]
  unfold term firstFlux
  rw [weight_succ positive v hv]
  rw [show j+1+k=(j+k)+1 by omega,qfac_succ,
    show j+1+l=(j+l)+1 by omega,qfac_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (j : ℤ)+1-k-1=(j : ℤ)-k by ring,
    show (j : ℤ)+1-l-1=(j : ℤ)-l by ring,
    rf_prev v ((j : ℤ)-k),rf_prev v ((j : ℤ)-l)]
  linear_combination (weight positive v j*qfac v (j+k)*qfac v (j+l)*rf v ((j : ℤ)-k)*rf v ((j : ℤ)-l))*hs

theorem first_flux_zero (positive : Bool) (v : K) (k l : ℕ) :
    firstFlux positive v k l 0 = 0 := by
  unfold firstFlux
  rw [rf_of_neg v (by omega)]; ring

/-- Actual finite sums satisfy the first-order boundary relation globally. -/
theorem first_recurrence (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    b0 positive v (v^k) (v^l)*source positive v n k l +
      b1 positive v (v^k) (v^l)*source positive v n (k+1) l = firstFlux positive v k l (n+1) := by
  calc
    _ = ∑ j ∈ Finset.range (n+1),
        (b0 positive v (v^k) (v^l)*term positive v k l j +
          b1 positive v (v^k) (v^l)*term positive v (k+1) l j) := by
      simp only [source,Finset.sum_add_distrib,Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (n+1),
        (firstFlux positive v k l (j+1)-firstFlux positive v k l j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact first_pointwise positive v k l j
    _ = firstFlux positive v k l (n+1)-firstFlux positive v k l 0 := by
      have ht := Finset.sum_range_sub' (fun j => -firstFlux positive v k l j) (n+1)
      simpa only [neg_sub_neg] using ht
    _ = _ := by rw [first_flux_zero,sub_zero]

theorem first_flux_boundary (positive : Bool) (v : K) [Ore.QGeneric v] (k l j : ℕ) :
    firstFlux positive v k l j*qn v (2*(j : ℤ)+1) =
      term positive v k l j*qn v ((j : ℤ)-k)*qn v ((j : ℤ)-l)*firstCoefficient positive v (v^k) (v^l) (v^j) := by
  unfold firstFlux term
  rw [rf_prev v ((j : ℤ)-k),rf_prev v ((j : ℤ)-l)]
  ring


theorem b1_ne (positive : Bool) (v : K) [Ore.QGeneric v] (k l : ℕ) :
    b1 positive v (v^k) (v^l) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v^2-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one 2 (by omega))
  cases positive <;> simp only [b1,Bool.false_eq_true,↓reduceIte]
  all_goals apply_rules [mul_ne_zero,pow_ne_zero]

noncomputable def chartTop (positive : Bool) (v : K) (k l j : ℕ) : K :=
  qn v ((j : ℤ)-k)*qn v ((j : ℤ)-l)*
    firstCoefficient positive v (v^k) (v^l) (v^j)/qn v (2*(j : ℤ)+1)

theorem first_flux_eq_top (positive : Bool) (v : K) [Ore.QGeneric v] (k l j : ℕ) :
    firstFlux positive v k l j = chartTop positive v k l j*term positive v k l j := by
  have hq : qn v (2*(j : ℤ)+1) ≠ 0 := by
    have h := quantum_generic v (2*j+1) (2*j+1) (by omega) le_rfl
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have h := first_flux_boundary positive v k l j
  unfold chartTop
  apply (mul_right_cancel₀ hq)
  field_simp [hq]
  linear_combination h

/-- The actual rank-two source chart, valid even on both moving support diagonals.
The only division is by b1 and the odd quantum integer, which never vanish. -/
theorem source_k_chart (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    source positive v n (k+1) l =
      (-b0 positive v (v^k) (v^l)/b1 positive v (v^k) (v^l))*source positive v n k l +
      (chartTop positive v k l (n+1)/b1 positive v (v^k) (v^l))*term positive v k l (n+1) := by
  have h := first_recurrence positive v n k l
  rw [first_flux_eq_top] at h
  have hb := b1_ne positive v k l
  field_simp [hb]
  linear_combination h

theorem source_l_chart (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    source positive v n k (l+1) =
      (-b0 positive v (v^l) (v^k)/b1 positive v (v^l) (v^k))*source positive v n k l +
      (chartTop positive v l k (n+1)/b1 positive v (v^l) (v^k))*term positive v k l (n+1) := by
  simpa only [source_symm positive v n l,source_symm positive v n (l+1) k,term_symm positive v l k] using
    source_k_chart positive v n l k

end JonesRec.QSeries.TwoIndexChannel
