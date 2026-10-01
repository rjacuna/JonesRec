import JonesRec.Ore.HabiroInverse
import JonesRec.Ore.HabiroTerm
import JonesRec.QSeries.Basic

/-! Exact forward and inverse Habiro kernels. All identities below concern
the sequence definition, with no guessed recurrence hypothesis. -/
namespace JonesRec.Holonomic.HabiroKernel
open JonesRec.Ore JonesRec.Ore.HabiroInverse JonesRec.QSeries
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem forward_eq_basis (q : K) (hq : q ≠ 0) (n k : ℕ) :
    HabiroTerm.term q (q ^ (n + 1)) k = (basis (node q) k).eval (node q n) := by
  induction k with
  | zero => simp [basis]
  | succ k ih =>
    rw [HabiroTerm.term_step hq (pow_ne_zero _ hq), ih]
    simp only [basis, Finset.prod_range_succ, eval_mul, eval_sub, eval_X, eval_C]
    simp only [node]
    ring

/-- The triangularly defined C reconstructs every input sequence with the
explicit Habiro kernel, independently of any holonomicity theorem. -/
theorem forward_inverse (q : K) [QGeneric q] (F : ℕ → K) (n : ℕ) :
    F n = ∑ k ∈ Finset.range (n + 1),
      coefficients (node q) F k * HabiroTerm.term q (q ^ (n + 1)) k := by
  simp_rw [forward_eq_basis q (QGeneric.ne_zero (q := q))]
  exact coefficients_spec _ _ (node_injective q) n

theorem quantum_difference (v : K) (hv : v ≠ 0) (hd : v - v⁻¹ ≠ 0) (a b : ℤ) :
    v ^ (2 * a) + v ^ (-(2 * a)) - (v ^ (2 * b) + v ^ (-(2 * b))) =
      (v - v⁻¹)^2 * qn v (a - b) * qn v (a + b) := by
  have ha : v ^ a ≠ 0 := zpow_ne_zero _ hv
  have hb : v ^ b ≠ 0 := zpow_ne_zero _ hv
  have hpa : v ^ (2 * a) = (v ^ a)^2 := by rw [mul_comm, zpow_mul]; norm_cast
  have hpb : v ^ (2 * b) = (v ^ b)^2 := by rw [mul_comm, zpow_mul]; norm_cast
  simp only [qn, zpow_neg, zpow_sub₀ hv, zpow_add₀ hv, hpa, hpb,
    inv_div, mul_inv_rev]
  generalize he : v - v⁻¹ = d at hd ⊢
  field_simp
  <;> ring

theorem node_difference (v : K) (hv : v ≠ 0) (hd : v - v⁻¹ ≠ 0) (i j : ℕ) :
    node (v^2) i - node (v^2) j =
      (v - v⁻¹)^2 * qn v ((i : ℤ) - j) * qn v ((i : ℤ) + j + 2) := by
  have h := quantum_difference v hv hd ((i : ℤ) + 1) ((j : ℤ) + 1)
  have hi : ((i : ℤ) + 1) - ((j : ℤ) + 1) = (i : ℤ) - j := by ring
  have hj : ((i : ℤ) + 1) + ((j : ℤ) + 1) = (i : ℤ) + j + 2 := by ring
  rw [hi, hj] at h
  have hi' : v ^ (2 * ((i : ℤ) + 1)) = (v^2)^(i+1) := by
    rw [zpow_mul]; norm_cast
  have hj' : v ^ (2 * ((j : ℤ) + 1)) = (v^2)^(j+1) := by
    rw [zpow_mul]; norm_cast
  simpa only [node, zpow_neg, hi', hj'] using h

theorem qfac_product (v : K) (n : ℕ) :
    qfac v n = ∏ j ∈ Finset.range n, qn v ((j : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih => simp [qfac_succ, ih, Finset.prod_range_succ]

theorem qfac_add_product (v : K) (a b : ℕ) :
    qfac v (a + b) = qfac v a *
      ∏ j ∈ Finset.range b, qn v ((a : ℤ) + j + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, qfac_succ, ih,
      Finset.prod_range_succ]
    simp [Nat.cast_add, mul_assoc]

theorem qfac_reverse_product (v : K) (n : ℕ) :
    (∏ j ∈ Finset.range n, qn v ((n : ℤ) - j)) = qfac v n := by
  rw [qfac_product]
  rw [← Finset.prod_range_reflect (fun j => qn v ((j : ℤ) + 1)) n]
  apply Finset.prod_congr rfl
  intro j hj
  have hj := Finset.mem_range.mp hj
  congr 1
  omega

def inverseDenominator (q : K) (k i : ℕ) : K :=
  ∏ j ∈ (Finset.range (k + 1)).erase i, (node q i - node q j)

theorem inverseDenominator_diagonal (q : K) (i : ℕ) :
    inverseDenominator q i i = ∏ j ∈ Finset.range i, (node q i - node q j) := by
  classical
  simp [inverseDenominator, Finset.range_add_one]

theorem inverseDenominator_step (q : K) (k i : ℕ) (hi : i ≤ k) :
    inverseDenominator q (k + 1) i =
      inverseDenominator q k i * (node q i - node q (k + 1)) := by
  classical
  unfold inverseDenominator
  rw [Finset.range_add_one, Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp)]
  ring

theorem inverseDenominator_diagonal_factorial (v : K) (hv : v ≠ 0)
    (hd : v - v⁻¹ ≠ 0) (i : ℕ) :
    inverseDenominator (v^2) i i * qn v ((i : ℤ) + 1) =
      (v - v⁻¹)^(2*i) * qfac v (2*i+1) := by
  rw [inverseDenominator_diagonal]
  simp_rw [node_difference v hv hd]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, ← pow_mul, qfac_reverse_product]
  have hp := qfac_add_product v (i + 1) i
  rw [qfac_succ] at hp
  have he : i + 1 + i = 2*i+1 := by omega
  rw [he] at hp
  have he' : (∏ j ∈ Finset.range i, qn v (((i + 1 : ℕ) : ℤ) + j + 1)) =
      ∏ j ∈ Finset.range i, qn v ((i : ℤ) + j + 2) := by
    apply Finset.prod_congr rfl
    intro j hj
    congr 1
    push_cast
    ring
  rw [he'] at hp
  rw [hp]
  ring

/-- Exact factorization of the Newton inverse denominator into q-factorials.
The identity is cleared and does not divide at a boundary. -/
theorem inverseDenominator_factorial (v : K) (hv : v ≠ 0)
    (hd : v - v⁻¹ ≠ 0) (k i : ℕ) (hi : i ≤ k) :
    inverseDenominator (v^2) k i * qn v ((i : ℤ) + 1) * qn v (2*(i : ℤ)+2) =
      (-1 : K)^(k-i) * (v-v⁻¹)^(2*k) * qfac v (k-i) * qfac v (k+i+2) := by
  induction k, hi using Nat.le_induction with
  | base =>
    rw [inverseDenominator_diagonal_factorial v hv hd]
    simp only [Nat.sub_self, pow_zero, one_mul, qfac_zero, mul_one]
    have he : i + i + 2 = (2*i+1)+1 := by omega
    rw [he]
    conv_rhs => rw [qfac_succ]
    push_cast
    ring
  | @succ k hik ih =>
    rw [inverseDenominator_step _ _ _ hik, node_difference v hv hd]
    have hneg : qn v ((i : ℤ) - (k+1 : ℕ)) = -qn v (((k-i : ℕ) : ℤ)+1) := by
      have he : (i : ℤ) - (k+1 : ℕ) = -(((k-i : ℕ) : ℤ)+1) := by omega
      rw [he, qn_neg]
    rw [hneg]
    have ha : k+1-i = (k-i)+1 := by omega
    have hb : k+1+i+2 = (k+i+2)+1 := by omega
    rw [ha, hb, qfac_succ, qfac_succ, pow_succ (-1 : K) (k-i)]
    have hc : 2*(k+1) = 2*k+2 := by omega
    rw [hc, pow_add]
    have he : qn v ((i : ℤ) + (k+1 : ℕ) + 2) = qn v (((k+i+2 : ℕ) : ℤ)+1) := by
      congr 1
      push_cast
      ring
    rw [he]
    linear_combination -(v-v⁻¹)^2 * qn v (((k-i : ℕ) : ℤ)+1) *
      qn v (((k+i+2 : ℕ) : ℤ)+1) * ih

theorem inverse_weight_factorial (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hg : ∀ m : ℕ, 0 < m → qn v m ≠ 0) (k i : ℕ) (hi : i ≤ k) :
    1 / inverseDenominator (v^2) k i =
      ((-1 : K)^(k-i) * qn v ((i : ℤ)+1) * qn v (2*(i : ℤ)+2)) /
      ((v-v⁻¹)^(2*k) * qfac v (k-i) * qfac v (k+i+2)) := by
  have hf : ∀ m, qfac v m ≠ 0 := fun m =>
    qfac_ne_zero (L := m) (fun j hj _ => hg j (by omega)) m le_rfl
  have hz : (v-v⁻¹)^(2*k) * qfac v (k-i) * qfac v (k+i+2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) (hf _)) (hf _)
  have hs : ((-1 : K)^(k-i)) * ((-1 : K)^(k-i)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have h := inverseDenominator_factorial v hv hd k i hi
  have hn : inverseDenominator (v^2) k i ≠ 0 := by
    intro hn
    rw [hn, zero_mul, zero_mul] at h
    have hn' : (-1 : K)^(k-i) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (mul_ne_zero hn' hz) (by simpa only [mul_assoc] using h.symm)
  apply (div_eq_div_iff hn hz).2
  rw [one_mul]
  calc
    _ = ((-1 : K)^(k-i)) *
        (((-1 : K)^(k-i)) * (v-v⁻¹)^(2*k) * qfac v (k-i) * qfac v (k+i+2)) := by
      simp only [← mul_assoc, hs, one_mul]
    _ = _ := by rw [← h]; ring

/-- The proper inverse weight uses two reciprocal factorials at affine
indices; the first supplies zero extension past i=k. -/
def inverseWeight (v : K) (k i : ℕ) : K :=
  (-1 : K)^(k+i) * qn v ((i : ℤ)+1) * qn v (2*(i : ℤ)+2) /
    (v-v⁻¹)^(2*k) * rf v ((k : ℤ)-i) * rf v ((k : ℤ)+i+2)

theorem inverseWeight_outside (v : K) (k i : ℕ) (hi : k < i) :
    inverseWeight v k i = 0 := by
  simp [inverseWeight, rf_of_neg v (show (k : ℤ)-i < 0 by omega)]

theorem inverseWeight_eq (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hg : ∀ m : ℕ, 0 < m → qn v m ≠ 0) (k i : ℕ) (hi : i ≤ k) :
    inverseWeight v k i = 1 / inverseDenominator (v^2) k i := by
  rw [inverse_weight_factorial v hv hd hg k i hi]
  have hs : (-1 : K)^(k+i) = (-1 : K)^(k-i) := by
    rw [show k+i = (k-i)+2*i by omega, pow_add, pow_mul]
    simp
  simp only [inverseWeight, hs, rf_of_nonneg v (show 0 ≤ (k : ℤ)-i by omega),
    rf_of_nonneg v (show 0 ≤ (k : ℤ)+i+2 by omega)]
  have he : ((k : ℤ)-i).toNat = k-i := by omega
  have he' : ((k : ℤ)+i+2).toNat = k+i+2 := by omega
  rw [he, he']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem parameter_ne_zero (v : K) [QGeneric (v^2)] : v ≠ 0 := by
  intro h
  have hn := QGeneric.ne_zero (q := v^2)
  simp [h] at hn

theorem quantum_unit_ne_zero (v : K) [QGeneric (v^2)] : v-v⁻¹ ≠ 0 := by
  intro h
  have hv := parameter_ne_zero v
  have he := sub_eq_zero.mp h
  have hs : v^2 = 1 := by
    calc
      v^2 = v*v := pow_two _
      _ = v*v⁻¹ := congrArg (fun z => v*z) he
      _ = 1 := mul_inv_cancel₀ hv
  exact QGeneric.pow_ne_one (q := v^2) 1 (by omega) (by simpa using hs)

theorem qn_nat_ne_zero (v : K) [QGeneric (v^2)] (m : ℕ) (hm : 0 < m) : qn v m ≠ 0 := by
  have hv := parameter_ne_zero v
  have hd := quantum_unit_ne_zero v
  intro h
  simp only [qn, zpow_neg, zpow_natCast] at h
  have he := sub_eq_zero.mp ((div_eq_zero_iff).mp h |>.resolve_right hd)
  have hs : (v^2)^m = 1 := by
    calc
      (v^2)^m = (v^m)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ = (v^m)*(v^m) := pow_two _
      _ = (v^m)*(v^m)⁻¹ := congrArg (fun z => (v^m)*z) he
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hv)
  exact QGeneric.pow_ne_one (q := v^2) m (by omega) hs

/-- The Newton inverse is precisely the proper reciprocal-factorial weight,
including its upper support boundary. -/
theorem inverseWeight_summand (v : K) [QGeneric (v^2)] (F : ℕ → K) (k i : ℕ) :
    summand (v^2) F k i = inverseWeight v k i * F i := by
  by_cases hi : i ≤ k
  · rw [summand, if_pos hi, inverseWeight_eq v (parameter_ne_zero v)
      (quantum_unit_ne_zero v) (qn_nat_ne_zero v) k i hi]
    simp [inverseDenominator, div_eq_mul_inv, mul_comm]
  · rw [summand, if_neg hi, inverseWeight_outside v k i (by omega), zero_mul]

/-- All-index proper finite-sum presentation of the inverse transform.
This is the exact source bridge needed before applying summation closure. -/
theorem inverse_source_proper (v : K) [QGeneric (v^2)] (F : ℕ → K) (k : ℕ) :
    coefficients (node (v^2)) F k =
      ∑ i ∈ Finset.range (k+1), inverseWeight v k i * F i := by
  rw [source_bounded (v^2) F k (k+1) (by omega)]
  simp_rw [inverseWeight_summand]

/-- Cleared outer shift on the entire natural lattice, including i=k+1
where the new summand enters the support and the coefficient vanishes. -/
theorem inverseWeight_outer_shift (v : K) [QGeneric (v^2)] (k i : ℕ) :
    (node (v^2) i - node (v^2) (k+1)) * inverseWeight v (k+1) i =
      inverseWeight v k i := by
  by_cases hi : i ≤ k
  · have h := summand_step (v^2) (fun _ => (1 : K)) k i hi
    simp only [inverseWeight_summand, mul_one] at h
    exact h
  · by_cases he : i = k+1
    · subst i
      simp [inverseWeight_outside v k (k+1) (by omega)]
    · rw [inverseWeight_outside v k i (by omega),
        inverseWeight_outside v (k+1) i (by omega), mul_zero]

theorem qn_int_succ_ne_zero (v : K) [QGeneric (v^2)] (m : ℤ) (hm : 0 ≤ m) :
    qn v (m+1) ≠ 0 := by
  have h := qn_nat_ne_zero v (m+1).toNat (by omega)
  simpa only [Int.toNat_of_nonneg (show 0 ≤ m+1 by omega)] using h

/-- Cleared inner shift of the proper inverse kernel. Reciprocal-factorial
zero extension makes it valid at and beyond the moving upper boundary. -/
theorem inverseWeight_inner_shift (v : K) [QGeneric (v^2)] (k i : ℕ) :
    qn v ((i : ℤ)+1) * qn v (2*(i : ℤ)+2) * qn v ((k : ℤ)+i+3) *
        inverseWeight v k (i+1) =
      -(qn v ((i : ℤ)+2) * qn v (2*(i : ℤ)+4) * qn v ((k : ℤ)-i) *
        inverseWeight v k i) := by
  have h1 := rf_eq_mul_succ v ((k : ℤ)-i-1) (qn_int_succ_ne_zero v _)
  have h2 := rf_eq_mul_succ v ((k : ℤ)+i+2) (qn_int_succ_ne_zero v _)
  have he : (k : ℤ)-i-1+1 = (k : ℤ)-i := by ring
  have he' : (k : ℤ)+i+2+1 = (k : ℤ)+i+3 := by ring
  rw [he] at h1
  rw [he'] at h2
  simp only [inverseWeight, Nat.cast_add, Nat.cast_one]
  rw [show k+(i+1) = (k+i)+1 by omega, pow_succ]
  have hsub : (k : ℤ)-((i : ℤ)+1) = (k : ℤ)-i-1 := by ring
  have hadd : (k : ℤ)+((i : ℤ)+1)+2 = (k : ℤ)+i+3 := by ring
  rw [hsub, hadd, h1, h2]
  have hia : (i : ℤ)+1+1 = (i : ℤ)+2 := by ring
  have hib : 2*((i : ℤ)+1)+2 = 2*(i : ℤ)+4 := by ring
  rw [hia, hib]
  ring

theorem qn_inv (v : K) (m : ℤ) : qn v⁻¹ m = qn v m := by
  simp only [qn, inv_zpow, zpow_neg, inv_inv]
  rw [← neg_sub (v^m) (v^m)⁻¹, ← neg_sub v v⁻¹, neg_div_neg_eq]

theorem qfac_inv (v : K) (m : ℕ) : qfac v⁻¹ m = qfac v m := by
  induction m with
  | zero => simp
  | succ m ih => rw [qfac_succ, qfac_succ, ih, qn_inv]

theorem rf_inv (v : K) (m : ℤ) : rf v⁻¹ m = rf v m := by
  simp only [rf, qfac_inv]

/-- The proper inverse weight is unchanged by v↦v⁻¹. Thus q=A⁻⁴
may use v=A⁻² in the node proof and v=A² in the displayed q-factorials. -/
theorem inverseWeight_inv (v : K) (k i : ℕ) :
    inverseWeight v⁻¹ k i = inverseWeight v k i := by
  simp only [inverseWeight, qn_inv, rf_inv, inv_inv]
  have he : (v⁻¹-v)^(2*k) = (v-v⁻¹)^(2*k) := by
    rw [← neg_sub v v⁻¹, neg_pow, pow_mul]
    simp
  rw [he]

#print axioms forward_inverse
#print axioms inverseDenominator_factorial
#print axioms inverse_source_proper
#print axioms inverseWeight_outer_shift
#print axioms inverseWeight_inner_shift

end
end JonesRec.Holonomic.HabiroKernel
