import JonesRec.Holonomic.NewtonSource52
import JonesRec.QSeries.TwistedChannelBackward

/-! Scalar normalization of the actual 5_2 factorial source.
The channel weights are those used by the independently proved source laws. -/
namespace JonesRec.Holonomic.TwistedSource52
open Engine Engine.Plat QSeries QSeries.RacahNewton
open scoped Classical
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

theorem twist_even (A : K) (n j : ℕ) (hj : j ≤ n) :
    twist A n n (2*j) true =
      (-1)^(n-j)*A^(2*(j : ℤ)*(j+1)-(n : ℤ)*(n+2)) := by
  unfold twist
  rw [show (n+n-2*j)/2=n-j by omega]
  have he : (((2*j)*(2*j+2) : ℕ) : ℤ)-((n*(n+2) : ℕ) : ℤ)-
      ((n*(n+2) : ℕ) : ℤ) =
      2*(2*(j : ℤ)*(j+1)-(n : ℤ)*(n+2)) := by push_cast; ring
  rw [he]
  simp only [ite_true]
  congr 2
  omega

theorem sign_sub (n j : ℕ) (hj : j ≤ n) :
    (-1 : K)^(n-j) = (-1)^n*(-1)^j := by
  have h : n=(n-j)+j := by omega
  conv_rhs => rw [h,pow_add]
  rw [mul_assoc,← mul_pow]
  simp

/-- Channel-dependent factors separate from the outer-color twist. -/
theorem twist_weight (A : K) (hA : A ≠ 0) (n j : ℕ) (hj : j ≤ n) :
    twist A n n (2*j) true =
      ((-1)^n*A^(-((n : ℤ)*(n+2)))) *
        ((-1)^j*(A^2)^((j : ℤ)*(j+1))) := by
  rw [twist_even A n j hj,sign_sub n j hj]
  have hp : (A^2)^((j : ℤ)*(j+1)) = A^(2*(j : ℤ)*(j+1)) := by
    rw [← zpow_natCast,← zpow_mul]
    congr 1
    ring
  rw [hp,zpow_sub₀ hA,div_eq_mul_inv,← zpow_neg]
  ring

theorem phase_identity (A : K) (hA : A ≠ 0) (n c e : ℤ) :
    (A^(-n))^2*((A^2)^e)^2 / ((A^(-n))^3*((A^2)^c)^3) * A^(-5*n) =
      (A^2)^(2*e-3*c-2*n) := by
  simp only [← zpow_natCast,← zpow_mul]
  rw [← zpow_add₀ hA,← zpow_add₀ hA,← zpow_sub₀ hA,← zpow_add₀ hA]
  congr 1
  ring

theorem loop_even (A : K) (j : ℕ) : loop A (2*j) = qn (A^2) (2*(j : ℤ)+1) := by
  rw [Table.engine_loop_eq,pow_mul]
  norm_num only [neg_one_sq,one_pow,one_mul]
  congr 1

/-- Actual twist, framing and loop normalization, with no source premise. -/
theorem scalar_normalization (A : K) (hA : A ≠ 0) (n c e : ℕ)
    (hc : c ≤ n) (he : e ≤ n) (hqn : qn (A^2) ((n : ℤ)+1) ≠ 0) :
    ((twist A n n (2*e) true)^2*loop A (2*e)*loop A (2*c)) /
      (loop A n*(twist A n n (2*c) true)^3) *
        A^(-((5 : ℤ)*n*(n+2))) / qint A (n+1) =
      (-1)^c*(A^2)^((2 : ℤ)*e*(e+1)-3*c*(c+1)-2*n*(n+2))*
        qn (A^2) (2*(e : ℤ)+1)*qn (A^2) (2*(c : ℤ)+1) /
          (qn (A^2) ((n : ℤ)+1))^2 := by
  have hn2 : ((-1 : K)^n)^2=1 := by rw [pow_right_comm]; norm_num
  have he2 : ((-1 : K)^e)^2=1 := by rw [pow_right_comm]; norm_num
  have hc2 : ((-1 : K)^c)^2=1 := by rw [pow_right_comm]; norm_num
  have hn3 : ((-1 : K)^n)^3=(-1)^n := by rw [pow_succ,hn2,one_mul]
  have hc3 : ((-1 : K)^c)^3=(-1)^c := by rw [pow_succ,hc2,one_mul]
  rw [twist_weight A hA n e he,twist_weight A hA n c hc,
    loop_even,loop_even,Table.engine_loop_eq,Table.engine_qint_eq']
  simp only [Nat.cast_add,Nat.cast_one,mul_pow,hn2,he2,hn3,hc3,one_mul]
  have hden : ((-1 : K)^n*qn (A^2) ((n : ℤ)+1)) *
      (((-1)^n*(A^(-((n : ℤ)*(n+2))))^3) *
        ((-1)^c*((A^2)^((c : ℤ)*(c+1)))^3)) =
      qn (A^2) ((n : ℤ)+1)*(A^(-((n : ℤ)*(n+2))))^3 *
        (-1)^c*((A^2)^((c : ℤ)*(c+1)))^3 := by
    calc
      _ = ((-1 : K)^n)^2 *
          (qn (A^2) ((n : ℤ)+1)*(A^(-((n : ℤ)*(n+2))))^3 *
            (-1)^c*((A^2)^((c : ℤ)*(c+1)))^3) := by ring
      _ = _ := by rw [hn2,one_mul]
  rw [hden]
  calc
    _ = (-1)^c *
        ((A^(-((n : ℤ)*(n+2))))^2*((A^2)^((e : ℤ)*(e+1)))^2 /
          ((A^(-((n : ℤ)*(n+2))))^3*((A^2)^((c : ℤ)*(c+1)))^3) *
          A^(-5*((n : ℤ)*(n+2)))) *
        qn (A^2) (2*(e : ℤ)+1)*qn (A^2) (2*(c : ℤ)+1) /
          (qn (A^2) ((n : ℤ)+1))^2 := by
      have hu : A^(-((n : ℤ)*(n+2))) ≠ 0 := zpow_ne_zero _ hA
      have hw : (A^2)^((c : ℤ)*(c+1)) ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ hA)
      rw [show -((5 : ℤ)*n*(n+2)) = -5*((n : ℤ)*(n+2)) by ring]
      simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_neg_one]
      field_simp [hqn,hu,hw]
    _ = _ := by
      rw [phase_identity A hA]
      congr 3
      ring_nf

theorem chY_standard (n : ℕ) : chY n n n = (List.range (n+1)).map (2*·) := by
  apply List.Subset.antisymm_of_sortedLT
  · intro y hy
    have h := (mem_chY.mp hy).1
    simp only [List.mem_map,List.mem_range]
    exact ⟨y/2,by omega,by omega⟩
  · intro y hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    have hc' := List.mem_range.mp hc
    rw [mem_chY]
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,
      ⟨by omega,by omega,by omega,by omega⟩⟩
  · unfold chY
    exact (List.Pairwise.sublist List.filter_sublist List.pairwise_lt_range).sortedLT
  · refine List.Pairwise.sortedLT ?_
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => by omega)

theorem chE_standard (n : ℕ) : chE n n n = (List.range (n+1)).map (2*·) := by
  unfold chE
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  have hc' := List.mem_range.mp hc
  rw [Engine.adm_iff]
  omega

noncomputable def monomialTerm (v : K) (n c e k : ℕ) : K :=
  (-1)^(c+k)*v^((2 : ℤ)*e*(e+1)-3*c*(c+1)-2*n*(n+2))*
    qn v (2*(e : ℤ)+1)*qn v (2*(c : ℤ)+1)*qfac v (c+k)*qfac v (e+k)*
    qfac v (n-k) /
      (qn v ((n : ℤ)+1)*qfac v (c-k)*qfac v (e-k)*(qfac v k)^2*qfac v (n+k+1))

/-- The normalized actual source pair equals the symmetric factorial form
used in certificate discovery, for every admissible color and channel. -/
theorem factorial_pair (n c e : ℕ) (hc : c ≤ n) (he : e ≤ n) :
    NewtonSource52.factorialSummand n (2*c) (2*e) *
      RatFunc.X^(-((5 : ℤ)*n*(n+2))) / Engine.qint RatFunc.X (n+1) =
        ∑ k ∈ Finset.range (min c e+1), monomialTerm (RatFunc.X^2) n c e k := by
  let v : RatFunc ℚ := RatFunc.X^2
  letI : Ore.QGeneric v := generic_power RatFunc.X 2 (by omega)
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hn : qn v ((n : ℤ)+1) ≠ 0 := by
    have h := quantum_generic v (n+1) (n+1) (by omega) le_rfl
    simpa using h
  have hs := scalar_normalization (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero n c e hc he hn
  unfold NewtonSource52.factorialSummand
  rw [show (2*c)/2=c by omega,show (2*e)/2=e by omega]
  set S : RatFunc ℚ := ∑ k ∈ Finset.range (min c e+1),
    (-1)^k*qfac v (c+k)*qfac v (e+k)*qfac v (n-k)*qfac v (n+1) /
      (qfac v (c-k)*qfac v (e-k)*(qfac v k)^2*qfac v n*qfac v (n+k+1))
  calc
    _ = S * (((twist RatFunc.X n n (2*e) true)^2*loop RatFunc.X (2*e)*
        loop RatFunc.X (2*c)) / (loop RatFunc.X n*(twist RatFunc.X n n (2*c) true)^3) *
          RatFunc.X^(-((5 : ℤ)*n*(n+2))) / Engine.qint RatFunc.X (n+1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by
      rw [hs]
      unfold S
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ min c e := by have := Finset.mem_range.mp hk; omega
      unfold monomialTerm
      change _ = (-1)^(c+k)*v^((2 : ℤ)*e*(e+1)-3*c*(c+1)-2*n*(n+2))*
        qn v (2*(e : ℤ)+1)*qn v (2*(c : ℤ)+1)*qfac v (c+k)*qfac v (e+k)*
          qfac v (n-k) /
            (qn v ((n : ℤ)+1)*qfac v (c-k)*qfac v (e-k)*(qfac v k)^2*qfac v (n+k+1))
      rw [qfac_succ,pow_add]
      rw [show ((RatFunc.X : RatFunc ℚ)^2)=v by rfl]
      field_simp [hf (c-k),hf (e-k),hf k,hf n,hf (n+k+1),hn]

private theorem range_sum (f : ℕ → RatFunc ℚ) (b : ℕ) :
    ((List.range b).map f).sum = ∑ i ∈ Finset.range b, f i := by
  have h : (List.range b).toFinset=Finset.range b := by ext; simp
  simpa only [h] using (List.sum_toFinset f (List.nodup_range (n := b))).symm

/-- Actual braid-defined Jones source in exactly the monomial factorial
convention used by the fixed-operator producer, for every color. -/
theorem jones_monomial_source (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p52 n =
      ∑ c ∈ Finset.range (n+1), ∑ e ∈ Finset.range (n+1),
        ∑ k ∈ Finset.range (min c e+1), monomialTerm (RatFunc.X^2) n c e k := by
  rw [NewtonSource52.jones_factorial_source,chY_standard,chE_standard]
  simp only [List.map_map,Function.comp_def]
  rw [range_sum]
  simp_rw [range_sum]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro e he
  have h := factorial_pair n c e (by have := Finset.mem_range.mp hc; omega)
    (by have := Finset.mem_range.mp he; omega)
  simpa only [div_eq_mul_inv,mul_assoc] using h

noncomputable def outer (v : K) (n k : ℕ) : K :=
  (-1)^k*v^(-((2 : ℤ)*n*(n+2)))*qfac v (n-k) /
    (qn v ((n : ℤ)+1)*(qfac v k)^2*qfac v (n+k+1))

noncomputable def channelSource (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1), outer v n k *
    TwistedChannel.source false v n k * TwistedChannel.source true v n k

theorem monomial_factor (v : K) [Ore.QGeneric v] (n c e k : ℕ)
    (hkc : k ≤ c) (hke : k ≤ e) :
    monomialTerm v n c e k = outer v n k *
      TwistedChannel.term false v k c * TwistedChannel.term true v k e := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hn : qn v ((n : ℤ)+1) ≠ 0 := by
    simpa using quantum_generic v (n+1) (n+1) (by omega) le_rfl
  rw [TwistedChannel.term_factorial false v k c hkc,
    TwistedChannel.term_factorial true v k e hke]
  simp only [monomialTerm,outer,TwistedChannel.weight,Bool.false_eq_true,↓reduceIte,
    pow_add]
  rw [show (2 : ℤ)*e*(e+1)-3*c*(c+1)-2*n*(n+2) =
    (2 : ℤ)*e*(e+1)+(-3*c*(c+1))+(-2*n*(n+2)) by ring,
    zpow_add₀ hv,zpow_add₀ hv]
  rw [show -((3 : ℤ)*c*(c+1))=(-3 : ℤ)*c*(c+1) by ring,
    show -((2 : ℤ)*n*(n+2))=(-2 : ℤ)*n*(n+2) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem pair_as_channels (v : K) [Ore.QGeneric v] (n c e : ℕ)
    (hc : c ≤ n) (he : e ≤ n) :
    (∑ k ∈ Finset.range (min c e+1), monomialTerm v n c e k) =
      ∑ k ∈ Finset.range (n+1), outer v n k *
        TwistedChannel.term false v k c * TwistedChannel.term true v k e := by
  calc
    _ = ∑ k ∈ Finset.range (min c e+1), outer v n k *
        TwistedChannel.term false v k c * TwistedChannel.term true v k e := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      exact monomial_factor v n c e k (by omega) (by omega)
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hk'
      have h : min c e < k := by simp only [Finset.mem_range] at hk'; omega
      by_cases hck : c < k
      · rw [TwistedChannel.term_support false v k c hck,mul_zero,zero_mul]
      · have hek : e < k := by omega
        rw [TwistedChannel.term_support true v k e hek,mul_zero]

/-- Actual Jones is the four-coordinate channel source used by the exact
fixed-Ahat certificate. No recurrence of Jones is assumed in this identity. -/
theorem jones_channel_source (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p52 n = channelSource (RatFunc.X^2) n := by
  let v : RatFunc ℚ := RatFunc.X^2
  letI : Ore.QGeneric v := generic_power RatFunc.X 2 (by omega)
  rw [jones_monomial_source]
  change (∑ c ∈ Finset.range (n+1), ∑ e ∈ Finset.range (n+1),
    ∑ k ∈ Finset.range (min c e+1), monomialTerm v n c e k) = channelSource v n
  calc
    _ = ∑ c ∈ Finset.range (n+1), ∑ e ∈ Finset.range (n+1),
        ∑ k ∈ Finset.range (n+1), outer v n k *
          TwistedChannel.term false v k c * TwistedChannel.term true v k e := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro e he
      exact pair_as_channels v n c e (by have := Finset.mem_range.mp hc; omega)
        (by have := Finset.mem_range.mp he; omega)
    _ = _ := by
      unfold channelSource TwistedChannel.source
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_comm]


#print axioms twist_even
#print axioms twist_weight
#print axioms scalar_normalization
#print axioms factorial_pair
#print axioms jones_monomial_source
#print axioms jones_channel_source
end JonesRec.Holonomic.TwistedSource52
