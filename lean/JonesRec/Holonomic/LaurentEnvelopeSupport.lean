import JonesRec.Recon.LaurentInterp

/-! Base-parameter support of universal cleared factorial multipliers.
The Laurent variable is v itself; its coefficient ring may contain all Q
variables. These bounds therefore control base-v span, not Q-degree. -/
namespace JonesRec.Holonomic.LaurentEnvelope
open LaurentPolynomial JonesRec.Recon
open scoped LaurentPolynomial
noncomputable section
variable {R : Type*} [CommRing R]

lemma support_mono {p : R[T;T⁻¹]} {lo hi lo' hi' : ℤ}
    (h : SupportedIn p lo hi) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    SupportedIn p lo' hi' := by
  intro e he
  have := Finset.mem_Icc.mp (h he)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma support_mul {p q : R[T;T⁻¹]} {lo hi lo' hi' : ℤ}
    (hp : SupportedIn p lo hi) (hq : SupportedIn q lo' hi') :
    SupportedIn (p*q) (lo+lo') (hi+hi') := by
  classical
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset p q he)
  have := Finset.mem_Icc.mp (hp hx)
  have := Finset.mem_Icc.mp (hq hy)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma support_sub {p q : R[T;T⁻¹]} {lo hi : ℤ}
    (hp : SupportedIn p lo hi) (hq : SupportedIn q lo hi) :
    SupportedIn (p-q) lo hi := by
  intro e he
  by_cases h : e ∈ p.coeff.support
  · exact hp h
  · apply hq
    rw [Finsupp.mem_support_iff] at he ⊢
    have hzero := Finsupp.notMem_support_iff.mp h
    intro hz
    exact he (by simp [AddMonoidAlgebra.coeff_sub, hzero, hz])

lemma support_monomial (a : R) (e : ℤ) : SupportedIn (C a*T e) e e := by
  intro k hk
  rw [Finsupp.mem_support_iff, JonesRec.Recon.coeff_C_mul_T] at hk
  split_ifs at hk with h
  · subst k; simp
  · exact (hk rfl).elim

lemma support_one : SupportedIn (1 : R[T;T⁻¹]) 0 0 := by
  simpa using support_monomial (1 : R) 0

lemma support_pow {p : R[T;T⁻¹]} {lo hi : ℤ} (hp : SupportedIn p lo hi)
    (n : ℕ) : SupportedIn (p^n) (n*lo) (n*hi) := by
  induction n with
  | zero => simpa using support_one (R := R)
  | succ n ih =>
    rw [pow_succ]
    convert support_mul ih hp using 1 <;> push_cast <;> ring

lemma support_prod {ι : Type*} (I : Finset ι) (p : ι → R[T;T⁻¹])
    (lo hi : ι → ℤ) (hp : ∀ i ∈ I, SupportedIn (p i) (lo i) (hi i)) :
    SupportedIn (∏ i ∈ I, p i) (∑ i ∈ I, lo i) (∑ i ∈ I, hi i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using support_one (R := R)
  | @insert i I hn ih =>
    rw [Finset.prod_insert hn, Finset.sum_insert hn, Finset.sum_insert hn]
    exact support_mul (hp i (by simp)) (ih (fun j hj => hp j (by simp [hj])))

/-- Universal quantum-binomial numerator for an affine form with constant c.
P and M contain only the positive/negative Q monomials. -/
def atom (P M : R) (c t : ℤ) : R[T;T⁻¹] :=
  C (P^2)*T (2*c+t) - C (M^2)*T (-t)

def clearingAtom (P M : R) (c : ℤ) : R[T;T⁻¹] :=
  C (P*M)*T (c+1) - C (P*M)*T (c-1)

def multiplier (P M : R) (c offset upper : ℤ) : R[T;T⁻¹] :=
  ∏ i ∈ Finset.range (upper-offset).toNat, atom P M c (offset+(i:ℤ)+1)

def common (P M : R) (c lower offset upper : ℤ) : R[T;T⁻¹] :=
  clearingAtom P M c ^ (offset-lower).toNat * multiplier P M c offset upper

/-- Exact two-exponent enclosure of each factorial factor. -/
theorem atom_support (P M : R) (c t : ℤ) :
    SupportedIn (atom P M c t) (min (2*c+t) (-t)) (max (2*c+t) (-t)) :=
  support_sub
    (support_mono (support_monomial _ _) (min_le_left _ _) (le_max_left _ _))
    (support_mono (support_monomial _ _) (min_le_right _ _) (le_max_right _ _))

theorem atom_radius (P M : R) (c t H : ℤ) (ht : |t| ≤ H) :
    SupportedIn (atom P M c t) (-(2*|c|+H)) (2*|c|+H) := by
  apply support_mono (atom_support P M c t)
  · apply le_min
    · have := neg_abs_le c; have := (abs_le.mp ht).1; omega
    · have := (abs_le.mp ht).2; have := abs_nonneg c; omega
  · apply max_le
    · have := le_abs_self c; have := (abs_le.mp ht).2; omega
    · have := (abs_le.mp ht).1; have := abs_nonneg c; omega

theorem clearing_radius (P M : R) (c : ℤ) :
    SupportedIn (clearingAtom P M c) (-(|c|+1)) (|c|+1) := by
  have hneg := neg_abs_le c
  have hpos := le_abs_self c
  apply support_sub
  · apply support_mono (support_monomial _ _) <;> omega
  · apply support_mono (support_monomial _ _) <;> omega

/-- Computed interval budget, depending only on the affine constant and the
common offset enclosure; independent of the chosen trial shift. -/
def radiusBudget (c lower upper : ℤ) : ℤ :=
  2*|c| + max 1 (max |lower| |upper|)

theorem common_support (P M : R) (c lower offset upper : ℤ)
    (hl : lower ≤ offset) (hu : offset ≤ upper) :
    SupportedIn (common P M c lower offset upper)
      (-((upper-lower).toNat : ℤ)*radiusBudget c lower upper)
      ((upper-lower).toNat*radiusBudget c lower upper) := by
  let H := max 1 (max |lower| |upper|)
  have hH : 1 ≤ H := le_max_left _ _
  have hc : |c|+1 ≤ radiusBudget c lower upper := by
    have := abs_nonneg c
    change |c|+1 ≤ 2*|c|+H
    omega
  have hc' := support_mono (clearing_radius P M c) (neg_le_neg hc) hc
  have ha : ∀ i ∈ Finset.range (upper-offset).toNat,
      SupportedIn (atom P M c (offset+(i:ℤ)+1))
        (-radiusBudget c lower upper) (radiusBudget c lower upper) := by
    intro i hi
    apply atom_radius P M c _ H
    have hi' := Finset.mem_range.mp hi
    have hlow : -H ≤ lower := by
      have := neg_abs_le lower
      have : |lower| ≤ H := (le_max_left _ _).trans (le_max_right _ _)
      omega
    have hupp : upper ≤ H := (le_abs_self upper).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    apply abs_le.mpr
    constructor <;> omega
  have hm := support_prod (Finset.range (upper-offset).toNat)
    (fun i => atom P M c (offset+(i:ℤ)+1))
    (fun _ => -radiusBudget c lower upper) (fun _ => radiusBudget c lower upper) ha
  have hw : (offset-lower).toNat + (upper-offset).toNat = (upper-lower).toNat := by omega
  have h := support_mul (support_pow hc' (offset-lower).toNat) hm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  unfold common multiplier
  convert h using 1 <;> rw [← hw] <;> push_cast <;> ring

/-- Universal coefficients specialize to the actual quantum-binomial formula.
This identity works with polynomial target rings as well as fields. -/
theorem atom_eval {S : Type*} [CommRing S] (φ : R →+* S) (v : Sˣ)
    (P M : R) (c t : ℤ) :
    eval₂ φ v (atom P M c t) =
      (v^t).val * ((v^c).val * φ P)^2 - (v^(-t)).val * (φ M)^2 := by
  simp only [atom, map_sub, map_mul, eval₂_C, eval₂_T, map_pow]
  rw [show 2*c+t = c+c+t by ring, zpow_add, zpow_add]
  simp only [Units.val_mul]
  ring

theorem clearingAtom_eval {S : Type*} [CommRing S] (φ : R →+* S) (v : Sˣ)
    (P M : R) (c : ℤ) :
    eval₂ φ v (clearingAtom P M c) =
      (v.val-v⁻¹.val) * ((v^c).val * φ P) * φ M := by
  simp only [clearingAtom, map_sub, map_mul, eval₂_C, eval₂_T]
  rw [show c-1 = c+(-1) by ring, zpow_add, zpow_add]
  simp only [Units.val_mul, zpow_one, zpow_neg_one]
  ring

theorem common_eval {S : Type*} [CommRing S] (φ : R →+* S) (v : Sˣ)
    (P M : R) (c lower offset upper : ℤ) :
    eval₂ φ v (common P M c lower offset upper) =
      ((v.val-v⁻¹.val) * ((v^c).val * φ P) * φ M) ^ (offset-lower).toNat *
      ∏ i ∈ Finset.range (upper-offset).toNat,
        ((v^(offset+(i:ℤ)+1)).val * ((v^c).val * φ P)^2 -
          (v^(-(offset+(i:ℤ)+1))).val * (φ M)^2) := by
  simp only [common, multiplier, map_mul, map_pow, map_prod,
    clearingAtom_eval, atom_eval]

/-- Products add base-parameter budgets, independently of the Q monomials. -/
theorem product_common_support {ι : Type*} (I : Finset ι) (P M : ι → R)
    (c lower offset upper : ι → ℤ)
    (hl : ∀ i ∈ I, lower i ≤ offset i) (hu : ∀ i ∈ I, offset i ≤ upper i) :
    SupportedIn (∏ i ∈ I, common (P i) (M i) (c i) (lower i) (offset i) (upper i))
      (-(∑ i ∈ I, ((upper i-lower i).toNat : ℤ)*radiusBudget (c i) (lower i) (upper i)))
      (∑ i ∈ I, ((upper i-lower i).toNat : ℤ)*radiusBudget (c i) (lower i) (upper i)) := by
  simpa only [neg_mul, Finset.sum_neg_distrib] using
    support_prod I _ _ _ (fun i hi => common_support (P i) (M i) (c i)
      (lower i) (offset i) (upper i) (hl i hi) (hu i hi))

end
end JonesRec.Holonomic.LaurentEnvelope
