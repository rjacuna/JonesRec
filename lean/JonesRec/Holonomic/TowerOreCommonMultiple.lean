import JonesRec.Holonomic.TowerBoundedKernel
import JonesRec.Holonomic.FiniteRecurrenceBudget

namespace JonesRec.Holonomic.TowerBaseHeight
open Polynomial JonesRec.Ore
variable {K F : Type*} [Field K] [Field F] {r : ℕ}
  {φ : PolyTower.ring K[X] r →+* F}
theorem pow_bound {a : F} {B : ℕ} (h : Bounded r φ a B) (n : ℕ) :
    Bounded r φ (a^n) (n*B) := by
  induction n with
  | zero => simpa using one r φ
  | succ n ih => simpa only [pow_succ,Nat.succ_mul] using mul ih h
end JonesRec.Holonomic.TowerBaseHeight

namespace JonesRec.Holonomic.TowerOre
open Polynomial SkewPolynomial Multiplicative JonesRec.Ore PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r : ℕ}
  {φ : PolyTower.ring K[X] r →+* F} {q : F}

theorem smul_coefficient_height (hq : q ≠ 0) (hbase : TowerBaseHeight.Bounded r φ q B)
    (p : QPolynomial (F) q) (D H n : ℕ)
    (hp : ((QPolynomial.ofPoly q).symm p).natDegree ≤ D)
    (hH : ∀ k, TowerBaseHeight.Bounded r φ (((QPolynomial.ofPoly q).symm p).coeff k) H) :
    ∀ k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (ofAdd n • p)).coeff k) (H+n*D*B) := by
  induction n generalizing p H with
  | zero => simpa using hH
  | succ n ih =>
    have hp1 : ((QPolynomial.ofPoly q).symm (ofAdd 1 • p)).natDegree ≤ D :=
      (smul_natDegree_le q 1 p).trans hp
    have hh1 : ∀ k, TowerBaseHeight.Bounded r φ
        (((QPolynomial.ofPoly q).symm (ofAdd 1 • p)).coeff k) (H+D*B) := by
      intro k
      have he : ((QPolynomial.ofPoly q).symm (ofAdd 1 • p)).coeff k =
          (((QPolynomial.ofPoly q).symm p).coeff k)*q^k := by
        obtain ⟨p,rfl⟩ := (QPolynomial.ofPoly q).surjective p
        rw [QPolynomial.smul_one q hq]
        simp only [RingEquiv.symm_apply_apply,Polynomial.comp_C_mul_X_coeff]
      rw [he]
      by_cases hk : k ≤ D
      · exact TowerBaseHeight.mono (TowerBaseHeight.mul (hH k) (TowerBaseHeight.pow_bound hbase k))
          (Nat.add_le_add_left (Nat.mul_le_mul_right B hk) H)
      · have hz : (((QPolynomial.ofPoly q).symm p).coeff k) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
        rw [hz,zero_mul]
        exact TowerBaseHeight.mono (TowerBaseHeight.zero r φ) (Nat.zero_le _)
    rw [show ofAdd (n+1) = ofAdd n*ofAdd 1 by rw [← ofAdd_add],mul_smul]
    have hh := ih (ofAdd 1 • p) (H+D*B) hp1 hh1
    simpa only [Nat.succ_mul,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

/-- Coefficient-space dependence for genuine rational-A, polynomial-Q Ore
operators. All denominators are cleared internally and all remaining
coefficient heights are bounded; no polynomial lifts or relation are inputs. -/
theorem exists_height_bounded_polynomial_skew_relation {ι : Type*} [Fintype ι]
    (hφ : Function.Injective φ)
    (fam : ι → Op q) (d : ℕ) (hord : ∀ i, OrdLT (fam i) d)
    (hcard : d < Fintype.card ι) (D H : ℕ)
    (hD : ∀ i j, ((QPolynomial.ofPoly q).symm ((fam i).coeff j)).natDegree ≤ D)
    (hH : ∀ i j k, TowerBaseHeight.Bounded r φ
      ((((QPolynomial.ofPoly q).symm ((fam i).coeff j)).coeff k)) H) :
    ∃ c : ι → (F)[X], (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ Fintype.card ι*D) ∧
      (∀ i k, TowerBaseHeight.Bounded r φ ((c i).coeff k)
        ((Fintype.card ι*(Fintype.card ι*D+1))*(d*Fintype.card ι*(D+1)*H))) ∧
      ∑ i, QPolynomial.ofPoly q (c i) • fam i = 0 := by
  classical
  let mat : Matrix (Fin d) ι F[X] := fun j i => (QPolynomial.ofPoly q).symm ((fam i).coeff j.val)
  obtain ⟨c,hc,hcD,hcH,hcr⟩ := TowerBoundedKernel.exists_bounded_kernel φ hφ mat
    (by simpa using hcard) D H (fun j i => hD i j.val) (fun j i k => hH i j.val k.val)
  refine ⟨c,hc,hcD,?_,?_⟩
  · simpa only [Fintype.card_fin] using hcH
  · apply SkewPolynomial.ext_iff.mpr
    intro j
    simp only [coefficient_sum,coefficient_scalar,SkewPolynomial.coeff_zero]
    by_cases hj : j < d
    · have hh := congrArg (QPolynomial.ofPoly q) (hcr ⟨j,hj⟩)
      simpa only [map_sum,map_mul,map_zero,mat,RingEquiv.apply_symm_apply,mul_comm] using hh
    · simp only [hord _ j (by omega),mul_zero,Finset.sum_const_zero]

/-- Actual rational-coefficient common-multiple multiplier budget. Shifted
coefficient heights and common denominators are derived internally. -/
def commonMultiplierHeight (m n D H B : ℕ) : ℕ :=
  ((m+n+2)*((m+n+2)*D+1))*
    ((m+n+1)*(m+n+2)*(D+1)*(H+(m+n)*D*B))

theorem exists_height_bounded_common_left_multipliers
    (hφ : Function.Injective φ)
    (hq : q ≠ 0) (hbase : TowerBaseHeight.Bounded r φ q B)
    (P Q : Op q) (m n D H : ℕ) (hP : ExactOrd P m) (hQ : ExactOrd Q n)
    (hPD : CoeffQBound P D) (hQD : CoeffQBound Q D)
    (hPH : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (P.coeff j)).coeff k) H)
    (hQH : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (Q.coeff j)).coeff k) H) :
    ∃ u : Fin (n+1) → (F)[X], ∃ v : Fin (m+1) → (F)[X],
      (∀ i, (u i).natDegree ≤ (m+n+2)*D) ∧
      (∀ i, (v i).natDegree ≤ (m+n+2)*D) ∧
      (∀ i k, TowerBaseHeight.Bounded r φ ((u i).coeff k) (commonMultiplierHeight m n D H B)) ∧
      (∀ i k, TowerBaseHeight.Bounded r φ ((v i).coeff k) (commonMultiplierHeight m n D H B)) ∧
      ofCoefficients q u ≠ 0 ∧ ofCoefficients q v ≠ 0 ∧
      ofCoefficients q u*P=ofCoefficients q v*Q := by
  classical
  let fam : Fin (n+1) ⊕ Fin (m+1) → Op q :=
    Sum.elim (fun i => SkewPolynomial.monomial i.val 1*P)
      (fun i => SkewPolynomial.monomial i.val 1*Q)
  have hord : ∀ i, OrdLT (fam i) (m+n+1) := by
    intro i
    rcases i with i | i
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:QPolynomial (F) q)).mul hP.1).mono (by omega)
    · exact ((ordLT_monomial (Nat.lt_succ_self i.val) (1:QPolynomial (F) q)).mul hQ.1).mono (by omega)
  have hfd : ∀ i j, ((QPolynomial.ofPoly q).symm ((fam i).coeff j)).natDegree ≤ D := by
    intro i
    rcases i with i | i
    · exact hPD.monomial_mul P i.val
    · exact hQD.monomial_mul Q i.val
  have hfh : ∀ i j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm ((fam i).coeff j)).coeff k) (H+(m+n)*D*B) := by
    intro i j k
    rcases i with i | i
    · dsimp only [fam,Sum.elim_inl]
      rw [JonesRec.Ore.coeff_monomial_mul]
      split_ifs
      · simp only [one_mul]
        exact TowerBaseHeight.mono (smul_coefficient_height hq hbase (P.coeff (j-i.val))
          D H i.val (hPD _) (hPH _) k) (by
            have hi : i.val ≤ m+n := by have := i.isLt; omega
            exact Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.mul_le_mul_right D hi)) H)
      · simp only [map_zero,Polynomial.coeff_zero]
        exact TowerBaseHeight.mono (TowerBaseHeight.zero r φ) (Nat.zero_le _)
    · dsimp only [fam,Sum.elim_inr]
      rw [JonesRec.Ore.coeff_monomial_mul]
      split_ifs
      · simp only [one_mul]
        exact TowerBaseHeight.mono (smul_coefficient_height hq hbase (Q.coeff (j-i.val))
          D H i.val (hQD _) (hQH _) k) (by
            have hi : i.val ≤ m+n := by have := i.isLt; omega
            exact Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.mul_le_mul_right D hi)) H)
      · simp only [map_zero,Polynomial.coeff_zero]
        exact TowerBaseHeight.mono (TowerBaseHeight.zero r φ) (Nat.zero_le _)
  obtain ⟨c,hc,hcD,hcH,hcr⟩ := exists_height_bounded_polynomial_skew_relation hφ
    fam (m+n+1) hord (by simp; omega) D (H+(m+n)*D*B) hfd hfh
  let U : Op q := ofCoefficients q (fun i : Fin (n+1) => c (.inl i))
  let W : Op q := ofCoefficients q (fun i : Fin (m+1) => c (.inr i))
  have he : U*P+W*Q=0 := by
    simpa only [Fintype.sum_sum_type,fam,Sum.elim_inl,Sum.elim_inr,
      scalar_monomial_mul,U,W,ofCoefficients,Finset.sum_mul] using hcr
  have hPn : P ≠ 0 := by intro hh; exact hP.2 (by simp [hh])
  have hQn : Q ≠ 0 := by intro hh; exact hQ.2 (by simp [hh])
  have hU : U ≠ 0 := by
    intro hu
    have hw : W=0 := by
      by_contra hw
      exact polynomial_mul_ne_zero hw hQn (by simpa [hu] using he)
    obtain ⟨i,hi⟩ := hc
    rcases i with i | i
    · apply hi
      apply (QPolynomial.ofPoly q).injective
      have hh := congrArg (fun z : Op q => z.coeff i.val) hu
      simpa only [U,ofCoefficients,coefficient_sum_fin_monomial,SkewPolynomial.coeff_zero,map_zero] using hh
    · apply hi
      apply (QPolynomial.ofPoly q).injective
      have hh := congrArg (fun z : Op q => z.coeff i.val) hw
      simpa only [W,ofCoefficients,coefficient_sum_fin_monomial,SkewPolynomial.coeff_zero,map_zero] using hh
  have hW : W ≠ 0 := by
    intro hw
    exact polynomial_mul_ne_zero hU hPn (by simpa [hw] using he)
  refine ⟨(fun i => c (.inl i)),(fun i => -c (.inr i)),?_,?_,?_,?_,hU,?_,?_⟩
  · intro i
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcD (.inl i)
  · intro i
    simpa only [Polynomial.natDegree_neg,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcD (.inr i)
  · intro i k
    simpa only [commonMultiplierHeight,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hcH (.inl i) k
  · intro i k
    simpa only [Polynomial.coeff_neg,commonMultiplierHeight,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using TowerBaseHeight.neg (hcH (.inr i) k)
  · have heq : ofCoefficients q (fun i : Fin (m+1) => -c (.inr i)) = -W := by
      simp only [ofCoefficients,map_neg,Finset.sum_neg_distrib,W]
    rw [heq]
    exact neg_ne_zero.mpr hW
  · have heq : ofCoefficients q (fun i : Fin (m+1) => -c (.inr i)) = -W := by
      simp only [ofCoefficients,map_neg,Finset.sum_neg_distrib,W]
    rw [heq,neg_mul]
    exact eq_neg_of_add_eq_zero_left he
/-- Coefficient height under polynomial multiplication, including the finite
convolution cost rather than incorrectly taking a maximum of heights. -/
theorem polynomial_product_coefficient_height
    (p z : (F)[X]) (D E H J : ℕ)
    (hp : p.natDegree ≤ D) (hz : z.natDegree ≤ E)
    (hH : ∀ k, TowerBaseHeight.Bounded r φ (p.coeff k) H)
    (hJ : ∀ k, TowerBaseHeight.Bounded r φ (z.coeff k) J) :
    ∀ k, TowerBaseHeight.Bounded r φ ((p*z).coeff k) ((D+E+1)*(H+J)) := by
  intro k
  by_cases hk : k ≤ D+E
  · rw [Polynomial.coeff_mul]
    have hh := TowerBaseHeight.sum (Finset.HasAntidiagonal.antidiagonal k)
      (fun ij => p.coeff ij.1*z.coeff ij.2) (fun _ => H+J)
      (fun ij _ => TowerBaseHeight.mul (hH ij.1) (hJ ij.2))
    apply TowerBaseHeight.mono hh
    simp only [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right (H+J) (by omega)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hz)) (by omega))]
    exact TowerBaseHeight.mono (TowerBaseHeight.zero r φ) (Nat.zero_le _)

/-- Rational base-coefficient height of Ore products. This is the quantitative
homogenization step once the lower-dimensional boundary has been proved. -/
theorem ore_product_coefficient_height
    (hq : q ≠ 0) (hbase : TowerBaseHeight.Bounded r φ q B)
    (P Q : Op q) (m n D E H J : ℕ)
    (hPm : OrdLT P (m+1)) (hQn : OrdLT Q (n+1))
    (hPD : CoeffQBound P D) (hQE : CoeffQBound Q E)
    (hPH : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (P.coeff j)).coeff k) H)
    (hQJ : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (Q.coeff j)).coeff k) J) :
    ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm ((P*Q).coeff j)).coeff k)
      ((m+n+1)*((D+E+1)*(H+J+(m+n)*E*B))) := by
  intro j k
  by_cases hj : j ≤ m+n
  · rw [JonesRec.Ore.coeff_mul,map_sum,Polynomial.finsetSum_coeff]
    have hh := TowerBaseHeight.sum (Finset.range (j+1))
      (fun i => (((QPolynomial.ofPoly q).symm
        (P.coeff i*(ofAdd i • Q.coeff (j-i)))).coeff k))
      (fun _ => (D+E+1)*(H+J+(m+n)*E*B)) (by
        intro i hi
        rw [map_mul]
        have hshift := smul_coefficient_height hq hbase (Q.coeff (j-i))
          E J i (hQE _) (hQJ _)
        have hs' : ∀ k, TowerBaseHeight.Bounded r φ
            (((QPolynomial.ofPoly q).symm (ofAdd i • Q.coeff (j-i))).coeff k)
            (J+(m+n)*E*B) := by
          intro k
          apply TowerBaseHeight.mono (hshift k)
          have hi' : i ≤ m+n := by have := Finset.mem_range.mp hi; omega
          exact Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.mul_le_mul_right E hi')) J
        have hout := polynomial_product_coefficient_height _ _ D E H (J+(m+n)*E*B)
          (hPD i) ((smul_natDegree_le q i _).trans (hQE _)) (hPH i) hs' k
        simpa only [Nat.add_assoc] using hout)
    apply TowerBaseHeight.mono hh
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hord : OrdLT (P*Q) (m+n+1) := (hPm.mul hQn).mono (by omega)
    rw [hord j (by omega),map_zero,Polynomial.coeff_zero]
    exact TowerBaseHeight.mono (TowerBaseHeight.zero r φ) (Nat.zero_le _)

theorem ofCoefficients_coefficient_height {d : ℕ}
    (c : Fin d → (F)[X]) (H : ℕ)
    (hc : ∀ i k, TowerBaseHeight.Bounded r φ ((c i).coeff k) H) :
    ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm ((ofCoefficients q c).coeff j)).coeff k) H := by
  intro j k
  by_cases hj : j < d
  · have hh := coefficient_sum_fin_monomial d
      (fun i => QPolynomial.ofPoly q (c i)) ⟨j,hj⟩
    change (ofCoefficients q c).coeff j = _ at hh
    rw [hh,RingEquiv.symm_apply_apply]
    exact hc ⟨j,hj⟩ k
  · rw [ofCoefficients_ordLT q c j (by omega),map_zero,Polynomial.coeff_zero]
    exact TowerBaseHeight.mono (TowerBaseHeight.zero r φ) (Nat.zero_le _)

def commonMultipleHeight (m n D H B : ℕ) : ℕ :=
  (m+n+1)*(((m+n+2)*D+D+1)*
    (commonMultiplierHeight m n D H B+H+(m+n)*D*B))

/-- Simultaneous E/Q/A budget for a genuine common left multiple over rational
base coefficients. The result can be iterated in finite-boundary induction. -/
theorem exists_height_bounded_common_left_multiple
    (hφ : Function.Injective φ)
    (hq : q ≠ 0) (hbase : TowerBaseHeight.Bounded r φ q B)
    (P Q : Op q) (m n D H : ℕ) (hP : ExactOrd P m) (hQ : ExactOrd Q n)
    (hPD : CoeffQBound P D) (hQD : CoeffQBound Q D)
    (hPH : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (P.coeff j)).coeff k) H)
    (hQH : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (Q.coeff j)).coeff k) H) :
    ∃ T : Op q, T ≠ 0 ∧ OrdLT T (m+n+1) ∧
      CoeffQBound T ((m+n+2)*D+D) ∧
      (∀ j k, TowerBaseHeight.Bounded r φ
        (((QPolynomial.ofPoly q).symm (T.coeff j)).coeff k)
        (commonMultipleHeight m n D H B)) ∧
      ∃ U V : Op q, U*P=T ∧ V*Q=T := by
  obtain ⟨u,v,huD,hvD,huH,hvH,hu,hv,he⟩ :=
    exists_height_bounded_common_left_multipliers hφ hq hbase P Q m n D H hP hQ hPD hQD hPH hQH
  let U := ofCoefficients q u
  let V := ofCoefficients q v
  have hPn : P ≠ 0 := by intro hh; exact hP.2 (by simp [hh])
  have hUo : OrdLT U (n+1) := ofCoefficients_ordLT q u
  have hUD : CoeffQBound U ((m+n+2)*D) := ofCoefficients_CoeffQBound q u huD
  have hUH := ofCoefficients_coefficient_height (q:=q) u _ huH
  refine ⟨U*P,polynomial_mul_ne_zero hu hPn,?_,hUD.mul hPD,?_,U,V,rfl,he.symm⟩
  · exact (hUo.mul hP.1).mono (by omega)
  · intro j k
    have hh := ore_product_coefficient_height hq hbase U P n m ((m+n+2)*D) D
      (commonMultiplierHeight m n D H B) H hUo hP.1 hUD hPD hUH hPH j k
    simpa only [commonMultipleHeight,Nat.add_comm n m] using hh
theorem commonMultipleHeight_mono {m n m' n' D H B : ℕ}
    (hm : m ≤ m') (hn : n ≤ n') :
    commonMultipleHeight m n D H B ≤ commonMultipleHeight m' n' D H B := by
  unfold commonMultipleHeight commonMultiplierHeight
  gcongr

theorem exists_height_bounded_common_left_multiple_of_order_bounds
    (hφ : Function.Injective φ)
    (hq : q ≠ 0) (hbase : TowerBaseHeight.Bounded r φ q B)
    (P Q : Op q) (m n D H : ℕ) (hPn : P ≠ 0) (hQn : Q ≠ 0)
    (hP : OrdLT P (m+1)) (hQ : OrdLT Q (n+1))
    (hPD : CoeffQBound P D) (hQD : CoeffQBound Q D)
    (hPH : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (P.coeff j)).coeff k) H)
    (hQH : ∀ j k, TowerBaseHeight.Bounded r φ
      (((QPolynomial.ofPoly q).symm (Q.coeff j)).coeff k) H) :
    ∃ T : Op q, T ≠ 0 ∧ OrdLT T (m+n+1) ∧
      CoeffQBound T ((m+n+2)*D+D) ∧
      (∀ j k, TowerBaseHeight.Bounded r φ
        (((QPolynomial.ofPoly q).symm (T.coeff j)).coeff k)
        (commonMultipleHeight m n D H B)) ∧
      ∃ U V : Op q, U*P=T ∧ V*Q=T := by
  obtain ⟨m',hm'⟩ := exists_exactOrd hPn
  obtain ⟨n',hn'⟩ := exists_exactOrd hQn
  have hm : m' ≤ m := by
    by_contra hh
    exact hm'.2 (hP _ (by omega))
  have hn : n' ≤ n := by
    by_contra hh
    exact hn'.2 (hQ _ (by omega))
  obtain ⟨T,hT,hTo,hTD,hTH,he⟩ := exists_height_bounded_common_left_multiple hφ
    hq hbase P Q m' n' D H hm' hn' hPD hQD hPH hQH
  refine ⟨T,hT,hTo.mono (by omega),?_,?_,he⟩
  · intro j
    exact (hTD j).trans (by gcongr)
  · intro j k
    exact TowerBaseHeight.mono (hTH j k) (commonMultipleHeight_mono hm hn)
end
end JonesRec.Holonomic.TowerOre
#print axioms JonesRec.Holonomic.TowerOre.exists_height_bounded_common_left_multiple_of_order_bounds
