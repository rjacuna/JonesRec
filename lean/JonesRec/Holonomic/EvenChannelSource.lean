import JonesRec.Holonomic.StandardCupSource
import JonesRec.QSeries.RacahNewtonFactorialTerm

/-! Even-channel twist, loop and finite-range identities for the 8_11 formula. -/
namespace JonesRec.Holonomic.EvenChannelSource
open Engine Engine.Plat QSeries QSeries.RacahNewton
open scoped Classical
variable {K : Type*} [Field K]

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

theorem loop_even (A : K) (j : ℕ) : loop A (2*j) = qn (A^2) (2*(j : ℤ)+1) := by
  rw [Table.engine_loop_eq,pow_mul]
  norm_num only [neg_one_sq,one_pow,one_mul]
  congr 1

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

end JonesRec.Holonomic.EvenChannelSource
