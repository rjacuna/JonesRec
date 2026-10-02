import JonesRec.TL.ProjectedCupSlide
import JonesRec.Engine.TerminalChannel
/-! Exact terminal crossing sums in the source compiler notation. -/
namespace JonesRec.Engine
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K]
theorem tet_equal_outer_swap (A : K) (n i j : ℕ) :
    tet A n n i n n j = tet A n n j n n i := by
  simp only [tet,List.foldl_cons,List.foldl_nil,Nat.zero_max,max_self]
  have ha : (n+n+i+j)/2 = (n+n+j+i)/2 := by omega
  rw [ha]
  have hm : max (max ((n+n+i)/2) ((n+n+j)/2)) ((n+n+j)/2) =
      max (max ((n+n+j)/2) ((n+n+i)/2)) ((n+n+i)/2) := by
    omega
  rw [hm]
  have hp (f : ℕ → K) :
      (List.map f [(n+n+i)/2,(n+n+i)/2,(n+n+j)/2,(n+n+j)/2]).prod =
      (List.map f [(n+n+j)/2,(n+n+j)/2,(n+n+i)/2,(n+n+i)/2]).prod := by
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  have hz : (List.map (fun v => (qfact A v)⁻¹) [n,n,n,n,i,j]).prod =
      (List.map (fun v => (qfact A v)⁻¹) [n,n,n,n,j,i]).prod := by
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  simp_rw [hp]
  rw [hz]
/-- Explicit inverse recoupling coefficient equals the engine metric expression. -/
theorem terminal_inverse (A : K) (n e : ℕ) (he : adm n n e = true)
    (ht : theta A n n e ≠ 0) (hl : loop A e ≠ 0) :
    Plat.wE A n n n e * recouple A n n 0 n n e * Plat.dY A n n n 0 =
      recouple A n n e n n 0 := by
  have h0 : adm n n 0 = true := by
    simp only [adm,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    omega
  unfold Plat.wE Plat.dY recouple
  simp only [he,h0,Bool.true_and,ite_true]
  rw [tet_equal_outer_swap A n 0 e,Table.engine_theta_swap A n e n,
    engine_theta_cyc A 0 n n]
  field_simp
/-- Terminal crossing sum in exactly the compiler's two-recoupling form. -/
theorem terminal_sum (A : K) (hA : A ≠ 0) (n y : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 4*n+2 → qint A k ≠ 0)
    (hy : y ∈ Plat.chY n n n) :
    ((Plat.chE n n n).map fun e => recouple A n n y n n e * twist A n n e true *
      recouple A n n e n n 0).sum = recouple A n n y n n 0 / twist A n n y true := by
  rw [← TLC.terminal_blk_of_qint A hA n y hq hy]
  unfold Plat.blk
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have hE := Plat.mem_chE.mp he
  have hadm : adm n n e = true := by
    rw [adm_iff]
    omega
  have ht : theta A n n e ≠ 0 :=
    engine_theta_ne_zero A hq ⟨by omega,by omega,by omega,by omega⟩ (by omega)
  have hl : loop A e ≠ 0 := by
    unfold loop
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (hq (e+1) (by omega) (by omega))
  rw [← terminal_inverse A n e hadm ht hl]
  ring
#print axioms terminal_sum
#print axioms terminal_inverse
#print axioms tet_equal_outer_swap
end JonesRec.Engine
