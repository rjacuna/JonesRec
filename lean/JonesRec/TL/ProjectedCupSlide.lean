import JonesRec.TL.CupSlide
import JonesRec.TL.BraidRep
import JonesRec.TL.Plat.Comb
import JonesRec.TL.MatchDagger
/-! Projected cup slides and the terminal column of the recoupling crossing
matrix. Diagram naturality, projector identities, and coefficient uniqueness
prove the scalar formula at every color. No guessed sequence recurrence or
finite-window condition is used. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K) {B : K}
set_option maxHeartbeats 1000000
/-- A strand sweep commutes with a disjoint color projector. -/
theorem sOver_fsh_disjoint (N k b p c : ℕ)
    (h : k+b+1 ≤ p ∨ p+c ≤ k) :
    T.sOver B N k b * T.fsh N p c = T.fsh N p c * T.sOver B N k b := by
  induction b with
  | zero => simp only [sOver,one_mul,mul_one]
  | succ b ih =>
    rw [sOver,mul_assoc,ih (by omega),← mul_assoc,
      T.X_fsh_comm N p c (k+b+1) (by omega),mul_assoc]

/-- A cabled crossing commutes with a disjoint color projector. -/
theorem Xab_fsh_disjoint (N k a b p c : ℕ)
    (h : k+a+b ≤ p ∨ p+c ≤ k) :
    T.Xab B N k a b * T.fsh N p c = T.fsh N p c * T.Xab B N k a b := by
  induction a with
  | zero => simp only [Xab,one_mul,mul_one]
  | succ a ih =>
    rw [Xab_succ,mul_assoc,T.sOver_fsh_disjoint N (k+a) b p c (by omega),
      ← mul_assoc,ih (by omega),mul_assoc]

/-- Equal colors make the total three-cable projector invariant under either crossing. -/
theorem crossing_Pout (hB : B ≠ 0) (hδ : HδB T B) (n k : ℕ) (hk : k=0 ∨ k=n) :
    T.Xab B (n+n+n) k n n * T.Pout n n = T.Pout n n * T.Xab B (n+n+n) k n n := by
  have hp : T.Pout n n = T.fsh (n+n+n) 0 n *
      (T.fsh (n+n+n) n n * T.fsh (n+n+n) (n+n) n) := by
    rw [Pout,T.wrn_ff _ _ _ _ le_rfl,ff,T.f_eq_fsh_zero,mul_assoc]
  let F0 := T.fsh (n+n+n) 0 n
  let F1 := T.fsh (n+n+n) n n
  let F2 := T.fsh (n+n+n) (n+n) n
  rw [hp]
  rcases hk with hk | hk
  · subst k
    let X := T.Xab B (n+n+n) 0 n n
    have h0 : X*F0=F1*X := by simpa only [X,F0,F1,Nat.zero_add] using T.Xab_fsh_left hB hδ (n+n+n) 0 n n (by omega)
    have h1 : X*F1=F0*X := by simpa only [X,F0,F1,Nat.zero_add] using T.Xab_fsh_right hB hδ (n+n+n) 0 n n (by omega)
    have h2 : X*F2=F2*X := T.Xab_fsh_disjoint _ _ _ _ _ _ (Or.inl (by omega))
    have hf : F0*F1=F1*F0 := T.fsh_comm_fsh _ _ _ _ _ (by omega) (by omega)
    change X*(F0*(F1*F2))=(F0*(F1*F2))*X
    calc
      _ = (X*F0)*F1*F2 := by simp only [mul_assoc]
      _ = F1*(X*F1)*F2 := by rw [h0]; simp only [mul_assoc]
      _ = F1*F0*(X*F2) := by rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [h2,← hf]; simp only [mul_assoc]
  · rw [hk]
    let X := T.Xab B (n+n+n) n n n
    have h0 : X*F0=F0*X := T.Xab_fsh_disjoint (n+n+n) n n n 0 n (Or.inr (by omega))
    have h1 : X*F1=F2*X := T.Xab_fsh_left hB hδ (n+n+n) n n n (by omega)
    have h2 : X*F2=F1*X := T.Xab_fsh_right hB hδ (n+n+n) n n n (by omega)
    have hf : F1*F2=F2*F1 := T.fsh_comm_fsh _ _ _ _ _ (by omega) (by omega)
    change X*(F0*(F1*F2))=(F0*(F1*F2))*X
    calc
      _ = (X*F0)*F1*F2 := by simp only [mul_assoc]
      _ = F0*(X*F1)*F2 := by rw [h0]; simp only [mul_assoc]
      _ = F0*F2*(X*F2) := by rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [h2]; simp only [← mul_assoc,hf,mul_assoc]
/-- Bare color-n cup at either position among three cables, in one fixed type. -/
noncomputable def cableCup (n p : ℕ) : T.Hom n (n+n+n) :=
  T.comp (T.eqH (by omega : n+2*n=n+n+n)) (T.cupsG n p n)

/-- Both color projectors and the incoming projector are explicit. -/
noncomputable def projectedCup (n p : ℕ) : T.Hom n (n+n+n) :=
  T.comp (T.Pout n n) (T.comp (T.cableCup n p) (T.f n n))

theorem cableCup_crossings (hB : B ≠ 0) (hδ : HδB T B) (n : ℕ) :
    T.comp (T.Xab B (n+n+n) 0 n n * T.Xab B (n+n+n) n n n)
      (T.cableCup n 0) = T.cableCup n n := by
  have he :
    T.comp (T.Xab B (n+n+n) 0 n n * T.Xab B (n+n+n) n n n)
      (T.eqH (by omega : n+2*n=n+n+n)) =
    T.comp (T.eqH (by omega : n+2*n=n+n+n))
      (T.Xab B (n+2*n) 0 n n * T.Xab B (n+2*n) n n n) := by
    rw [mul_def,mul_def,T.comp_assoc,T.Xab_eqH,← T.comp_assoc (T.Xab B (n+n+n) 0 n n),T.Xab_eqH,T.comp_assoc]
  unfold cableCup
  rw [← T.comp_assoc,he,T.comp_assoc,T.three_cables_cup_reverse hB hδ n]

/-- Adjacent crossings carry the projected left cup to the projected right cup. -/
theorem projectedCup_crossings (hB : B ≠ 0) (hδ : HδB T B) (n : ℕ) :
    T.comp (T.Xab B (n+n+n) 0 n n * T.Xab B (n+n+n) n n n)
      (T.projectedCup n 0) = T.projectedCup n n := by
  let C := T.Xab B (n+n+n) 0 n n * T.Xab B (n+n+n) n n n
  have hc : C*T.Pout n n=T.Pout n n*C := by
    dsimp [C]
    rw [mul_assoc,T.crossing_Pout hB hδ n n (Or.inr rfl),← mul_assoc,
      T.crossing_Pout hB hδ n 0 (Or.inl rfl),mul_assoc]
  change T.comp C (T.comp (T.Pout n n) (T.comp (T.cableCup n 0) (T.f n n))) =
    T.comp (T.Pout n n) (T.comp (T.cableCup n n) (T.f n n))
  rw [← T.comp_assoc,← mul_def,hc,mul_def,T.comp_assoc,
    ← T.comp_assoc C,T.cableCup_crossings hB hδ n]

/-- The right projected cup is exactly the zero-channel e-tree. -/
theorem projectedCup_right_tree (hδ : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k < n, JW.Δ T.δ k ≠ 0) :
    T.projectedCup n n = T.vE hδ n n n 0 := by
  have hf : T.wrn n (T.wrn n (T.f n n)) = T.f (n+n+n) n := by
    rw [T.wrn_f n n n le_rfl,T.wrn_f (n+n) n n (by omega)]
  have hc := T.cupE_exch n (T.A_le_gen n (T.f_mem_A n n le_rfl))
  rw [hf] at hc
  have hi : T.comp (T.f n n) (T.f n n) = T.f n n := by
    rw [← mul_def]
    exact JW.idem (T.tl n) n le_rfl hΔ
  have hp : T.Pout n n = T.Pnew n n * T.f (n+n+n) n := by
    have h01 := T.fsh_comm_fsh (n+n+n) 0 n n n (by omega) (by omega)
    have h02 := T.fsh_comm_fsh (n+n+n) 0 n (n+n) n (by omega) (by omega)
    rw [Pout,T.wrn_ff _ _ _ _ le_rfl,ff,Pnew,T.f_eq_fsh_zero]
    rw [h01,mul_assoc,h02,← mul_assoc]
  unfold projectedCup
  change T.comp (T.Pout n n) (T.comp (T.cupE n n) (T.f n n)) = _
  rw [hp,mul_def,T.comp_assoc,← T.comp_assoc (T.f (n+n+n) n),← hc,T.comp_assoc,hi,
    T.vE_zero_eq hδ n n hΔ]
  simp only [cupRP,T.comp_assoc]

/-- The degenerate vertex with the zero leg on the left is the incoming projector. -/
theorem Vg_zero_self (n : ℕ) (hΔ : ∀ k < n, JW.Δ T.δ k ≠ 0) :
    T.comp (T.eqH (Nat.zero_add n)) (T.Vg 0 n n) = T.f n n := by
  have h : ∀ M (he : n=M), T.comp (T.eqH he.symm) (T.VgM M 0 n n) = T.f n n := by
    intro M he
    subst he
    rw [T.eqH_self,T.id_comp]
    rw [T.VgM_of_adm 0 n 0 (by omega : n+0=n)
      (by omega : n+0+2*0=n) (by omega) (by omega)]
    exact T.castV_zero n 0 _ _ hΔ
  exact h (0+n) (Nat.zero_add n).symm
/-- Nested cups respect a change of the ambient strand count by equality. -/
theorem cupsG_eqH {C C' : ℕ} (h : C=C') (q m : ℕ) :
    T.comp (T.eqH (congrArg (fun C => C+2*m) h)) (T.cupsG C q m) =
    T.comp (T.cupsG C' q m) (T.eqH h) := by
  subst h
  simp only [T.eqH_self,T.id_comp,T.comp_id]

/-- The zero-channel left vertex, padded by the third cable. -/
theorem left_vertex_cup (n : ℕ) :
    T.wrn n (T.Vg n n 0) = T.comp
      (T.comp (T.ff (n+n+n) n n) (T.cableCup n 0)) (T.eqH (Nat.zero_add n)) := by
  have hv : T.Vg n n 0 = T.comp (T.eqH (by omega : 0+2*n=n+n)) (T.PV 0 0 n n n 0) := by
    show T.VgM (n+n) n n 0 = _
    rw [T.VgM_of_adm n 0 0 (by omega : 0+0=0)
      (by omega : 0+0+2*n=n+n) (by omega) (by omega),T.castV_PV (x := n) (y := n) _ _ (by omega) (by omega)]
  rw [hv,T.wrn_comp,T.wrn_eqH,T.wrn_PV 0 0 n n n 0 n (by omega) (by omega) (by omega)]
  unfold PV cableCup
  have hz : T.f (0+n) 0 = T.id (0+n) := JW.f_zero _
  rw [hz,T.comp_id]
  simp only [Nat.zero_add,T.eqH_comp_eqH_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.ff _ _ _),T.eqH_ff,T.comp_assoc]
  simp only [T.comp_assoc]
  congr 1
  rw [← T.cupsG_eqH (Nat.zero_add n) 0 n,← T.comp_assoc,T.eqH_comp_eqH]

/-- The left projected cup is exactly the zero-channel y-tree. -/
theorem projectedCup_left_tree (n : ℕ)
    (hΔ : ∀ k ≤ n+n+n, JW.Δ T.δ k ≠ 0) :
    T.projectedCup n 0 = T.vY n n n 0 := by
  have hz : ∀ k < n, JW.Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  have hy : T.vY n n n 0 =
      T.comp (T.ff (n+n+n) n n) (T.comp (T.cableCup n 0) (T.f n n)) := by
    rw [vY,T.left_vertex_cup,T.comp_assoc,T.Vg_zero_self n hz,T.comp_assoc]
  have hi : T.comp (T.f n n) (T.f n n) = T.f n n := by
    rw [← mul_def]
    exact JW.idem (T.tl n) n le_rfl hz
  have hc := T.wrn_fsh n (T.A_le_gen (n+n) (T.ff_mem_A (n+n) n n le_rfl))
  rw [T.wrn_ff _ _ _ _ le_rfl,← mul_def,← mul_def] at hc
  have ha : T.Pout n n*T.ff (n+n+n) n n = T.Pout n n := by
    rw [Pout,T.wrn_ff _ _ _ _ le_rfl,mul_assoc,← hc,← mul_assoc,
      T.ff_idem (n+n+n) n n (by omega) hz hz]
  have hs := T.sw_vY n n n 0 hΔ hz (by omega)
  change T.comp (T.Pout n n) (T.comp (T.vY n n n 0) (T.f n n)) = T.vY n n n 0 at hs
  rw [hy,T.comp_assoc,T.comp_assoc,hi,← T.comp_assoc (T.Pout n n),← mul_def,ha] at hs
  rw [← hy] at hs
  exact hs

/-- Actual recoupling trees satisfy the cup-slide identity at every color. -/
theorem zero_tree_crossings (hB : B ≠ 0) (hδ : HδB T B) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n+n+n, JW.Δ T.δ k ≠ 0) :
    T.comp (T.Xab B (n+n+n) 0 n n * T.Xab B (n+n+n) n n n)
      (T.vY n n n 0) = T.vE hδ0 n n n 0 := by
  rw [← T.projectedCup_left_tree n hΔ]
  rw [T.projectedCup_crossings hB hδ n,T.projectedCup_right_tree hδ0 n
    (fun k hk => hΔ k (by omega))]

/-- The crossing matrix is symmetric after multiplying by the channel metric. -/
theorem genBlock_balance (A : K) (x n z : ℕ) (pos : Bool)
    (i j : Fin (Engine.Plat.chY x n z).length) :
    genBlock A x n z pos i j * famD A x n z i =
      genBlock A x n z pos j i * famD A x n z j := by
  unfold genBlock
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Scalar coefficients extracted from the actual projected cup-slide identity. -/
theorem zero_tree_coefficients (D : Dagger T) (hδ0 : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδA : HδB T A) (n : ℕ)
    (hΔ : ∀ k ≤ n+n+n+n, JW.Δ T.δ k ≠ 0)
    (i0 : Fin (Engine.Plat.chY n n n).length) (hi0 : (Engine.Plat.chY n n n).get i0=0)
    (k0 : Fin (Engine.Plat.chE n n n).length) (hk0 : (Engine.Plat.chE n n n).get k0=0)
    (i : Fin (Engine.Plat.chY n n n).length) :
    genBlock A n n n true i0 i * Engine.twist A n n ((Engine.Plat.chY n n n).get i) true =
      famG A n n n k0 * famU A n n n i k0 * famD A n n n i := by
  let M := T.movesG D hδ0 A hA h4 hδA n n n hΔ
  have h := T.zero_tree_crossings hA hδA hδ0 n (fun k hk => hΔ k (by omega))
  have he : T.vY n n n 0 = T.vY n n n ((Engine.Plat.chY n n n).get i0) := by rw [hi0]
  rw [he,mul_def,T.comp_assoc] at h
  have hx := T.crossX_vY D hδ0 A hA h4 hδA n n n hΔ true i0
  simp only [if_true] at hx
  rw [hx,T.comp_fsum] at h
  have hd (y : ℕ) := T.sigma1_vY hA hδA n n y (fun k hk => hΔ k (by omega))
  simp_rw [T.comp_smul_right,hd,smul_smul] at h
  have hv : M.vE k0 = ∑ j, (genBlock A n n n true i0 j *
      Engine.twist A n n ((Engine.Plat.chY n n n).get j) true) • M.vY j := by
    apply Subtype.ext
    simp only [Submodule.coe_sum,Submodule.coe_smul]
    change T.vE hδ0 n n n ((Engine.Plat.chE n n n).get k0) = _
    rw [hk0]
    exact h.symm
  have hc := KL.coeff_Y M hv i
  change genBlock A n n n true i0 i * Engine.twist A n n ((Engine.Plat.chY n n n).get i) true =
    KL.sixj' M k0 i at hc
  rw [T.sixj'_movesG D hδ0 A hA h4 hδA n n n hΔ k0 i] at hc
  exact hc

/-- The terminal column identity before cancellation of the nonzero metric. -/
theorem terminal_column_metric (D : Dagger T) (hδ0 : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδA : HδB T A) (n : ℕ)
    (hΔ : ∀ k ≤ n+n+n+n, JW.Δ T.δ k ≠ 0)
    (i0 : Fin (Engine.Plat.chY n n n).length) (hi0 : (Engine.Plat.chY n n n).get i0=0)
    (k0 : Fin (Engine.Plat.chE n n n).length) (hk0 : (Engine.Plat.chE n n n).get k0=0)
    (i : Fin (Engine.Plat.chY n n n).length) :
    genBlock A n n n true i i0 * Engine.twist A n n ((Engine.Plat.chY n n n).get i) true *
      famD A n n n i =
    famG A n n n k0 * famU A n n n i k0 * famD A n n n i * famD A n n n i0 := by
  have h := T.zero_tree_coefficients D hδ0 A hA h4 hδA n hΔ i0 hi0 k0 hk0 i
  have hb := genBlock_balance A n n n true i i0
  calc
    _ = (genBlock A n n n true i i0 * famD A n n n i) *
        Engine.twist A n n ((Engine.Plat.chY n n n).get i) true := by ring
    _ = (genBlock A n n n true i0 i * famD A n n n i0) *
        Engine.twist A n n ((Engine.Plat.chY n n n).get i) true := by rw [hb]
    _ = (genBlock A n n n true i0 i *
        Engine.twist A n n ((Engine.Plat.chY n n n).get i) true) * famD A n n n i0 := by ring
    _ = _ := by rw [h]

/-- The terminal crossing column is the zero-channel recoupling column divided
by its crossing eigenvalue. This is derived from diagrams, not a recurrence. -/
theorem terminal_column (D : Dagger T) (hδ0 : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδA : HδB T A) (n : ℕ)
    (hΔ : ∀ k ≤ n+n+n+n, JW.Δ T.δ k ≠ 0)
    (i0 : Fin (Engine.Plat.chY n n n).length) (hi0 : (Engine.Plat.chY n n n).get i0=0)
    (k0 : Fin (Engine.Plat.chE n n n).length) (hk0 : (Engine.Plat.chE n n n).get k0=0)
    (i : Fin (Engine.Plat.chY n n n).length) :
    genBlock A n n n true i i0 = famU A n n n i k0 /
      Engine.twist A n n ((Engine.Plat.chY n n n).get i) true := by
  have hq := qint_ne_zero_of_Δ A hA h4 hδA (L := n+n+n+n+1)
    (fun k hk => hΔ k (by omega))
  have ht : Engine.theta A n n 0 ≠ 0 :=
    engine_theta_ne_zero A hq ⟨by omega,by omega,by omega,by omega⟩ (by omega)
  have hl0 : Engine.loop A 0 = 1 := by
    simp only [Engine.loop,pow_zero,Nat.zero_add,one_mul,Engine.qint,Nat.mul_one]
    exact div_self h4
  have hz : famG A n n n k0 * famD A n n n i0 = 1 := by
    unfold famG famD
    rw [hk0,hi0,hl0,Table.engine_theta_swap A n 0 n,engine_theta_cyc A 0 n n]
    field_simp
  have hy := Engine.Plat.mem_chY.1 (List.get_mem (Engine.Plat.chY n n n) i)
  have hd : famD A n n n i ≠ 0 := by
    unfold famD
    apply div_ne_zero
    · rw [← Δ_eq_loop' A hA h4 hδA]
      exact hΔ _ (by omega)
    · exact mul_ne_zero (engine_theta_ne_zero A hq hy.1 (by omega))
        (engine_theta_ne_zero A hq hy.2 (by omega))
  have hw : Engine.twist A n n ((Engine.Plat.chY n n n).get i) true ≠ 0 := by
    unfold Engine.twist
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (zpow_ne_zero _ hA)
  have h := T.terminal_column_metric D hδ0 A hA h4 hδA n hΔ i0 hi0 k0 hk0 i
  have hr : famG A n n n k0 * famU A n n n i k0 * famD A n n n i * famD A n n n i0 =
      famU A n n n i k0 * famD A n n n i := by
    calc
      _ = (famG A n n n k0 * famD A n n n i0) *
        (famU A n n n i k0 * famD A n n n i) := by ring
      _ = _ := by rw [hz,one_mul]
  rw [hr] at h
  have hc := mul_right_cancel₀ hd h
  exact (eq_div_iff hw).mpr hc

#print axioms terminal_column
#print axioms genBlock_balance
#print axioms terminal_column_metric
#print axioms crossing_Pout
#print axioms cableCup_crossings
#print axioms projectedCup_crossings
#print axioms projectedCup_right_tree
#print axioms Vg_zero_self
#print axioms left_vertex_cup
#print axioms projectedCup_left_tree
#print axioms zero_tree_crossings
#print axioms zero_tree_coefficients
end JonesRec.TLC.TLCat

namespace JonesRec.TLC
variable {K : Type*} [Field K]
/-- The scalar terminal-column identity, with the diagram model discharged. -/
theorem terminal_column_of_qint (A : K) (hA : A ≠ 0) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 4*n+2 → Engine.qint A k ≠ 0)
    (i0 : Fin (Engine.Plat.chY n n n).length) (hi0 : (Engine.Plat.chY n n n).get i0=0)
    (k0 : Fin (Engine.Plat.chE n n n).length) (hk0 : (Engine.Plat.chE n n n).get k0=0)
    (i : Fin (Engine.Plat.chY n n n).length) :
    TLCat.genBlock A n n n true i i0 = TLCat.famU A n n n i k0 /
      Engine.twist A n n ((Engine.Plat.chY n n n).get i) true := by
  let δ : K := -(A^(2 : ℤ)+A^(-2 : ℤ))
  have h4 := h4_of_qint A (hq 1 le_rfl (by omega))
  have hΔ (k : ℕ) (hk : k ≤ n+n+n+n) : JW.Δ δ k ≠ 0 := by
    rw [Δ_eq_loop' A hA h4 rfl,Engine.loop]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (hq (k+1) (by omega) (by omega))
  have hd : δ ≠ 0 := by
    have h : JW.Δ δ 1 ≠ 0 := by
      rw [Δ_eq_loop' A hA h4 rfl,Engine.loop]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (hq 2 (by omega) (by omega))
    simpa only [JW.Δ_one] using h
  exact (Match.matchCat δ).terminal_column (Match.matchDagger δ) hd A hA h4 rfl
    n hΔ i0 hi0 k0 hk0 i
/-- The terminal-column identity in the engine's label notation. -/
theorem terminal_blk_of_qint (A : K) (hA : A ≠ 0) (n y : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 4*n+2 → Engine.qint A k ≠ 0)
    (hy : y ∈ Engine.Plat.chY n n n) :
    Engine.Plat.blk A n n n true y 0 = Engine.recouple A n n y n n 0 /
      Engine.twist A n n y true := by
  have h0 : 0 ∈ Engine.Plat.chY n n n :=
    Engine.Plat.mem_chY.mpr ⟨⟨by omega,by omega,by omega,by omega⟩,
      ⟨by omega,by omega,by omega,by omega⟩⟩
  have he0 : 0 ∈ Engine.Plat.chE n n n :=
    Engine.Plat.mem_chE.mpr ⟨rfl,by omega,⟨by omega,by omega,by omega,by omega⟩⟩
  obtain ⟨i0,hi0⟩ := List.mem_iff_get.mp h0
  obtain ⟨k0,hk0⟩ := List.mem_iff_get.mp he0
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hy
  have h := terminal_column_of_qint A hA n hq i0 hi0 k0 hk0 i
  rw [TLCat.genBlock_eq_blk,hi0,hi] at h
  simpa only [TLCat.famU,hi,hk0] using h

end JonesRec.TLC
#print axioms JonesRec.TLC.terminal_column_of_qint

#print axioms JonesRec.TLC.terminal_blk_of_qint
