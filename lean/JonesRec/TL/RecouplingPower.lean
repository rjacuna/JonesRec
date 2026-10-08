import JonesRec.TL.Plat.RecoupleG
/-! Composition of diagonal actions through the independently verified
recoupling bases. The generic inverse identity gives a squared crossing
matrix using one sum and squared eigenvalues, at all admissible colors. -/
namespace JonesRec.KL
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] {Lab V Y E : Type*}
  [DecidableEq Lab] [AddCommGroup V] [Module K V] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]
  (d : Moves K Lab V Y E)
/-- The inverse recoupling identity in the other multiplication order. -/
theorem sixj'_mul_sixj (e e' : E) :
    ∑ y, sixj' d e y * sixj d y e' = if e=e' then 1 else 0 := by
  have h1 := coeff_E d (c := fun e'' => ∑ y, sixj' d e y * sixj d y e'')
    (v := d.vE e) ?_ e'
  have h2 := coeff_E d (c := fun e'' => if e=e'' then (1 : K) else 0)
    (v := d.vE e) ?_ e'
  · exact h1.trans h2.symm
  · simp [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · conv_lhs => rw [expand' d e]
    simp_rw [expand d,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_smul]

/-- A diagonal action expressed in the recoupling y-basis. -/
def weighted (a : E → K) (y y' : Y) : K :=
  ∑ e, sixj d y e * a e * sixj' d e y'

/-- Consecutive diagonal actions multiply their eigenvalues. -/
theorem weighted_mul (a b : E → K) (y y' : Y) :
    ∑ j, weighted d a y j * weighted d b j y' = weighted d (fun e => a e*b e) y y' := by
  unfold weighted
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e, ∑ f, sixj d y e * a e *
      (∑ j, sixj' d e j * sixj d j f) * b f * sixj' d f y' := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f hf
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp_rw [sixj'_mul_sixj]
      simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      apply Finset.sum_congr rfl
      intro e he
      ring
#print axioms sixj'_mul_sixj
#print axioms weighted_mul
end JonesRec.KL

namespace JonesRec.TLC.TLCat
variable {K : Type*} [Field K] (T : TLCat K)
set_option maxHeartbeats 1000000
/-- Forward recoupling coefficients of the concrete block basis. -/
theorem sixj_movesG_eq (D : Dagger T) (hδ0 : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδA : HδB T A) (x n z : ℕ)
    (hΔ : ∀ k ≤ x+n+n+z, JW.Δ T.δ k ≠ 0)
    (i : Fin (Engine.Plat.chY x n z).length) (k : Fin (Engine.Plat.chE x n z).length) :
    KL.sixj (T.movesG D hδ0 A hA h4 hδA x n z hΔ) i k = famU A x n z i k := by
  have hY := Engine.Plat.mem_chY.mp (List.get_mem (Engine.Plat.chY x n z) i)
  have hE := Engine.Plat.mem_chE.mp (List.get_mem (Engine.Plat.chE x n z) k)
  simp only [KL.sixj,movesG,famU]
  unfold Engine.recouple
  rw [if_pos (by simp only [Bool.and_eq_true,Engine.adm_iff]; omega),
    Table.engine_theta_swap A n n _,Table.engine_theta_swap A x _ z]
  ring

/-- Two equal crossings require one recoupling sum with squared twists. -/
theorem genBlock_square (D : Dagger T) (hδ0 : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδA : HδB T A) (x n z : ℕ)
    (hΔ : ∀ k ≤ x+n+n+z, JW.Δ T.δ k ≠ 0) (pos : Bool)
    (i j : Fin (Engine.Plat.chY x n z).length) :
    ∑ h, genBlock A x n z pos i h * genBlock A x n z pos h j =
      ∑ k, famU A x n z i k * (Engine.twist A n n ((Engine.Plat.chE x n z).get k) pos)^2 *
        famG A x n z k * famU A x n z j k * famD A x n z j := by
  let M := T.movesG D hδ0 A hA h4 hδA x n z hΔ
  let tw := fun k => Engine.twist A n n ((Engine.Plat.chE x n z).get k) pos
  have hw (a b : Fin (Engine.Plat.chY x n z).length) :
      genBlock A x n z pos a b = KL.weighted M tw a b := by
    unfold genBlock KL.weighted
    dsimp only [M,tw]
    simp_rw [T.sixj_movesG_eq D hδ0 A hA h4 hδA x n z hΔ,
      T.sixj'_movesG D hδ0 A hA h4 hδA x n z hΔ]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp_rw [hw]
  rw [KL.weighted_mul]
  unfold KL.weighted
  dsimp only [M,tw]
  simp_rw [T.sixj_movesG_eq D hδ0 A hA h4 hδA x n z hΔ,
    T.sixj'_movesG D hδ0 A hA h4 hδA x n z hΔ]
  apply Finset.sum_congr rfl
  intro k hk
  ring
#print axioms sixj_movesG_eq
#print axioms genBlock_square
end JonesRec.TLC.TLCat
