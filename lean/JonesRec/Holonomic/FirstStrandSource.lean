import JonesRec.Holonomic.FourPlatTerminalSource
/-! First-strand scalar action in the actual four-plat source. The
recoupling inverse law and the unique channel for zero left outer color
prove the diagonal matrix entry. Prefix folds retain arbitrary source
states; no annihilator or compact formula is assumed. -/
namespace JonesRec.TLC.TLCat
variable {K : Type*} [Field K] (T : TLCat K)
set_option maxHeartbeats 1000000
/-- With zero left outer color, the crossing has just one e-channel. -/
theorem zero_outer_genBlock (D : Dagger T) (hδ0 : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδA : HδB T A) (n z : ℕ)
    (hΔ : ∀ k ≤ 0+n+n+z, JW.Δ T.δ k ≠ 0) (pos : Bool)
    (i : Fin (Engine.Plat.chY 0 n z).length) :
    genBlock A 0 n z pos i i = Engine.twist A n n z pos := by
  let M := T.movesG D hδ0 A hA h4 hδA 0 n z hΔ
  have hu (k : Fin (Engine.Plat.chE 0 n z).length) :
      KL.sixj M i k = famU A 0 n z i k := by
    have hY := Engine.Plat.mem_chY.mp (List.get_mem (Engine.Plat.chY 0 n z) i)
    have hE := Engine.Plat.mem_chE.mp (List.get_mem (Engine.Plat.chE 0 n z) k)
    simp only [KL.sixj,M,movesG,famU]
    unfold Engine.recouple
    rw [if_pos (by simp only [Bool.and_eq_true,Engine.adm_iff]; omega),
      Table.engine_theta_swap A n n _,Table.engine_theta_swap A 0 _ z]
    ring
  have hi := KL.sixj_mul_sixj' M i i
  simp only [ite_true] at hi
  change (∑ k, KL.sixj M i k * KL.sixj' M k i) = 1 at hi
  simp_rw [hu] at hi
  dsimp only [M] at hi
  simp_rw [T.sixj'_movesG D hδ0 A hA h4 hδA 0 n z hΔ] at hi
  have he (k : Fin (Engine.Plat.chE 0 n z).length) :
      (Engine.Plat.chE 0 n z).get k = z := by
    have h := Engine.Plat.mem_chE.mp (List.get_mem (Engine.Plat.chE 0 n z) k)
    rcases h.2.2 with ⟨_,h1,h2,h3⟩
    omega
  unfold genBlock
  simp_rw [he]
  calc
    _ = Engine.twist A n n z pos *
        ∑ k, famU A 0 n z i k * (famG A 0 n z k * famU A 0 n z i k * famD A 0 n z i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [hi,mul_one]
#print axioms zero_outer_genBlock
end JonesRec.TLC.TLCat

namespace JonesRec.Holonomic.FirstStrand
open Engine Engine.Plat TLC
open scoped Classical

/-- First-strand block in the actual symbolic engine. -/
theorem blk_diagonal (n z : ℕ) (pos : Bool) (hz : z ∈ chY n n n) :
    blk (RatFunc.X : RatFunc ℚ) 0 n z pos n n = twist RatFunc.X n n z pos := by
  let A : RatFunc ℚ := RatFunc.X
  let δ : RatFunc ℚ := -(A^(2 : ℤ)+A^(-2 : ℤ))
  have hA : A ≠ 0 := RatFunc.X_ne_zero
  have h4 := h4_of_qint A (Recon.Specialise.qint_X_ne 1 (by omega))
  have hΔ (k : ℕ) : JW.Δ δ k ≠ 0 := by
    rw [Δ_eq_loop' A hA h4 rfl,loop]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Recon.Specialise.qint_X_ne (k+1) (by omega))
  have hd : δ ≠ 0 := by simpa only [JW.Δ_one] using hΔ 1
  have hn : n ∈ chY 0 n z := by
    apply mem_chY.mpr
    refine ⟨⟨by omega,by omega,by omega,by omega⟩,(mem_chY.mp hz).1⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hn
  have h := (Match.matchCat δ).zero_outer_genBlock (Match.matchDagger δ) hd A hA h4 rfl
    n z (fun k _ => hΔ k) pos i
  rw [TLCat.genBlock_eq_blk,hi] at h
  exact h

/-- Sum form of the first-strand source action, at either crossing sign. -/
theorem diagonal_sum (n y : ℕ) (pos : Bool) (hy : y ∈ chY n n n)
    (V : List ℕ → RatFunc ℚ) :
    ((chY 0 n y).map fun z => V [0,z,y,n,0] * blk RatFunc.X 0 n y pos z n).sum =
      V [0,n,y,n,0] * twist RatFunc.X n n y pos := by
  rw [← List.sum_toFinset _ (chY_nodup 0 n y)]
  rw [Finset.sum_eq_single n]
  · rw [blk_diagonal n y pos hy]
  · intro z hz hne
    have h := (mem_chY.mp (List.mem_toFinset.mp hz)).1
    rcases h with ⟨_,h1,h2,h3⟩
    exfalso
    apply hne
    omega
  · intro hnot
    exfalso
    apply hnot
    apply List.mem_toFinset.mpr
    apply mem_chY.mpr
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,(mem_chY.mp hy).1⟩

/-- Exact direct-sum source action of the first crossing, at both signs. -/
theorem first_step (n y : ℕ) (pos : Bool) (hy : y ∈ chY n n n)
    (V : List ℕ → RatFunc ℚ) :
    Ore.PlatSource.step RatFunc.X n V (if pos then 1 else -1) [0,n,y,n,0] =
      V [0,n,y,n,0] * twist RatFunc.X n n y pos := by
  cases pos <;>
    norm_num only [Ore.PlatSource.step,lab,List.getD_cons_zero,List.getD_cons_succ,
      List.set_cons_zero,List.set_cons_succ,decide_true,decide_false,ite_true,ite_false] <;>
    apply diagonal_sum n y _ hy V

/-- The final negative first-strand pair is two explicit channel eigenvalues. -/
theorem negative_pair_fold (w : List ℤ) (n y : ℕ) (hy : y ∈ chY n n n)
    (V : List ℕ → RatFunc ℚ) :
    (w++[-1,-1]).foldl (Ore.PlatSource.step RatFunc.X n) V [0,n,y,n,0] =
      w.foldl (Ore.PlatSource.step RatFunc.X n) V [0,n,y,n,0] *
        (twist RatFunc.X n n y false)^2 := by
  have hs (W : List ℕ → RatFunc ℚ) := first_step n y false hy W
  simp only [Bool.false_eq_true,ite_false] at hs
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [hs,hs]
  ring

/-- Terminal-reduced source with the negative first-strand pair eliminated. -/
theorem terminalClosure_pair (w : List ℤ) (n : ℕ) :
    Ore.PlatSource.terminalClosure (w++[-1,-1]) n =
      cupVec RatFunc.X n [0,0] [0,n,0,n,0] * metric RatFunc.X n 4 [0,n,0,n,0] *
      ((chY n n n).map fun y =>
        w.foldl (Ore.PlatSource.step RatFunc.X n) (cupVec RatFunc.X n [0,0]) [0,n,y,n,0] *
        (twist RatFunc.X n n y false)^2 *
        (recouple RatFunc.X n n y n n 0 / twist RatFunc.X n n y true)).sum := by
  unfold Ore.PlatSource.terminalClosure
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [negative_pair_fold w n y hy]

#print axioms negative_pair_fold
#print axioms terminalClosure_pair
end JonesRec.Holonomic.FirstStrand
#print axioms JonesRec.Holonomic.FirstStrand.blk_diagonal
#print axioms JonesRec.Holonomic.FirstStrand.diagonal_sum
#print axioms JonesRec.Holonomic.FirstStrand.first_step
