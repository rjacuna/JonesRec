import JonesRec.TL.RecouplingPower
import JonesRec.Holonomic.FirstStrandSource
/-! Powered crossing blocks in the actual direct-sum source. Genericity
and the concrete diagram model are discharged at RatFunc.X. The fixed
5_2 prefix and terminal closure are reduced to finite recoupling sums;
this does not assert their equality to a compact Gaussian source. -/
namespace JonesRec.Holonomic.DoubleCrossing
open Engine Engine.Plat TLC
open scoped Classical
/-- Two equal crossings in the engine's finite-sum notation. -/
noncomputable def squareBlock (A : RatFunc ℚ) (x n z : ℕ) (pos : Bool) (y y' : ℕ) : RatFunc ℚ :=
  ((chE x n z).map fun e => recouple A x n y n z e * (twist A n n e pos)^2 *
    wE A x n z e * recouple A x n y' n z e * dY A x n z y').sum

/-- Symbolic genericity and the diagram model are discharged for the source. -/
theorem blk_square (x n z y y' : ℕ) (pos : Bool)
    (hy : y ∈ chY x n z) (hy' : y' ∈ chY x n z) :
    ((chY x n z).map fun h => blk RatFunc.X x n z pos y h * blk RatFunc.X x n z pos h y').sum =
      squareBlock RatFunc.X x n z pos y y' := by
  let A : RatFunc ℚ := RatFunc.X
  let δ : RatFunc ℚ := -(A^(2 : ℤ)+A^(-2 : ℤ))
  have hA : A ≠ 0 := RatFunc.X_ne_zero
  have h4 := h4_of_qint A (Recon.Specialise.qint_X_ne 1 (by omega))
  have hΔ (k : ℕ) : JW.Δ δ k ≠ 0 := by
    rw [Δ_eq_loop' A hA h4 rfl,loop]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Recon.Specialise.qint_X_ne (k+1) (by omega))
  have hd : δ ≠ 0 := by simpa only [JW.Δ_one] using hΔ 1
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hy
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hy'
  have h := (Match.matchCat δ).genBlock_square (Match.matchDagger δ) hd A hA h4 rfl
    x n z (fun k _ => hΔ k) pos i j
  simp_rw [TLCat.genBlock_eq_blk] at h
  unfold squareBlock
  rw [← Fin.sum_univ_fun_getElem,← Fin.sum_univ_fun_getElem]
  simpa only [TLCat.famU,TLCat.famG,TLCat.famD,wE,dY,hi,hj,List.get_eq_getElem] using h
/-- A second-strand letter in the direct four-cable source. -/
theorem second_step (n y : ℕ) (pos : Bool) (V : List ℕ → RatFunc ℚ) :
    Ore.PlatSource.step RatFunc.X n V (if pos then 2 else -2) [0,n,y,n,0] =
      ((chY n n n).map fun h => V [0,n,h,n,0] * blk RatFunc.X n n n pos h y).sum := by
  cases pos <;>
    norm_num only [Ore.PlatSource.step,lab,List.getD_cons_zero,List.getD_cons_succ,
      List.set_cons_zero,List.set_cons_succ,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true]

/-- Two actual source steps collapse to a powered-twist block. -/
theorem second_step_pair (n y : ℕ) (pos : Bool) (hy : y ∈ chY n n n)
    (V : List ℕ → RatFunc ℚ) :
    Ore.PlatSource.step RatFunc.X n
      (Ore.PlatSource.step RatFunc.X n V (if pos then 2 else -2))
      (if pos then 2 else -2) [0,n,y,n,0] =
    ((chY n n n).map fun i => V [0,n,i,n,0] * squareBlock RatFunc.X n n n pos i y).sum := by
  simp_rw [second_step]
  simp_rw [← Fin.sum_univ_fun_getElem]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := List.get_mem (chY n n n) i
  simp only [List.get_eq_getElem] at hm
  have hs := blk_square n n n _ y pos hm hy
  rw [← Fin.sum_univ_fun_getElem] at hs
  calc
    _ = V [0,n,(chY n n n)[i.val],n,0] *
      ∑ h : Fin (chY n n n).length, blk RatFunc.X n n n pos (chY n n n)[i.val] (chY n n n)[h.val] *
        blk RatFunc.X n n n pos (chY n n n)[h.val] y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ = _ := by rw [hs]
/-- The two initial crossings in the actual 5_2 source. -/
theorem p52_prefix (n y : ℕ) (hy : y ∈ chY n n n) :
    ([2,2] : List ℤ).foldl (Ore.PlatSource.step RatFunc.X n)
      (cupVec RatFunc.X n [0,0]) [0,n,y,n,0] =
    cupVec RatFunc.X n [0,0] [0,n,0,n,0] * squareBlock RatFunc.X n n n true 0 y := by
  have h := second_step_pair n y true hy (cupVec RatFunc.X n [0,0])
  simp only [ite_true] at h
  simp only [List.foldl_cons,List.foldl_nil]
  rw [h,← List.sum_toFinset _ (chY_nodup n n n)]
  apply Finset.sum_eq_single 0
  · intro i hi hne
    rw [Ore.PlatSource.standard_cups_support RatFunc.X n i hne,zero_mul]
  · intro hnot
    exfalso
    apply hnot
    apply List.mem_toFinset.mpr
    apply mem_chY.mpr
    constructor <;> constructor <;> omega

/-- The remaining finite sum in the actual terminal-reduced 5_2 source. -/
theorem p52_terminalClosure (n : ℕ) :
    Ore.PlatSource.terminalClosure [2,2,-1,-1] n =
      cupVec RatFunc.X n [0,0] [0,n,0,n,0] * metric RatFunc.X n 4 [0,n,0,n,0] *
      ((chY n n n).map fun y =>
        (cupVec RatFunc.X n [0,0] [0,n,0,n,0] * squareBlock RatFunc.X n n n true 0 y) *
        (twist RatFunc.X n n y false)^2 *
        (recouple RatFunc.X n n y n n 0 / twist RatFunc.X n n y true)).sum := by
  have h := FirstStrand.terminalClosure_pair [2,2] n
  change Ore.PlatSource.terminalClosure [2,2,-1,-1] n = _ at h
  rw [h]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [p52_prefix n y hy]
#print axioms p52_prefix
#print axioms p52_terminalClosure
#print axioms second_step
#print axioms second_step_pair
#print axioms blk_square
end JonesRec.Holonomic.DoubleCrossing
