import JonesRec.Holonomic.StandardCupSource

/-! The actual 8_11 braid as a four-channel recoupling source.
All powered crossings and the terminal closing path come from the engine;
there is no assumed recurrence or equality with a guessed sequence. -/
namespace JonesRec.Holonomic.RacahSource811
open Engine Engine.Plat
open scoped Classical
set_option maxHeartbeats 3000000

private theorem scale_sum {K : Type*} [Field K] {α : Type*}
    (l : List α) (f : α → K) (a b c : K) :
    a*(l.map f).sum*b/c = (l.map fun x => a*f x*b/c).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih]
    ring

/-- The second powered block retains the intervening negative crossing. -/
theorem prefix_source (n y : ℕ) (hy : y ∈ chY n n n) :
    ([2,2,-1,2,2] : List ℤ).foldl (Ore.PlatSource.step RatFunc.X n)
      (cupVec RatFunc.X n [0,0]) [0,n,y,n,0] =
      ((chY n n n).map fun c =>
        DoubleCrossing.squareBlock RatFunc.X n n n true 0 c *
          twist RatFunc.X n n c false *
          DoubleCrossing.squareBlock RatFunc.X n n n true c y).sum := by
  have hp := DoubleCrossing.second_step_pair n y true hy
    (([2,2,-1] : List ℤ).foldl (Ore.PlatSource.step RatFunc.X n)
      (cupVec RatFunc.X n [0,0]))
  simp only [ite_true,List.foldl_cons,List.foldl_nil] at hp
  change ([2,2,-1]++[2,2] : List ℤ).foldl
    (Ore.PlatSource.step RatFunc.X n) (cupVec RatFunc.X n [0,0]) [0,n,y,n,0] = _
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [hp]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have hf := FirstStrand.first_step n c false hc
    (([2,2] : List ℤ).foldl (Ore.PlatSource.step RatFunc.X n)
      (cupVec RatFunc.X n [0,0]))
  simp only [Bool.false_eq_true,ite_false,List.foldl_cons,List.foldl_nil] at hf
  have hi := DoubleCrossing.initial_double_crossing n c hc
  simp only [List.foldl_cons,List.foldl_nil] at hi
  rw [hf,hi,StandardCup.cupVec_standard,one_mul]

/-- The actual closing metric and terminal channel are included. -/
theorem closure (n : ℕ) :
    Ore.PlatSource.terminalClosure [2,2,-1,2,2,-1,-1] n =
      (loop (RatFunc.X : RatFunc ℚ) n)^2 *
        ((chY n n n).map fun y =>
          (((chY n n n).map fun c =>
            DoubleCrossing.squareBlock RatFunc.X n n n true 0 c *
              twist RatFunc.X n n c false *
              DoubleCrossing.squareBlock RatFunc.X n n n true c y).sum) *
            recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3).sum := by
  have ht := FirstStrand.terminalClosure_pair [2,2,-1,2,2] n
  change Ore.PlatSource.terminalClosure [2,2,-1,2,2,-1,-1] n = _ at ht
  rw [ht,StandardCup.cupVec_standard,StandardCup.metric_standard,one_mul]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [prefix_source n y hy,twist_reverse]
  simp only [div_eq_mul_inv,inv_pow]
  ring

/-- Jones framing and parity, with the actual writhe four. -/
theorem jones_recoupling (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      (-1)^n * ((loop (RatFunc.X : RatFunc ℚ) n)^2 *
        ((chY n n n).map fun y =>
          (((chY n n n).map fun c =>
            DoubleCrossing.squareBlock RatFunc.X n n n true 0 c *
              twist RatFunc.X n n c false *
              DoubleCrossing.squareBlock RatFunc.X n n n true c y).sum) *
            recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3).sum) *
        RatFunc.X^(-((4 : ℤ)*n*(n+2))) / qint RatFunc.X (n+1) := by
  rw [Ore.PlatSource.p811_terminalJones]
  unfold Ore.PlatSource.terminalJones
  have hw : platWrithe (Ore.PlatSource.standardFourPlat
      (([2,2,-1,2,2,-1,-1] : List ℤ)++[2])) = 4 := by decide
  rw [hw,closure]
  dsimp only
  by_cases he : Even n
  · obtain ⟨k,hk⟩ := he
    rw [hk]
    have hm : (((k+k : ℕ) : ℤ)*(4+1))%2=0 := by omega
    rw [if_pos hm,show (-1 : RatFunc ℚ)^(k+k)=1 by
      rw [pow_add,← mul_pow]; norm_num,one_mul]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    obtain ⟨k,hk⟩ := ho
    rw [hk]
    have hm : (((2*k+1 : ℕ) : ℤ)*(4+1))%2≠0 := by omega
    rw [if_neg hm,show (-1 : RatFunc ℚ)^(2*k+1) = -1 by
      rw [pow_add,pow_mul]; norm_num,neg_one_mul]
    ring

noncomputable def normalized (n c e : ℕ) : RatFunc ℚ :=
  tet RatFunc.X n n c n n e /
    (theta RatFunc.X n n c * theta RatFunc.X n n e)

noncomputable def blockTerm (n c y e : ℕ) : RatFunc ℚ :=
  recouple RatFunc.X n n c n n e * (twist RatFunc.X n n e true)^2 *
    wE RatFunc.X n n n e * recouple RatFunc.X n n y n n e * dY RatFunc.X n n n y

noncomputable def summand (n c y e f : ℕ) : RatFunc ℚ :=
  normalized n c e * normalized n c f * normalized n y f *
    (twist RatFunc.X n n e true)^2 * (twist RatFunc.X n n f true)^2 *
    loop RatFunc.X e * loop RatFunc.X c * loop RatFunc.X f * loop RatFunc.X y /
      (twist RatFunc.X n n c true * (twist RatFunc.X n n y true)^3)

private theorem channel_adm {n y : ℕ} (hy : y ∈ chY n n n) : adm n n y = true := by
  rw [adm_iff]
  exact (mem_chY.mp hy).1

private theorem edge_adm {n e : ℕ} (he : e ∈ chE n n n) : adm n n e = true := by
  have h := mem_chE.mp he
  rw [adm_iff]
  omega

private theorem theta_ne (n y : ℕ) (hy : adm n n y = true) :
    theta (RatFunc.X : RatFunc ℚ) n n y ≠ 0 := by
  have h := hy
  rw [adm_iff] at h
  exact engine_theta_ne_zero _ (L := 4*n+2)
    (fun k hk _ => Recon.Specialise.qint_X_ne k hk) h (by omega)

private theorem twist_ne (n y : ℕ) : twist (RatFunc.X : RatFunc ℚ) n n y true ≠ 0 := by
  unfold twist
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (zpow_ne_zero _ RatFunc.X_ne_zero)

private theorem terminal (n y : ℕ) (hy : y ∈ chY n n n) :
    recouple (RatFunc.X : RatFunc ℚ) n n y n n 0 =
      theta RatFunc.X n n y / (loop RatFunc.X n)^2 := by
  rw [recouple_terminal_guarded _ n y
    (fun m _ => StandardCup.qfact_ne m)
    (TLC.h4_of_qint _ (Recon.Specialise.qint_X_ne 1 (by omega))),
    if_pos (channel_adm hy)]

/-- All closing metrics cancel to three normalized Racah edges. -/
theorem channel_quadruple (n c y e f : ℕ)
    (hc : c ∈ chY n n n) (hy : y ∈ chY n n n)
    (he : e ∈ chE n n n) (hf : f ∈ chE n n n) :
    (loop (RatFunc.X : RatFunc ℚ) n)^2 *
      (blockTerm n 0 c e * twist RatFunc.X n n c false * blockTerm n c y f) *
      recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3 =
        summand n c y e f := by
  have h0 : adm n n 0 = true := by rw [adm_iff]; omega
  have hc' := channel_adm hc
  have hy' := channel_adm hy
  have he' := edge_adm he
  have hf' := edge_adm hf
  have hE := mem_chE.mp he
  have ht : tet (RatFunc.X : RatFunc ℚ) n n e n n 0 = theta RatFunc.X n n e := by
    rw [show e=2*(e/2) by omega]
    exact tet_terminal _ n (e/2) (by omega) (StandardCup.qfact_ne n)
      (StandardCup.qfact_ne _) (StandardCup.qfact_ne _) (StandardCup.qfact_ne _)
  rw [terminal n y hy,twist_reverse]
  unfold blockTerm summand normalized wE dY recouple
  simp only [h0,hc',hy',he',hf',Bool.true_and,ite_true]
  rw [tet_equal_outer_swap _ n 0 e,ht,
    Table.engine_theta_swap _ n e n,Table.engine_theta_swap _ n f n,
    engine_theta_cyc _ c n n,engine_theta_cyc _ y n n]
  field_simp [theta_ne n c hc',theta_ne n y hy',theta_ne n e he',theta_ne n f hf',
    StandardCup.loop_ne n,StandardCup.loop_ne e,StandardCup.loop_ne f,
    twist_ne n c,twist_ne n y]

#print axioms channel_quadruple
private theorem pair_sum {K : Type*} [Field K] {α β : Type*}
    (l : List α) (m : List β) (f : α → K) (g : β → K) (a b c : K) :
    a*(l.map f).sum*(m.map g).sum*b/c =
      (l.map fun x => (m.map fun y => a*f x*g y*b/c).sum).sum := by
  rw [show a*(l.map f).sum*(m.map g).sum*b/c =
    a*(l.map f).sum*((m.map g).sum*b)/c by ring,scale_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  calc
    _ = (a*f x)*(m.map g).sum*b/c := by ring
    _ = _ := scale_sum m g (a*f x) b c

/-- Both powered crossing sums retain all four channel labels. -/
theorem block_pair (n c y : ℕ) (hc : c ∈ chY n n n) (hy : y ∈ chY n n n) :
    (loop (RatFunc.X : RatFunc ℚ) n)^2 *
      (DoubleCrossing.squareBlock RatFunc.X n n n true 0 c *
        twist RatFunc.X n n c false * DoubleCrossing.squareBlock RatFunc.X n n n true c y) *
      recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3 =
      ((chE n n n).map fun e => ((chE n n n).map fun f => summand n c y e f).sum).sum := by
  change (loop (RatFunc.X : RatFunc ℚ) n)^2 *
    (((chE n n n).map (blockTerm n 0 c)).sum * twist RatFunc.X n n c false *
      ((chE n n n).map (blockTerm n c y)).sum) *
        recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3 = _
  calc
    _ = ((loop (RatFunc.X : RatFunc ℚ) n)^2*twist RatFunc.X n n c false) *
      ((chE n n n).map (blockTerm n 0 c)).sum *
      ((chE n n n).map (blockTerm n c y)).sum *
        recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3 := by ring
    _ = _ := by
      rw [pair_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      apply congrArg List.sum
      apply List.map_congr_left
      intro f hf
      convert channel_quadruple n c y e f hc hy he hf using 1 <;> ring

/-- Exact four-channel source for the actual braid-defined Jones sequence. -/
theorem jones_source (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      (-1)^n *
        ((chY n n n).map fun y => ((chY n n n).map fun c =>
          ((chE n n n).map fun e => ((chE n n n).map fun f =>
            summand n c y e f).sum).sum).sum).sum *
        RatFunc.X^(-((4 : ℤ)*n*(n+2))) / qint RatFunc.X (n+1) := by
  rw [jones_recoupling]
  apply congrArg (fun S : RatFunc ℚ =>
    (-1)^n*S*RatFunc.X^(-((4 : ℤ)*n*(n+2)))/qint RatFunc.X (n+1))
  have h := scale_sum (chY n n n)
    (fun y =>
      (((chY n n n).map fun c =>
        DoubleCrossing.squareBlock RatFunc.X n n n true 0 c *
          twist RatFunc.X n n c false * DoubleCrossing.squareBlock RatFunc.X n n n true c y).sum) *
        recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3)
    ((loop (RatFunc.X : RatFunc ℚ) n)^2) 1 1
  simp only [mul_one,div_one] at h
  rw [h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [show (loop (RatFunc.X : RatFunc ℚ) n)^2 *
    ((((chY n n n).map fun c =>
      DoubleCrossing.squareBlock RatFunc.X n n n true 0 c *
        twist RatFunc.X n n c false * DoubleCrossing.squareBlock RatFunc.X n n n true c y).sum) *
      recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3) =
    (loop RatFunc.X n)^2 *
      (((chY n n n).map fun c =>
        DoubleCrossing.squareBlock RatFunc.X n n n true 0 c *
          twist RatFunc.X n n c false * DoubleCrossing.squareBlock RatFunc.X n n n true c y).sum) *
      recouple RatFunc.X n n y n n 0 / (twist RatFunc.X n n y true)^3 by ring,scale_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  exact block_pair n c y hc hy

#print axioms block_pair
#print axioms jones_source
#print axioms prefix_source
#print axioms closure
#print axioms jones_recoupling
end JonesRec.Holonomic.RacahSource811
