import JonesRec.Holonomic.TerminalCrossing
import JonesRec.Ore.Check.Ann.PlatSources
/-! The terminal-reduced source is the actual Jones sequence for standard
four-plats. Theorems about path support and closing cups connect the scalar
crossing reduction to the direct finite-sum source. The remaining word fold
is retained explicitly; no annihilation or compact-source equality is claimed. -/
namespace JonesRec.Ore.PlatSource
open Engine Engine.Plat
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K]
set_option maxHeartbeats 1000000
/-- Every four-cable path has a single freely varying middle channel. -/
theorem four_path_shape (n : ℕ) (p : List ℕ) (hp : p ∈ paths n 4) :
    ∃ y ∈ chY n n n, p = [0,n,y,n,0] := by
  obtain ⟨hlen,h0,ha,h4⟩ := mem_paths n 4 p |>.mp hp
  obtain ⟨a,p,rfl,ht1⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨b,p,rfl,ht2⟩ := List.length_eq_succ_iff.mp ht1
  obtain ⟨c,p,rfl,ht3⟩ := List.length_eq_succ_iff.mp ht2
  obtain ⟨d,p,rfl,ht4⟩ := List.length_eq_succ_iff.mp ht3
  obtain ⟨e,p,rfl,ht5⟩ := List.length_eq_succ_iff.mp ht4
  have hz : p = [] := List.length_eq_zero_iff.mp ht5
  subst p
  have ha0 := ha 0 (by omega)
  have ha1 := ha 1 (by omega)
  have ha2 := ha 2 (by omega)
  have ha3 := ha 3 (by omega)
  simp only [lab,List.getD_cons_zero,List.getD_cons_succ] at h0 h4 ha0 ha1 ha2 ha3
  subst a
  subst e
  have hb : b=n := by rcases ha0 with ⟨_,h1,h2,h3⟩; omega
  have hd : d=n := by rcases ha3 with ⟨_,h1,h2,h3⟩; omega
  subst b
  subst d
  exact ⟨c,mem_chY.mpr ⟨ha1,ha2⟩,rfl⟩
/-- Every admissible middle channel supplies the corresponding four-cable path. -/
theorem four_path_mem (n y : ℕ) (hy : y ∈ chY n n n) :
    [0,n,y,n,0] ∈ paths n 4 := by
  apply (mem_paths n 4 _).mpr
  refine ⟨rfl,rfl,?_,rfl⟩
  intro m hm
  have ha := mem_chY.mp hy
  interval_cases m <;> simp only [lab,List.getD_cons_zero,List.getD_cons_succ]
  · change (0+n+n)%2=0 ∧ 0≤n+n ∧ n≤0+n ∧ n≤0+n
    omega
  · exact ha.1
  · exact ha.2
  · change (n+n+0)%2=0 ∧ n≤n+0 ∧ n≤n+0 ∧ 0≤n+n
    omega

/-- The standard two cups kill every nonzero middle channel. -/
theorem standard_cups_support (A : K) (n y : ℕ) (hy : y ≠ 0) :
    cupVec A n [0,0] [0,n,y,n,0] = 0 := by
  simp only [cupVec,lab,List.getD_cons_zero,List.getD_cons_succ]
  rw [if_neg hy]

/-- Closing the standard four-plat only reads its zero middle channel. -/
theorem standard_closing (A : K) (n : ℕ) (V : List ℕ → K) :
    ((paths n 4).map fun p => cupVec A n [0,0] p * metric A n 4 p * V p).sum =
      cupVec A n [0,0] [0,n,0,n,0] * metric A n 4 [0,n,0,n,0] * V [0,n,0,n,0] := by
  rw [← List.sum_toFinset _ (paths_nodup n 4)]
  apply Finset.sum_eq_single [0,n,0,n,0]
  · intro p hp hne
    obtain ⟨y,hy,rfl⟩ := four_path_shape n p (List.mem_toFinset.mp hp)
    have h : y ≠ 0 := by intro he; subst y; exact hne rfl
    rw [standard_cups_support A n y h,zero_mul,zero_mul]
  · intro hnot
    exfalso
    apply hnot
    apply List.mem_toFinset.mpr
    apply four_path_mem
    apply mem_chY.mpr
    constructor <;> constructor <;> omega

/-- The last positive second crossing in the actual direct-sum source. -/
theorem terminal_step (n : ℕ) (V : List ℕ → RatFunc ℚ) :
    step RatFunc.X n V 2 [0,n,0,n,0] =
      ((chY n n n).map fun y => V [0,n,y,n,0] *
        (recouple RatFunc.X n n y n n 0 / twist RatFunc.X n n y true)).sum := by
  unfold step
  norm_num only [lab,List.getD_cons_zero,List.getD_cons_succ,List.set_cons_zero,List.set_cons_succ,decide_true]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  rw [Holonomic.TerminalCrossing.terminal_blk n y hy]

def standardFourPlat (w : List ℤ) : Engine.Plat :=
  ⟨2,w,[(1,2),(3,4)],[(1,2),(3,4)]⟩

theorem standard_cupPlan : cupPlan 4 [(1,2),(3,4)] = [0,0] := by decide

/-- Closing any standard four-plat word ending in the proved crossing. -/
theorem standard_terminal_closure (w : List ℤ) (n : ℕ) :
    closureSum (RatFunc.X : RatFunc ℚ) (standardFourPlat (w++[2])) n =
      cupVec RatFunc.X n [0,0] [0,n,0,n,0] * metric RatFunc.X n 4 [0,n,0,n,0] *
      ((chY n n n).map fun y =>
        w.foldl (step RatFunc.X n) (cupVec RatFunc.X n [0,0]) [0,n,y,n,0] *
        (recouple RatFunc.X n n y n n 0 / twist RatFunc.X n n y true)).sum := by
  unfold closureSum standardFourPlat
  norm_num only
  rw [standard_cupPlan,standard_closing]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [terminal_step]

/-- The actual terminal-reduced closure source. The remaining fold is explicit
source computation and is not assumed to satisfy any recurrence. -/
noncomputable def terminalClosure (w : List ℤ) (n : ℕ) : RatFunc ℚ :=
  cupVec RatFunc.X n [0,0] [0,n,0,n,0] * metric RatFunc.X n 4 [0,n,0,n,0] *
    ((chY n n n).map fun y =>
      w.foldl (step RatFunc.X n) (cupVec RatFunc.X n [0,0]) [0,n,y,n,0] *
      (recouple RatFunc.X n n y n n 0 / twist RatFunc.X n n y true)).sum

noncomputable def terminalJones (w : List ℤ) (n : ℕ) : RatFunc ℚ :=
  let wr := platWrithe (standardFourPlat (w++[2]))
  let J := terminalClosure w n * (RatFunc.X : RatFunc ℚ)^(-(wr*n*(n+2)))
  (if ((n : ℤ)*(wr+1))%2=0 then J else -J) / qint RatFunc.X (n+1)

theorem terminalJones_source (w : List ℤ) (n : ℕ) :
    jonesSum (RatFunc.X : RatFunc ℚ) (standardFourPlat (w++[2])) n = terminalJones w n := by
  unfold jonesSum terminalJones
  rw [standard_terminal_closure]
  rfl

/-- Exact reduced source for the actual 5_2 Jones polynomial at every color. -/
theorem p52_terminalJones (n : ℕ) :
    Holonomic.PlatSymbolic.jones Check.PlatSources.p52 n = terminalJones [2,2,-1,-1] n := by
  rw [← Holonomic.PlatSymbolic.source_eq _ Check.PlatSources.p52_knot n]
  exact terminalJones_source [2,2,-1,-1] n

/-- Exact reduced source for the actual 8_11 Jones polynomial at every color. -/
theorem p811_terminalJones (n : ℕ) :
    Holonomic.PlatSymbolic.jones Check.PlatSources.p811 n = terminalJones [2,2,-1,2,2,-1,-1] n := by
  rw [← Holonomic.PlatSymbolic.source_eq _ Check.PlatSources.p811_knot n]
  exact terminalJones_source [2,2,-1,2,2,-1,-1] n

#print axioms terminalJones_source
#print axioms p52_terminalJones
#print axioms p811_terminalJones
#print axioms standard_terminal_closure
#print axioms four_path_mem
#print axioms standard_cups_support
#print axioms standard_closing
#print axioms terminal_step
#print axioms four_path_shape
end JonesRec.Ore.PlatSource
