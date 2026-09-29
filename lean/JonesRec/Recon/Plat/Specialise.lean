import JonesRec.Recon.Specialise
import JonesRec.TL.KLJonesP
import JonesRec.Recon.MStrand.Integrality
import JonesRec.Recon.MStrand.Merge

/-!
# The plat engine at every point where its own denominators are nonzero

`TL/KLJonesP.lean` proves that the general plat engine computes the Kauffman–Lins invariant
(`jonesP_eq_klJonesP_of_qint`, `jonesM_eq_klJonesM_of_qint`) wherever `[k]_A ≠ 0` for `1 ≤ k ≤ 2bn + 2`, the order
the categorical identity needs (Jones–Wenzl projectors on all `2bn` strands).  The engine itself divides by less:
every quantum integer it meets is some `[k]` with `k ≤ platGenOrder b n = bn + 1` (`Engine/Plat/Algorithm.lean`).
This file lowers the order of the engine's theorems to `bn + 1`, by the specialisation argument of
`Recon/Specialise.lean`.

**Headlines** (namespace `JonesRec.Recon`).  Throughout, `A ≠ 0` in a field `K` and `EngineGenericP A b n`, that is
`[k]_A ≠ 0` for `1 ≤ k ≤ bn + 1`.
* `jonesP_eq_eval_of_generic`: for a plat `P` on `2b` strands (`IsPlat P`) and an integral Laurent polynomial `Q`,
  if the engine at the transcendental point `X` of `RatFunc K` is `Q(X)`, then `EngineP.jones A P n = Q(A)`.
  `jonesP_eq_eval_of_klJonesP` is the same with the hypothesis on the Kauffman–Lins value `klJonesP` at `X` in the
  matchings model (the form an integrality theorem for plats will supply).
* `jonesM_eq_eval_engine`: for a knot word `w` on `k + 1` strands (`Valid k w`, `IsKnotWordM k w`), the engine run on
  the nested plat of `w` (`Plat.ofBraid (k + 1) w`) is the evaluation of `jonesPolyM k w n`
  (`Recon/MStrand/Integrality.lean`) at `A`, under `EngineGenericP A (k + 1) n`.  `jonesM_zmod_engine` is the case
  `K = ZMod p`.
* `jonesM_three_eval`, `jonesM_three`: for a 3-strand knot word, the plat engine on the nested 6-plat is the
  evaluation of the 3-strand `jonesPoly w n`, and equals the 3-strand `Engine.jones A w n`, under
  `EngineGenericP A 3 n`, which is the 3-strand engine's `[k] ≠ 0` for `k ≤ 3n + 1` (`platGenOrder_three`); so the
  two engines agree wherever either is covered by its theorem (`jones_eq_eval_engine`).

**Normalisation.**  Nothing is renormalised here: both sides are the definitions.  `EngineP.jones` is
`J(N)/[N]` with the framing `A^{−wr n(n+2)}` and the sign `(−1)^{n(wr+1)}`, `wr` the plat writhe, which on
`Plat.ofBraid` is the exponent sum (`platWrithe_ofBraid`); `jonesM_eq_klJonesM_match` identifies it with
`klJonesM` in the matchings model, and `klJonesM_eq_eval` with the evaluation of `jonesPolyM`, both at `X`.

**The mathematics.**  The relation `Sp A x a` of `Recon/Specialise.lean` ("`x = p/q` with `q(A) ≠ 0` and
`a = p(A)/q(A)`") is closed under the ring operations, finite sums and products, and division by an element whose
value is nonzero, and its value is unique.  Each quantity of the engine at `X` specialises to the same quantity at
`A`:
* the 6j symbol `recouple` whose four faces have half-perimeters at most `bn` (`sp_recouple`, from `sp_tet` and
  `sp_theta_of`);
* a generator block `blk`, the cup amplitude `cupAmp`, and the comb norm `metric`, on admissible comb paths
  (`sp_blk`, `sp_cupAmp`, `sp_metric`);
* the cup vector of a valid insertion plan (`sp_cupVec`), the state after each letter (`sp_letterStep`,
  `sp_foldl_letterStep`), the closure (`sp_closureP`, `sp_EngineP_closure`), and the normalised value
  (`sp_EngineP_jones`).
The one arithmetic fact behind the bounds is `ap_two_apart`: on an admissible path of `L` cables of colour `n`,
two labels two apart satisfy `c (j − 1) + c (j + 1) + 2n ≤ L n` (from `c m ≤ min(m, L − m) n`).  With `L = 2b` it
bounds every face of every net the engine divides by: `θ(x, n, y)`, `θ(y, n, z)` (in `dY`), `θ(x, z, e)`,
`θ(n, n, e)` (in `wE` and `recouple`), the tetrahedron's inverted factorials, `Δ_e`, `Δ_y` and the metric's
`θ(c m, n, c (m+1))` and `Δ_{c (m+1)}` (`ap_adjacent`).  The engine's tables (`tab`, `look`) read back the functions
they tabulate on the admissible paths (`look_tab`, `closureP_eq`), and a letter `±j` with `1 ≤ j ≤ L − 1` sends an
admissible path to admissible paths (`AP.set`), so the state is only ever read on admissible paths.

At `X` every `[k]` is nonzero (`qint_X_ne`), so `jonesM_eq_klJonesM_match` and `klJonesM_eq_eval` hold there with
no condition; both sides specialise (`sp_EngineP_jones`, `sp_eval₂`) and uniqueness gives the identity at `A`.

**What this does not claim.**  That the Python engine (`plat_closure_general` and its sparse form) computes these
Lean functions is checked by tests (`Engine/Plat/Check.lean`), not proved.  No integrality statement for general
plats is made here: `jonesP_eq_eval_of_generic` takes the polynomial identity at `X` as a hypothesis.
-/

namespace JonesRec.Recon.SpecialiseP

open Polynomial JonesRec.Recon.Specialise JonesRec.Engine.Plat
open TLC.TLCat (Adm)

variable {K : Type*} [Field K] {A : K}

/-! ### Arithmetic on admissible paths -/

/-- Two labels two apart on an admissible path of `L` cables: `c (j − 1) + c (j + 1) + 2n ≤ L n`. -/
theorem ap_two_apart {n L : ℕ} {p : List ℕ} (h : AP n L p) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ L) :
    lab p (j - 1) + lab p (j + 1) + 2 * n ≤ L * n := by
  have h1 := h.lab_le (j - 1) (by omega)
  have h2 := h.lab_le' (j + 1) hj2
  have : (j - 1) * n + (L - (j + 1)) * n + 2 * n = L * n := by
    rw [← add_mul, ← add_mul]; congr 1; omega
  omega

/-- Two adjacent labels on an admissible path of `L` cables: `c m + c (m + 1) + n ≤ L n`. -/
theorem ap_adjacent {n L : ℕ} {p : List ℕ} (h : AP n L p) {m : ℕ} (hm : m < L) :
    lab p m + lab p (m + 1) + n ≤ L * n := by
  have h1 := h.lab_le m (by omega)
  have h1' := h.lab_le' m (by omega)
  have h2 := h.lab_le (m + 1) hm
  have h2' := h.lab_le' (m + 1) hm
  by_cases c1 : m + 1 ≤ L - (m + 1)
  · have := Nat.mul_le_mul_right n (show m + (m + 1) + 1 ≤ L by omega)
    rw [add_mul, add_mul, one_mul] at this; omega
  · by_cases c2 : m ≤ L - m
    · have := Nat.mul_le_mul_right n (show m + (L - (m + 1)) + 1 ≤ L by omega)
      rw [add_mul, add_mul, one_mul] at this; omega
    · have := Nat.mul_le_mul_right n (show (L - m) + (L - (m + 1)) + 1 ≤ L by omega)
      rw [add_mul, add_mul, one_mul] at this; omega

/-! ### The scalar pieces -/

omit [Field K] in
theorem adm_of {a b c : ℕ} (h : Adm a b c) : Engine.adm a b c = true := (Engine.adm_iff a b c).2 h

/-- `[1] ≠ 0` forces `A² − A⁻² ≠ 0`. -/
theorem h4_of' {N : ℕ} (hq : ∀ k, 1 ≤ k → k ≤ N + 1 → Engine.qint A k ≠ 0) :
    A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0 := by
  intro h; apply hq 1 le_rfl (by omega); unfold Engine.qint; rw [h, div_zero]

theorem loop_ne_of {N : ℕ} (hq : ∀ k, 1 ≤ k → k ≤ N + 1 → Engine.qint A k ≠ 0) {c : ℕ} (hc : c ≤ N) :
    Engine.loop A c ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hq _ (by omega) (by omega))

/-- **A 6j symbol specialises** when the four faces, if admissible, have half-perimeters below `L`. -/
theorem sp_recouple (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {L : ℕ}
    (hf : ∀ m, m ≤ L → Engine.qfact A m ≠ 0) (a b i c d j : ℕ)
    (hL : (Engine.adm a b i && Engine.adm c d i && Engine.adm a d j && Engine.adm b c j) = true →
      (a + b + i) / 2 + 1 ≤ L ∧ (c + d + i) / 2 + 1 ≤ L ∧ (a + d + j) / 2 + 1 ≤ L ∧ (b + c + j) / 2 + 1 ≤ L) :
    Sp A (Engine.recouple (XX : RatFunc K) a b i c d j) (Engine.recouple A a b i c d j) := by
  unfold Engine.recouple
  split_ifs with hadm
  · obtain ⟨l1, l2, l3, l4⟩ := hL hadm
    simp only [Bool.and_eq_true] at hadm
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := hadm
    have h1' := (Engine.adm_iff _ _ _).mp h1
    have h2' := (Engine.adm_iff _ _ _).mp h2
    have h3' := (Engine.adm_iff _ _ _).mp h3
    have h5' := (Engine.adm_iff _ _ _).mp h5
    refine sp_div (sp_mul (sp_tet hA h4 hf _ _ _ _ _ _
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ ?_) (sp_loop hA h4 _))
      (sp_mul (sp_theta_of hA h4 hf _ _ _ h3 (by omega)) (sp_theta_of hA h4 hf _ _ _ h5 (by omega)))
      (mul_ne_zero (theta_ne_of hf _ _ _ h3 (by omega)) (theta_ne_of hf _ _ _ h5 (by omega)))
    clear hf h1 h2 h3 h5
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
  · exact sp_zero

variable (hA : A ≠ 0) {N : ℕ} (hq : ∀ k, 1 ≤ k → k ≤ N + 1 → Engine.qint A k ≠ 0)
include hA hq

/-- `wE[e] = θ(x,e,z) θ(n,n,e) / Δ_e` specialises. -/
theorem sp_wE {x n z e : ℕ} (h1 : Adm x e z) (h2 : Adm n n e)
    (hb : (x + e + z) / 2 ≤ N ∧ (n + n + e) / 2 ≤ N ∧ e ≤ N) :
    Sp A (wE (XX : RatFunc K) x n z e) (wE A x n z e) := by
  have h4 := h4_of' hq
  have hf := qfact_ne_of hq
  unfold wE
  exact sp_div (sp_mul (sp_theta_of hA h4 hf _ _ _ (adm_of h1) (by omega))
    (sp_theta_of hA h4 hf _ _ _ (adm_of h2) (by omega))) (sp_loop hA h4 _) (loop_ne_of hq hb.2.2)

/-- `Dy[y] = Δ_y / (θ(x,n,y) θ(y,n,z))` specialises. -/
theorem sp_dY {x n z y : ℕ} (h1 : Adm x n y) (h2 : Adm y n z)
    (hb : (x + n + y) / 2 ≤ N ∧ (y + n + z) / 2 ≤ N) :
    Sp A (dY (XX : RatFunc K) x n z y) (dY A x n z y) := by
  have h4 := h4_of' hq
  have hf := qfact_ne_of hq
  unfold dY
  exact sp_div (sp_loop hA h4 _) (sp_mul (sp_theta_of hA h4 hf _ _ _ (adm_of h1) (by omega))
    (sp_theta_of hA h4 hf _ _ _ (adm_of h2) (by omega)))
    (mul_ne_zero (theta_ne_of hf _ _ _ (adm_of h1) (by omega)) (theta_ne_of hf _ _ _ (adm_of h2) (by omega)))

/-- **A generator block specialises** on labels `x, z` two apart with `x + z + 2n ≤ 2N`. -/
theorem sp_blk {x n z : ℕ} (pos : Bool) {y y' : ℕ} (hy : y ∈ chY x n z) (hy' : y' ∈ chY x n z)
    (hb : x + z + 2 * n ≤ 2 * N) :
    Sp A (blk (XX : RatFunc K) x n z pos y y') (blk A x n z pos y y') := by
  have h4 := h4_of' hq
  have hf := qfact_ne_of hq
  rw [Engine.Plat.mem_chY] at hy hy'
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hy1', hy2'⟩ := hy'
  unfold blk
  refine sp_list_sum _ fun e he => ?_
  obtain ⟨he0, he1, he2⟩ := Engine.Plat.mem_chE.1 he
  have hnne : Adm n n e := ⟨by omega, by omega, by omega, by omega⟩
  have hrec : ∀ y₀, Adm x n y₀ → Adm y₀ n z →
      Sp A (Engine.recouple (XX : RatFunc K) x n y₀ n z e) (Engine.recouple A x n y₀ n z e) := by
    intro y₀ ha hb'
    have ⟨_, _, _, _⟩ := ha
    have ⟨_, _, _, _⟩ := hb'
    have ⟨_, _, _, _⟩ := he2
    exact sp_recouple hA h4 hf _ _ _ _ _ _ fun _ => ⟨by omega, by omega, by omega, by omega⟩
  have ⟨_, _, _, _⟩ := he2
  exact sp_mul (sp_mul (sp_mul (sp_mul (hrec y hy1 hy2) (sp_twist hA _ _ _ _))
    (sp_wE hA hq he2 hnne ⟨by omega, by omega, by omega⟩)) (hrec y' hy1' hy2'))
    (sp_dY hA hq hy1' hy2' (by have ⟨_, _, _, _⟩ := hy1'; have ⟨_, _, _, _⟩ := hy2'; exact ⟨by omega, by omega⟩))

/-- **The cup amplitude specialises** on a label `x` with `2x + 2n ≤ 2N`. -/
theorem sp_cupAmp {n x y : ℕ} (hy : y ∈ chY x n x) (hb : x + x + 2 * n ≤ 2 * N) :
    Sp A (cupAmp (XX : RatFunc K) n x y) (cupAmp A n x y) := by
  have h4 := h4_of' hq
  have hf := qfact_ne_of hq
  rw [Engine.Plat.mem_chY] at hy
  obtain ⟨hy1, hy2⟩ := hy
  have ⟨_, _, _, _⟩ := hy1
  have ⟨_, _, _, _⟩ := hy2
  unfold cupAmp
  refine sp_mul (sp_mul (sp_wE hA hq ⟨by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩)
    (sp_recouple hA h4 hf _ _ _ _ _ _ fun _ => ⟨by omega, by omega, by omega, by omega⟩))
    (sp_dY hA hq hy1 hy2 ⟨by omega, by omega⟩)

/-- **The comb norm specialises** on an admissible path of `L` cables with `L n ≤ 2N`. -/
theorem sp_metric {n L : ℕ} (hLN : L * n ≤ 2 * N) {p : List ℕ} (hp : AP n L p) :
    Sp A (metric (XX : RatFunc K) n L p) (metric A n L p) := by
  have h4 := h4_of' hq
  have hf := qfact_ne_of hq
  unfold metric
  refine sp_list_prod _ fun m hm => ?_
  rw [List.mem_range] at hm
  have hadm := hp.2.2.1 m hm
  have hadj := ap_adjacent hp hm
  have ⟨_, _, _, _⟩ := hadm
  exact sp_div (sp_theta_of hA h4 hf _ _ _ (adm_of hadm) (by omega)) (sp_loop hA h4 _)
    (loop_ne_of hq (by omega))

/-- **The cup vector of a valid insertion plan specialises** on every admissible path. -/
theorem sp_cupVec {n : ℕ} : ∀ (plan : List ℕ), PlanOK plan → 2 * plan.length * n ≤ 2 * N →
    ∀ p, AP n (2 * plan.length) p → Sp A (cupVec (XX : RatFunc K) n plan p) (cupVec A n plan p)
  | [], _, _, p, _ => by
    unfold cupVec
    split_ifs
    · exact sp_one
    · exact sp_zero
  | m :: plan, hok, hLN, p, hp => by
    obtain ⟨hm, hok'⟩ := hok
    have hlen : 2 * (m :: plan).length = 2 * plan.length + 2 := by simp only [List.length_cons]; ring
    rw [hlen] at hp hLN
    unfold cupVec
    split_ifs with h2
    · obtain ⟨hdel, hy⟩ := hp.delPath hm h2
      have htwo := ap_two_apart hp (j := m + 1) (by omega) (by omega)
      rw [show m + 1 - 1 = m by omega, show m + 1 + 1 = m + 2 by omega, h2] at htwo
      refine sp_mul (sp_cupAmp hA hq hy (by omega)) (sp_cupVec plan hok' ?_ _ hdel)
      have := Nat.mul_le_mul_right n (show 2 * plan.length ≤ 2 * plan.length + 2 by omega)
      omega
    · exact sp_zero

/-- **One letter specialises**: if the state specialises on the admissible paths, so does the next state. -/
theorem sp_letterStep {n L : ℕ} (hLN : L * n ≤ 2 * N) (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ L)
    {VX : List ℕ → RatFunc K} {VA : List ℕ → K} (hV : ∀ p ∈ paths n L, Sp A (VX p) (VA p)) :
    ∀ p ∈ paths n L, Sp A (letterStep (XX : RatFunc K) n (paths n L) VX l p) (letterStep A n (paths n L) VA l p) := by
  intro p hp
  have hAP := (mem_paths n L p).1 hp
  unfold letterStep
  refine sp_list_sum _ fun y hy => ?_
  have hset : p.set l.natAbs y ∈ paths n L := (mem_paths n L _).2 (hAP.set hl.1 hl.2 hy)
  rw [look_tab (paths_nodup n L) VX hset, look_tab (paths_nodup n L) VA hset]
  have htwo := ap_two_apart hAP hl.1 hl.2
  exact sp_mul (hV _ hset) (sp_blk hA hq _ hy (hAP.mem_chY hl.1 hl.2) (by omega))

theorem sp_foldl_letterStep {n L : ℕ} (hLN : L * n ≤ 2 * N) :
    ∀ (w : List ℤ), (∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ L) →
    ∀ {VX : List ℕ → RatFunc K} {VA : List ℕ → K}, (∀ p ∈ paths n L, Sp A (VX p) (VA p)) →
    ∀ p ∈ paths n L, Sp A (w.foldl (letterStep (XX : RatFunc K) n (paths n L)) VX p)
      (w.foldl (letterStep A n (paths n L)) VA p)
  | [], _, _, _, hV => hV
  | l :: w, hw, _, _, hV => by
    simp only [List.foldl_cons]
    exact sp_foldl_letterStep hLN w (fun l' hl' => hw l' (by simp [hl']))
      (sp_letterStep hA hq hLN l (hw l (by simp)) hV)

/-- **The closure specialises**: valid plans on `L` cables, `L n ≤ 2N`, letters `±1, …, ±(L − 1)`. -/
theorem sp_closureP {n L : ℕ} (hLN : L * n ≤ 2 * N) {bot top : List ℕ} (hbot : PlanOK bot)
    (hbotL : 2 * bot.length = L) (htop : PlanOK top) (htopL : 2 * top.length = L) (w : List ℤ)
    (hw : ∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ L) :
    Sp A (closureP (XX : RatFunc K) n L bot top w) (closureP A n L bot top w) := by
  rw [closureP_eq, closureP_eq]
  refine sp_list_sum _ fun p hp => ?_
  have hAP := (mem_paths n L p).1 hp
  refine sp_mul (sp_mul (sp_cupVec hA hq top htop (by rw [htopL]; exact hLN) p (by rw [htopL]; exact hAP))
    (sp_metric hA hq hLN hAP)) ?_
  exact sp_foldl_letterStep hA hq hLN w hw
    (fun p' hp' => sp_cupVec hA hq bot hbot (by rw [hbotL]; exact hLN) p'
      (by rw [hbotL]; exact (mem_paths n L p').1 hp')) p hp

end SpecialiseP

namespace SpecialiseP
open Specialise JonesRec.Engine.Plat

variable {K : Type*} [Field K] {A : K}

/-- **The plat engine's closure specialises** at every point generic to order `platGenOrder b n = bn + 1`. -/
theorem sp_EngineP_closure (hA : A ≠ 0) {P : Engine.Plat} (hP : IsPlat P) {n : ℕ} (hq : EngineGenericP A P.b n) :
    Sp A (EngineP.closure (XX : RatFunc K) P n) (EngineP.closure A P n) := by
  obtain ⟨hb, hw, hbot, htop⟩ := hP
  obtain ⟨-, hbotok, hbotL⟩ := cupPlan_spec hbot
  obtain ⟨-, htopok, htopL⟩ := cupPlan_spec htop
  unfold EngineP.closure
  exact sp_closureP (N := P.b * n) hA hq (le_of_eq (mul_assoc _ _ _)) hbotok hbotL htopok htopL _
    fun l hl => ⟨(hw l hl).1, by have := (hw l hl).2; omega⟩

/-- **The plat engine's value specialises** at every point generic to order `bn + 1`. -/
theorem sp_EngineP_jones (hA : A ≠ 0) {P : Engine.Plat} (hP : IsPlat P) {n : ℕ} (hq : EngineGenericP A P.b n) :
    Sp A (EngineP.jones (XX : RatFunc K) P n) (EngineP.jones A P n) := by
  have h4 := h4_of' (N := P.b * n) hq
  have hb := hP.1
  unfold EngineP.jones
  dsimp only
  have hJ := sp_mul (sp_EngineP_closure hA hP hq) (sp_zpow (sp_X (A := A)) hA (-(platWrithe P * n * (n + 2))))
  have hn : n + 1 ≤ P.b * n + 1 := by have := Nat.mul_le_mul_right n hb; omega
  split_ifs
  · exact sp_div hJ (sp_qint hA h4 _) (hq _ (by omega) hn)
  · exact sp_div (sp_neg hJ) (sp_qint hA h4 _) (hq _ (by omega) hn)

end SpecialiseP

/-! ### Headlines -/

open Specialise SpecialiseP JonesRec.Engine.Plat TLC LaurentPolynomial

variable {K : Type*} [Field K]

/-- **Transfer from the transcendental point, any plat.**  If the plat engine at the variable `X` of `RatFunc K` is
the value of an integral Laurent polynomial `Q`, then at every `A ≠ 0` with `[1], …, [bn + 1] ≠ 0` (the engine's own
denominators, `EngineGenericP`) the engine is `Q(A)`. -/
theorem jonesP_eq_eval_of_generic (P : Engine.Plat) (hP : IsPlat P) (n : ℕ) (Q : LaurentPolynomial ℤ)
    (hQ : EngineP.jones (XX : RatFunc K) P n =
      eval₂ (Int.castRingHom (RatFunc K)) (Units.mk0 (XX : RatFunc K) RatFunc.X_ne_zero) Q)
    (A : K) (hA : A ≠ 0) (hq : EngineGenericP A P.b n) :
    EngineP.jones A P n = eval₂ (Int.castRingHom K) (Units.mk0 A hA) Q := by
  have h1 := sp_EngineP_jones hA hP hq
  rw [hQ] at h1
  exact sp_unique h1 (sp_eval₂ hA Q)

/-- **Transfer from the Kauffman–Lins value at `X`, any plat.**  If the Kauffman–Lins invariant `klJonesP` of a plat
at the variable `X`, in the matchings model, is `Q(X)`, then the plat engine is `Q(A)` at every `A ≠ 0` with
`EngineGenericP A b n`. -/
theorem jonesP_eq_eval_of_klJonesP (P : Engine.Plat) (hP : IsPlat P) (n : ℕ) (Q : LaurentPolynomial ℤ)
    (hQ : (Match.matchCat (-((XX : RatFunc K) ^ (2 : ℤ) + (XX : RatFunc K) ^ (-2 : ℤ)))).klJonesP XX n P =
      eval₂ (Int.castRingHom (RatFunc K)) (Units.mk0 (XX : RatFunc K) RatFunc.X_ne_zero) Q)
    (A : K) (hA : A ≠ 0) (hq : EngineGenericP A P.b n) :
    EngineP.jones A P n = eval₂ (Int.castRingHom K) (Units.mk0 A hA) Q :=
  jonesP_eq_eval_of_generic P hP n Q
    (by rw [jonesP_eq_klJonesP_match _ RatFunc.X_ne_zero P hP n fun k hk _ => qint_X_ne k hk, hQ]) A hA hq

/-- **The plat engine computes the coloured Jones polynomial of a Markov closure on any number of strands,
wherever its own denominators are nonzero.**  For a knot word `w` on `k + 1` strands and every `A ≠ 0` of every field
with `[1], …, [(k + 1)n + 1] ≠ 0`, the engine run on the nested plat of `w` is the evaluation of `jonesPolyM k w n`. -/
theorem jonesM_eq_eval_engine (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (A : K)
    (hA : A ≠ 0) (hq : EngineGenericP A (k + 1) n) :
    EngineP.jones A (ofBraid (k + 1) w) n = eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyM k w n) := by
  refine jonesP_eq_eval_of_generic _ (isPlatKnot_ofBraid k w hv hw).1 n _ ?_ A hA hq
  have hX : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint (XX : RatFunc K) j ≠ 0 :=
    fun j hj _ => qint_X_ne j hj
  rw [jonesM_eq_klJonesM_match _ RatFunc.X_ne_zero k w hv n hX,
    klJonesM_eq_eval k w hv hw n _ RatFunc.X_ne_zero fun j hj _ => qint_X_ne j hj]

/-- `jonesM_eq_eval_engine` over `GF(p)`. -/
theorem jonesM_zmod_engine (p : ℕ) [Fact p.Prime] (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w)
    (n : ℕ) (g : ZMod p) (hg : g ≠ 0) (hq : EngineGenericP g (k + 1) n) :
    EngineP.jones g (ofBraid (k + 1) w) n =
      eval₂ (Int.castRingHom (ZMod p)) (Units.mk0 g hg) (jonesPolyM k w n) :=
  jonesM_eq_eval_engine k w hv hw n g hg hq

/-- **Three strands, polynomial form.**  For a 3-strand knot word, the plat engine on the nested 6-plat is the
evaluation of the 3-strand `jonesPoly w n` wherever `[1], …, [3n + 1] ≠ 0`. -/
theorem jonesM_three_eval (w : List ℤ) (hw : IsKnotWord w) (hv : Valid 2 w) (n : ℕ) (A : K) (hA : A ≠ 0)
    (hq : EngineGenericP A 3 n) :
    EngineP.jones A (ofBraid 3 w) n = eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPoly w n) := by
  rw [jonesM_eq_eval_engine 2 w hv (wordPermM_two w hv hw) n A hA hq, jonesPolyM_two w hv n]

/-- **Three strands, both engines.**  For a 3-strand knot word, the plat engine on the nested 6-plat and the
3-strand engine agree wherever `[1], …, [3n + 1] ≠ 0` (`EngineGenericP A 3 n`, the order of both engines): both are
the evaluation of `jonesPoly w n` (`jonesM_three_eval`, `jones_eq_eval_engine`). -/
theorem jonesM_three [DecidableEq K] (w : List ℤ) (hw : IsKnotWord w) (hv : Valid 2 w) (n : ℕ) (A : K)
    (hA : A ≠ 0) (hq : EngineGenericP A 3 n) :
    EngineP.jones A (ofBraid 3 w) n = Engine.jones A w n := by
  rw [jonesM_three_eval w hw hv n A hA hq, jones_eq_eval_engine w hw n A hA fun k h1 h2 => hq k h1 h2]

end JonesRec.Recon

-- Each prints only Lean's three standard axioms.
#print axioms JonesRec.Recon.SpecialiseP.sp_recouple
#print axioms JonesRec.Recon.SpecialiseP.sp_blk
#print axioms JonesRec.Recon.SpecialiseP.sp_cupVec
#print axioms JonesRec.Recon.SpecialiseP.sp_metric
#print axioms JonesRec.Recon.SpecialiseP.sp_closureP
#print axioms JonesRec.Recon.SpecialiseP.sp_EngineP_closure
#print axioms JonesRec.Recon.SpecialiseP.sp_EngineP_jones
#print axioms JonesRec.Recon.jonesP_eq_eval_of_generic
#print axioms JonesRec.Recon.jonesP_eq_eval_of_klJonesP
#print axioms JonesRec.Recon.jonesM_eq_eval_engine
#print axioms JonesRec.Recon.jonesM_zmod_engine
#print axioms JonesRec.Recon.jonesM_three_eval
#print axioms JonesRec.Recon.jonesM_three
