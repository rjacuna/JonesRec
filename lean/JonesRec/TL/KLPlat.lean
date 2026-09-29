import JonesRec.TL.Plat.Comb
import JonesRec.TL.TetLemma2s

/-!
# The Kauffman–Lins bracket of a plat, and the nested-plat lemma

A plat on `2b` strands is a braid word between non-crossing cup and cap pairings (`Engine/Plat/Data.lean`).  Its
Kauffman–Lins bracket at colour `n` puts a Jones–Wenzl projector `f_n` on each of the `2b` cables, the `n`-cabled
word between them, and the `n`-cabled cups and caps of the pairings below and above.  This file defines it and
proves that on the Markov closure of a braid, drawn as the plat with the nested pairings, it is the Markov
closure value of `TL/KLJonesM.lean`.

* **Cables.**  On `L` cables (`tgtN n L` strands, `TL/Plat/Comb.lean`): `PoutC n L` is `f_n` on every cable;
  `insC n m j` / `insCap n m j` are the bare `n`-cabled cup / cap after cable `m` with `j` cables to its right.
  `insPK`, `insCK`, `insCapK` are the same typed by the total number of cables, by recursion on it, so that no cast
  appears (`insPK_eq`, `insCK_eq`, `insCapK_eq` identify them).
* **Plans.**  A cup-insertion plan (a list of cable positions, head = the last cup inserted; `PlanOK`,
  `cupPlan`, `Data.lean`) gives the bare cups `cupsOfK n plan L : 0 → L cables` and caps `capsOfK` (zero unless
  `L = 2 · length`), and
  `platBracketPlan A n L bot top w = tr₀(capsOfK top ∘ (PoutC · cableK w · PoutC) ∘ cupsOfK bot)`.
* **Plats.**  `platBracket A n P` is `platBracketPlan` on the `2b` cables of `P` with the plans of its pairings, the
  same plans the engine `EngineP.closure` runs; `klJonesP A n P = μ_n^{−wr} · platBracket A n P / Δ_n`, with
  `μ_n = (−1)^n A^{n²+2n}` and `wr = platWrithe P`, as `klJonesM` is with the exponent sum.
* **Strands, no hypotheses.**  Closing the last strand of `Z : End (m + 1)` by a cap and a cup on its right keeps
  the trace (`tr_pc`); iterating, the trace on `C + k` strands is the trace on `C` strands of `Z ⊗ id_k` between `k`
  nested caps and cups (`tr_nestG`), and at `C = 0`, `tr_N x = tr₀(nestCaps N ∘ (x ⊗ id_N) ∘ nestCups N)`
  (`tr_eq_nest`), for every `x`.
* **The mirror slide.**  On nested arcs the projector on a block of `k` strands `a` strands right of the centre
  equals the projector on the mirror block (`fsh_cupsG_mirror`, the library's `fsh_cupsG_slide` with an offset,
  genericity `Δ_i ≠ 0` for `i < k` only; over caps through the opposite category, `capsG_fsh_mirror`,
  `nestCaps_fsh`; under cups, `nestCups_fsh`).
* **Cables, projector on every cable.**  `embM x = x ⊗ id` on `2k + 2` cables (`NS n (2k + 1)`), `cupsNM`, `capsNM`
  the nested cabled arcs.  `embM` is multiplicative, fixes the cable projectors and sends the cabled braid of a
  `Valid k` word to the cabled braid on `2k + 2` cables (`embM_cableM`).  The return-cable projectors slide round
  the caps (`capsNM_blkM`, `capsNM_slide`) or the cups (`cupsNM_blkM`, `cupsNM_slide`) to the first `k + 1` cables
  and are absorbed there (`blkM_absorb`, `PoutM_idem`).  Hence `tr_nest_PoutM`, `tr_nested_plat_cableM`
  (projectors once) and `tr_nested_plat_PoutM2` (projectors on both sides of the word), each
  `= tr_{NS n k}(PoutM n k · cableM A n k w)`.  These need `Δ_j ≠ 0` for `j < n`, and nothing else.
* **The nested insertion plan.**  An inserted cabled cup (cap) is a `cupsG` (`capsG`) at the cable position
  (`insCK_cupsG`, `insCapK_capsG`), so the cups (caps) of `nestedPlan m` are `n m` nested cups (caps)
  (`cupsOfK_nested`, `capsOfK_nested`), which are `cupsNM`, `capsNM` up to the cast `tgtN n (k + 1) = NS n k`
  (`cupsOfK_nestedM`, `capsOfK_nestedM`).  Under the same cast (`conjH`) `cableK` is `cableM` (`conjH_cableK`) and
  `PoutC` is `PoutM` (`conjH_PoutC`).  Together: `platBracketPlan_nested_eq_trM`.
* **Headlines.**  `platBracket_ofBraid`: for a `Valid k` word and `Δ_j ≠ 0` (`j < n`),
  `platBracket A n (Plat.ofBraid (k + 1) w) = tr_{NS n k}(PoutM n k · cableM A n k w)` in every Temperley–Lieb
  category — the Markov closure is the nested-plat closure, with no extra crossings and no conversion braid.
  `klJonesP_ofBraid`: `klJonesP A n (Plat.ofBraid (k + 1) w) = klJonesM A n k w` (the writhes agree,
  `platWrithe_ofBraid`).

That the engine's `closureP` computes `platBracketPlan` for every pair of valid plans is not proved here.  The
Temperley–Lieb axioms, the Jones–Wenzl recursions (`fsh_succ_rho`, `fsh_succ_rho_last`), the mirror of a cap–cup
on nested arcs (`e_mirror_cupsG`) and the opposite category (`opCat`) are the project's TL library.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open Engine.Plat JW

/-! ### Cables: the projectors, the bare cabled cups and caps -/

/-- `f_n` on each of `L` cables. -/
noncomputable def PoutC (n : ℕ) : (L : ℕ) → T.End (tgtN n L)
  | 0 => 1
  | L + 1 => T.wrn n (PoutC n L) * T.fsh (tgtN n L + n) (tgtN n L) n

theorem PoutC_mem_gen (n : ℕ) : ∀ L, T.PoutC n L ∈ T.Gen (tgtN n L) (tgtN n L)
  | 0 => T.id_mem_gen _
  | L + 1 => T.gen_comp (T.wrn_mem_gen (PoutC_mem_gen n L) n) (T.fsh_mem_gen _ _ _ le_rfl)

/-- The bare cabled cup after cable `m`, with `j` cables to its right. -/
noncomputable def insC (n m : ℕ) : (j : ℕ) → T.Hom (tgtN n (m + j)) (tgtN n (m + j + 2))
  | 0 => T.cupE n (tgtN n m)
  | j + 1 => T.wrn n (insC n m j)

/-- The bare cabled cap after cable `m`, with `j` cables to its right. -/
noncomputable def insCap (n m : ℕ) : (j : ℕ) → T.Hom (tgtN n (m + j + 2)) (tgtN n (m + j))
  | 0 => T.comp (T.capsG (tgtN n m) (tgtN n m) n) (T.eqH (by omega : tgtN n m + n + n = tgtN n m + 2 * n))
  | j + 1 => T.wrn n (insCap n m j)

theorem insC_mem_gen (n m : ℕ) : ∀ j, T.insC n m j ∈ T.Gen (tgtN n (m + j)) (tgtN n (m + j + 2))
  | 0 => T.cupE_mem_gen n _
  | j + 1 => T.wrn_mem_gen (insC_mem_gen n m j) n

/-! ### Insertions typed by the number of cables -/

/-- The projected cabled cup after cable `m` on `K` cables (`m ≤ K`). -/
noncomputable def insPK (n m : ℕ) : (K : ℕ) → T.Hom (tgtN n K) (tgtN n (K + 2))
  | 0 => T.cupRP n (tgtN n 0)
  | K + 1 => if m = K + 1 then T.cupRP n (tgtN n (K + 1)) else T.wrn n (insPK n m K)

/-- The bare cabled cup after cable `m` on `K` cables. -/
noncomputable def insCK (n m : ℕ) : (K : ℕ) → T.Hom (tgtN n K) (tgtN n (K + 2))
  | 0 => T.cupE n (tgtN n 0)
  | K + 1 => if m = K + 1 then T.cupE n (tgtN n (K + 1)) else T.wrn n (insCK n m K)

/-- The bare cabled cap after cable `m` on `K + 2` cables. -/
noncomputable def insCapK (n m : ℕ) : (K : ℕ) → T.Hom (tgtN n (K + 2)) (tgtN n K)
  | 0 => T.insCap n 0 0
  | K + 1 => if m = K + 1 then T.insCap n (K + 1) 0 else T.wrn n (insCapK n m K)

theorem insPK_eq (n m : ℕ) : ∀ j, T.insPK n m (m + j) = T.insP n m j
  | 0 => by cases m with
    | zero => rfl
    | succ m => show (if m + 1 = m + 1 then _ else _) = _; rw [if_pos rfl]; rfl
  | j + 1 => by
    show T.insPK n m (m + j + 1) = T.wrn n (T.insP n m j)
    rw [insPK, if_neg (by omega), insPK_eq n m j]

theorem insCK_eq (n m : ℕ) : ∀ j, T.insCK n m (m + j) = T.insC n m j
  | 0 => by cases m with
    | zero => rfl
    | succ m => show (if m + 1 = m + 1 then _ else _) = _; rw [if_pos rfl]; rfl
  | j + 1 => by
    show T.insCK n m (m + j + 1) = T.wrn n (T.insC n m j)
    rw [insCK, if_neg (by omega), insCK_eq n m j]

theorem insCapK_eq (n m : ℕ) : ∀ j, T.insCapK n m (m + j) = T.insCap n m j
  | 0 => by cases m with
    | zero => rfl
    | succ m => show (if m + 1 = m + 1 then _ else _) = _; rw [if_pos rfl]
  | j + 1 => by
    show T.insCapK n m (m + j + 1) = T.wrn n (T.insCap n m j)
    rw [insCapK, if_neg (by omega), insCapK_eq n m j]

/-! ### Cups and caps of an insertion plan, and the plat bracket -/

/-- The bare cabled cups of a plan, on `K` cables (`0` unless `K = 2 · length`). -/
noncomputable def cupsOfK (n : ℕ) : List ℕ → (K : ℕ) → T.Hom 0 (tgtN n K)
  | [], 0 => T.id 0
  | [], _ + 1 => 0
  | _ :: _, 0 => 0
  | _ :: _, 1 => 0
  | m :: plan, K + 2 => T.comp (T.insCK n m K) (cupsOfK n plan K)

/-- The bare cabled caps of a plan (the mirror image). -/
noncomputable def capsOfK (n : ℕ) : List ℕ → (K : ℕ) → T.Hom (tgtN n K) 0
  | [], 0 => T.id 0
  | [], _ + 1 => 0
  | _ :: _, 0 => 0
  | _ :: _, 1 => 0
  | m :: plan, K + 2 => T.comp (capsOfK n plan K) (T.insCapK n m K)

/-- **The plat bracket of insertion plans**: on `L` cables of colour `n`, the bottom cups of the plan `bot`, the
projectors on every cable, the cabled word, the projectors again, the top caps of the plan `top`:
`tr₀(caps ∘ (Pout · cabled word · Pout) ∘ cups)`. -/
noncomputable def platBracketPlan (A : K) (n L : ℕ) (bot top : List ℕ) (w : List ℤ) : K :=
  T.tr 0 (T.comp (T.capsOfK n top L) (T.comp (T.PoutC n L * T.cableK A n L w * T.PoutC n L) (T.cupsOfK n bot L)))

/-- **The Kauffman–Lins plat bracket of a plat**: `platBracketPlan` on its `2b` cables, with the insertion plans of
its bottom and top pairings (`cupPlan`, the plans the engine `EngineP.closure` runs). -/
noncomputable def platBracket (A : K) (n : ℕ) (P : Engine.Plat) : K :=
  T.platBracketPlan A n (2 * P.b) (cupPlan (2 * P.b) P.bot) (cupPlan (2 * P.b) P.top) P.word

/-- **The Kauffman–Lins coloured Jones invariant of a plat**, colour `n`: the plat bracket divided by `Δ_n`,
framing-corrected by `μ_n^{−wr}` with `wr` the plat writhe (as `klJonesM` is with the exponent sum). -/
noncomputable def klJonesP (A : K) (n : ℕ) (P : Engine.Plat) : K :=
  ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) * T.platBracket A n P / JW.Δ T.δ n

/-! ### The Markov closure is the nested plat closure: strands -/

/-- Closing the last strand by a cap and a cup on the right keeps the closure. -/
theorem tr_pc (m : ℕ) (Z : T.End (m + 1)) :
    T.tr (m + 1) Z = T.tr m (T.comp (T.cap m m) (T.comp (T.wr Z) (T.cup m m))) := by
  rw [← T.tr_wr_e m Z, ← T.comp_assoc, T.tr_comp]

theorem wrn_cup' (n i j : ℕ) (hi : i ≤ n) :
    T.wrn j (T.cup n i) = T.comp (T.eqH (by omega : n + j + 2 = n + 2 + j)) (T.cup (n + j) i) := by
  induction j with
  | zero => exact (T.id_comp _).symm
  | succ j ih =>
    show T.wr (T.wrn j (T.cup n i)) = _
    rw [ih, T.wr_comp, T.wr_eqH, T.wr_cup _ _ (by omega)]; rfl

theorem wrn_cap' (n i j : ℕ) (hi : i ≤ n) :
    T.wrn j (T.cap n i) = T.comp (T.cap (n + j) i) (T.eqH (by omega : n + 2 + j = n + j + 2)) := by
  induction j with
  | zero => exact (T.comp_id _).symm
  | succ j ih =>
    show T.wr (T.wrn j (T.cap n i)) = _
    rw [ih, T.wr_comp, T.wr_eqH, T.wr_cap _ _ (by omega)]; rfl

theorem wrn_wr {a b : ℕ} (j : ℕ) (x : T.Hom a b) :
    T.wrn j (T.wr x) = T.comp (T.eqH (by omega : b + j + 1 = b + 1 + j))
      (T.comp (T.wr (T.wrn j x)) (T.eqH (by omega : a + 1 + j = a + j + 1))) := by
  induction j with
  | zero => rw [T.eqH_self, T.eqH_self, T.comp_id, T.id_comp]; rfl
  | succ j ih =>
    show T.wr (T.wrn j (T.wr x)) = _
    rw [ih, T.wr_comp, T.wr_comp, T.wr_eqH, T.wr_eqH]; rfl

theorem wrn_eqH' {n n' : ℕ} (h : n = n') (j : ℕ) :
    T.wrn j (T.eqH h) = T.eqH (by omega : n + j = n' + j) := by
  subst h; rw [T.eqH_self, T.wrn_id]; rfl

/-- **Nested closure, padded.** The closure of `Z` on `C + k` strands is the closure on `C` strands of `Z ⊗ id_k`
between `k` nested caps and `k` nested cups at position `C`. -/
theorem tr_nestG : ∀ (k C : ℕ) (Z : T.End (C + k)),
    T.tr (C + k) Z = T.tr C (T.comp (T.capsG C C k) (T.comp (T.eqH (by omega : C + k + k = C + 2 * k))
      (T.comp (T.wrn k Z) (T.comp (T.eqH (by omega : C + 2 * k = C + k + k)) (T.cupsG C C k)))))
  | 0, C, Z => by
    show T.tr C Z = T.tr C (T.comp (T.id C) (T.comp (T.id C) (T.comp Z (T.comp (T.id C) (T.id C)))))
    rw [T.id_comp, T.id_comp, T.id_comp, T.comp_id]
  | k + 1, C, Z => by
    refine (T.tr_pc (C + k) Z).trans ?_
    rw [tr_nestG k C]
    congr 1
    rw [capsG_succ, cupsG_succ, T.wrn_comp, T.wrn_comp, T.wrn_cap' _ _ _ le_rfl, T.wrn_cup' _ _ _ le_rfl,
      T.wrn_wr]
    simp only [T.comp_assoc]
    congr 1
    rw [← T.comp_assoc (T.eqH _) (T.cap _ _), T.eqH_cap, T.comp_assoc]
    congr 1
    simp only [← T.comp_assoc]
    rw [T.comp_assoc _ (T.cup _ _) (T.eqH _), T.cup_eqH]
    simp only [T.comp_assoc, T.eqH_comp_eqH]
    simp only [← T.comp_assoc, T.eqH_comp_eqH]
    rfl

theorem tr_eqH_conj {a b : ℕ} (h : a = b) (x : T.End a) :
    T.tr b (T.comp (T.eqH h) (T.comp x (T.eqH h.symm))) = T.tr a x := by
  subst h; rw [T.eqH_self, T.id_comp, T.comp_id]

/-- `N` nested cups: strand `i` joined to strand `2N + 1 - i`. -/
noncomputable def nestCups (N : ℕ) : T.Hom 0 (N + N) :=
  T.comp (T.eqH (by omega : 0 + 2 * N = N + N)) (T.cupsG 0 0 N)

/-- `N` nested caps. -/
noncomputable def nestCaps (N : ℕ) : T.Hom (N + N) 0 :=
  T.comp (T.capsG 0 0 N) (T.eqH (by omega : N + N = 0 + 2 * N))

/-- **The nested lemma.** `tr_N x = tr_0 (nested caps ∘ (x ⊗ id_N) ∘ nested cups)`, in any `TLCat`. -/
theorem tr_eq_nest (N : ℕ) (x : T.End N) :
    T.tr N x = T.tr 0 (T.comp (T.nestCaps N) (T.comp (T.wrn N x) (T.nestCups N))) := by
  have h := T.tr_nestG N 0 (T.comp (T.eqH (by omega : N = 0 + N)) (T.comp x (T.eqH (by omega : 0 + N = N))))
  rw [T.tr_eqH_conj] at h
  rw [h, T.wrn_comp, T.wrn_comp, T.wrn_eqH', T.wrn_eqH', nestCaps, nestCups]
  simp only [T.comp_assoc]
  simp only [← T.comp_assoc, T.eqH_comp_eqH]

/-! ### A projector slides round the nested arcs to the mirror block -/

/-- **Mirror slide under cups.** On `m` nested arcs at `q`, the block of `k` strands starting `a` strands right of the
centre equals the mirror block, `a` strands left of the centre. Genericity only up to `k`. -/
theorem fsh_cupsG_mirror (C q m a k : ℕ) (hk : a + k ≤ m) (hC : q ≤ C) (hΔ : ∀ i, i < k → Δ T.δ i ≠ 0) :
    T.comp (T.fsh (C + 2 * m) (q + m + a) k) (T.cupsG C q m) =
      T.comp (T.fsh (C + 2 * m) (q + m - a - k) k) (T.cupsG C q m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | k
    · rfl
    · have ih' := ih (by omega) (fun i hi => hΔ i (by omega))
      rw [T.fsh_succ_rho_last (C + 2 * m) (q + m + a) (k + 1),
        T.fsh_succ_rho (C + 2 * m) (q + m - a - (k + 1 + 1)) (k + 1) (by omega)
          (fun i hi => hΔ i (by simpa using hi)),
        show q + m - a - (k + 1 + 1) + 1 = q + m - a - (k + 1) by omega,
        T.comp_sub_left, T.comp_sub_left, T.comp_smul_left, T.comp_smul_left, ih']
      congr 2
      have hRL : ∀ x : T.End (C + 2 * m), T.comp (x * T.fsh (C + 2 * m) (q + m + a) (k + 1)) (T.cupsG C q m) =
          T.comp (x * T.fsh (C + 2 * m) (q + m - a - (k + 1)) (k + 1)) (T.cupsG C q m) := by
        intro x; rw [T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc, ih']
      have hE : ∀ x : T.End (C + 2 * m), T.comp (x * T.e (C + 2 * m) (q + m + a + (k + 1))) (T.cupsG C q m) =
          T.comp (x * T.e (C + 2 * m) (q + m - a - (k + 1))) (T.cupsG C q m) := by
        intro x
        have hm := T.e_mirror_cupsG C q m (a + (k + 1)) (by omega) (by omega) hC
        rw [show q + m + (a + (k + 1)) = q + m + a + (k + 1) by omega,
          show q + m - (a + (k + 1)) = q + m - a - (k + 1) by omega] at hm
        rw [T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc, hm]
      have c1 : T.e (C + 2 * m) (q + m + a + (k + 1)) * T.fsh (C + 2 * m) (q + m - a - (k + 1)) (k + 1) =
          T.fsh (C + 2 * m) (q + m - a - (k + 1)) (k + 1) * T.e (C + 2 * m) (q + m + a + (k + 1)) :=
        (T.fsh_comm_e (C + 2 * m) (q + m - a - (k + 1)) (k + 1) (q + m + a + (k + 1)) (by omega)
          (by omega)).symm
      have c2 : T.fsh (C + 2 * m) (q + m + a) (k + 1) * T.fsh (C + 2 * m) (q + m - a - (k + 1)) (k + 1) =
          T.fsh (C + 2 * m) (q + m - a - (k + 1)) (k + 1) * T.fsh (C + 2 * m) (q + m + a) (k + 1) :=
        (T.fsh_comm_fsh (C + 2 * m) (q + m - a - (k + 1)) (k + 1) (q + m + a) (k + 1) (by omega)
          (by omega)).symm
      have c3 : T.e (C + 2 * m) (q + m - a - (k + 1)) * T.fsh (C + 2 * m) (q + m + a) (k + 1) =
          T.fsh (C + 2 * m) (q + m + a) (k + 1) * T.e (C + 2 * m) (q + m - a - (k + 1)) :=
        T.e_comm_fsh (C + 2 * m) (q + m - a - (k + 1)) (q + m + a) (k + 1) (by omega) (by omega)
      rw [hRL, mul_assoc, c1, ← mul_assoc, hE, c2, mul_assoc _ (T.fsh _ (q + m + a) _), ← c3, ← mul_assoc, hRL]

/-- **Mirror slide over caps** (the cup lemma in the opposite category). -/
theorem capsG_fsh_mirror (C q m a k : ℕ) (hk : a + k ≤ m) (hC : q ≤ C) (hΔ : ∀ i, i < k → Δ T.δ i ≠ 0) :
    T.comp (T.capsG C q m) (T.fsh (C + 2 * m) (q + m + a) k) =
      T.comp (T.capsG C q m) (T.fsh (C + 2 * m) (q + m - a - k) k) := by
  have h := T.opCat.fsh_cupsG_mirror C q m a k hk hC (by simpa using hΔ)
  rw [opCat_comp, opCat_comp, opCat_cupsG, opCat_fsh, opCat_fsh] at h
  exact h

/-- The same at the nested caps of `N + N` strands. -/
theorem nestCaps_fsh (N a k : ℕ) (hk : a + k ≤ N) (hΔ : ∀ i, i < k → Δ T.δ i ≠ 0) :
    T.comp (T.nestCaps N) (T.fsh (N + N) (N + a) k) = T.comp (T.nestCaps N) (T.fsh (N + N) (N - a - k) k) := by
  have h := T.capsG_fsh_mirror 0 0 N a k hk le_rfl hΔ
  rw [show 0 + N + a = N + a by omega, show 0 + N - a - k = N - a - k by omega] at h
  unfold nestCaps
  rw [T.comp_assoc, T.comp_assoc, T.eqH_fsh, T.eqH_fsh, ← T.comp_assoc, ← T.comp_assoc, h]

/-! ### `k + 1` cables closed by `k + 1` nested cabled arcs, a projector on every cable -/

theorem eqH_cancel {a b z : ℕ} (h : a = b) (h' : b = a) (Y : T.Hom z a) :
    T.comp (T.eqH h') (T.comp (T.eqH h) Y) = Y := by
  subst h; show T.comp (T.id a) (T.comp (T.id a) Y) = Y; rw [T.id_comp, T.id_comp]

theorem NS_two_mul (n k : ℕ) : NS n k + NS n k = NS n (2 * k + 1) := by
  simp only [NS_eq]; ring

example (n k : ℕ) : NS n (2 * (k + 1) - 1) = NS n (2 * k + 1) := rfl

/-- `x ⊗ id`: the `k + 1` cables of `x`, then `k + 1` straight cables, on `2k + 2` cables. -/
noncomputable def embM (n k : ℕ) (x : T.End (NS n k)) : T.End (NS n (2 * k + 1)) :=
  T.comp (T.eqH (NS_two_mul n k)) (T.comp (T.wrn (NS n k) x) (T.eqH (NS_two_mul n k).symm))

/-- The nested cups on `2k + 2` cables of `n` strands: cable `i` joined to cable `2k + 3 - i` (from `1`). -/
noncomputable def cupsNM (n k : ℕ) : T.Hom 0 (NS n (2 * k + 1)) :=
  T.comp (T.eqH (NS_two_mul n k)) (T.nestCups (NS n k))

/-- The nested caps on `2k + 2` cables. -/
noncomputable def capsNM (n k : ℕ) : T.Hom (NS n (2 * k + 1)) 0 :=
  T.comp (T.nestCaps (NS n k)) (T.eqH (NS_two_mul n k).symm)

/-- The nested lemma on cables. -/
theorem tr_eq_nestM (n k : ℕ) (x : T.End (NS n k)) :
    T.tr (NS n k) x = T.tr 0 (T.comp (T.capsNM n k) (T.comp (T.embM n k x) (T.cupsNM n k))) := by
  rw [T.tr_eq_nest (NS n k) x, capsNM, cupsNM, embM]
  simp only [T.comp_assoc]
  rw [T.eqH_cancel, T.eqH_cancel]

theorem embM_mul (n k : ℕ) (x y : T.End (NS n k)) : T.embM n k (x * y) = T.embM n k x * T.embM n k y := by
  simp only [embM, mul_def, T.wrn_comp, T.comp_assoc]
  rw [T.eqH_cancel]

theorem embM_one (n k : ℕ) : T.embM n k 1 = 1 := by
  rw [embM, one_def, T.wrn_id, T.id_comp, T.eqH_comp_eqH, T.eqH_self, one_def]

/-- The projector on cable `p`, with `p` a natural number. -/
noncomputable def blkM (n K p : ℕ) : T.End (NS n K) := T.fsh (NS n K) (n * p) n

theorem blkM_fit (n K p : ℕ) (hp : p ≤ K) : n * p + n ≤ NS n K := by
  rw [NS_eq]; have := Nat.mul_le_mul_left n (show p + 1 ≤ K + 1 by omega); rw [Nat.mul_succ] at this
  exact this

theorem PoutM_range (n K : ℕ) : T.PoutM n K = ((List.range (K + 1)).map (T.blkM n K)).prod := by
  unfold PoutM prodPcM
  rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl

theorem blkM_comm (n K p q : ℕ) (hp : p ≤ K) (hq : q ≤ K) :
    T.blkM n K p * T.blkM n K q = T.blkM n K q * T.blkM n K p := by
  unfold blkM
  rcases lt_trichotomy p q with h | rfl | h
  · have := Nat.mul_le_mul_left n (show p + 1 ≤ q by omega); rw [Nat.mul_succ] at this
    exact T.fsh_comm_fsh _ _ _ _ _ this (blkM_fit n K q hq)
  · rfl
  · have := Nat.mul_le_mul_left n (show q + 1 ≤ p by omega); rw [Nat.mul_succ] at this
    exact (T.fsh_comm_fsh _ _ _ _ _ this (blkM_fit n K p hp)).symm

theorem blkM_idem (n K p : ℕ) (hp : p ≤ K) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    T.blkM n K p * T.blkM n K p = T.blkM n K p := by
  unfold blkM
  refine JW.idem (T.tlShift (NS n K) _) n ?_ (fun j hj => hΔ j hj)
  show n ≤ NS n K - n * p
  have := blkM_fit n K p hp; omega

theorem blkM_comm_prod (n K p : ℕ) (hp : p ≤ K) :
    ∀ qs : List ℕ, (∀ q ∈ qs, q ≤ K) →
      T.blkM n K p * (qs.map (T.blkM n K)).prod = (qs.map (T.blkM n K)).prod * T.blkM n K p
  | [], _ => by simp
  | q :: qs, h => by
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, T.blkM_comm n K p q hp (h q List.mem_cons_self), mul_assoc,
      blkM_comm_prod n K p hp qs (fun q' h' => h q' (List.mem_cons_of_mem _ h')), mul_assoc]

theorem prod_comm_prod (n K : ℕ) :
    ∀ ps qs : List ℕ, (∀ p ∈ ps, p ≤ K) → (∀ q ∈ qs, q ≤ K) →
      (ps.map (T.blkM n K)).prod * (qs.map (T.blkM n K)).prod =
        (qs.map (T.blkM n K)).prod * (ps.map (T.blkM n K)).prod
  | [], _, _, _ => by simp
  | p :: ps, qs, hp, hq => by
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, prod_comm_prod n K ps qs (fun p' h' => hp p' (List.mem_cons_of_mem _ h')) hq,
      ← mul_assoc, T.blkM_comm_prod n K p (hp p List.mem_cons_self) qs hq, mul_assoc]

/-- A projector on a cable already in the product is absorbed. -/
theorem blkM_absorb (n K p : ℕ) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    ∀ ps : List ℕ, p ∈ ps → (∀ q ∈ ps, q ≤ K) →
      T.blkM n K p * (ps.map (T.blkM n K)).prod = (ps.map (T.blkM n K)).prod
  | [], h, _ => by simp at h
  | q :: ps, h, hK => by
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · rw [← mul_assoc, T.blkM_idem n K p (hK p List.mem_cons_self) hΔ]
    · rw [← mul_assoc, T.blkM_comm n K p q (hK p (List.mem_cons_of_mem _ h')) (hK q List.mem_cons_self),
        mul_assoc, blkM_absorb n K p hΔ ps h' (fun q' h'' => hK q' (List.mem_cons_of_mem _ h''))]

theorem embM_blkM (n k p : ℕ) (hp : p ≤ k) : T.embM n k (T.blkM n k p) = T.blkM n (2 * k + 1) p := by
  rw [embM, blkM, T.wrn_fsh' _ _ _ _ (blkM_fit n k p hp), ← T.comp_assoc, T.eqH_fsh, T.comp_assoc,
    T.eqH_comp_eqH, T.eqH_self, T.comp_id]; rfl

theorem embM_prod (n k : ℕ) :
    ∀ ps : List ℕ, (∀ p ∈ ps, p ≤ k) →
      T.embM n k (ps.map (T.blkM n k)).prod = (ps.map (T.blkM n (2 * k + 1))).prod
  | [], _ => by simp [T.embM_one]
  | p :: ps, h => by
    simp only [List.map_cons, List.prod_cons]
    rw [T.embM_mul, T.embM_blkM n k p (h p List.mem_cons_self),
      embM_prod n k ps (fun q h' => h q (List.mem_cons_of_mem _ h'))]

theorem embM_crossM (A : K) (n k : ℕ) (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) :
    T.embM n k (T.crossM A n k l) = T.crossM A n (2 * k + 1) l := by
  have hfit : n * (l.natAbs - 1) + n + n ≤ NS n k := by
    have := blkM_fit n k l.natAbs hl.2
    have e : n * l.natAbs = n * (l.natAbs - 1) + n := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  rw [embM, crossM, T.wrn_Xab _ _ _ _ _ hfit, ← T.comp_assoc, ← T.Xab_eqH, T.comp_assoc, T.eqH_comp_eqH,
    T.eqH_self, T.comp_id]; rfl

theorem embM_cableM (A : K) (n k : ℕ) : ∀ w : List ℤ, Valid k w →
    T.embM n k (T.cableM A n k w) = T.cableM A n (2 * k + 1) w
  | [], _ => T.embM_one n k
  | l :: w, hv => by
    rw [cableM, cableM, T.embM_mul, embM_cableM A n k w hv.tail, T.embM_crossM A n k l hv.head]

/-- All `2k + 2` cable projectors: those on the first `k + 1` cables, then those on the return cables. -/
theorem PoutM_split (n k : ℕ) :
    T.PoutM n (2 * k + 1) = ((List.range (k + 1)).map (T.blkM n (2 * k + 1))).prod *
      ((List.range (k + 1)).map (fun j => T.blkM n (2 * k + 1) (k + 1 + j))).prod := by
  rw [PoutM_range, show 2 * k + 1 + 1 = (k + 1) + (k + 1) by omega, List.range_add, List.map_append,
    List.prod_append, List.map_map]; rfl

/-- **The cabled mirror slide.** Over the nested caps, the projector on return cable `k + 1 + j` equals the one on
cable `k - j` (cables numbered from `0`). -/
theorem capsNM_blkM (n k j : ℕ) (hj : j ≤ k) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) :
    T.comp (T.capsNM n k) (T.blkM n (2 * k + 1) (k + 1 + j)) =
      T.comp (T.capsNM n k) (T.blkM n (2 * k + 1) (k - j)) := by
  have hN : NS n k = n * (k - j) + n * j + n := by
    rw [NS_eq, show k + 1 = (k - j) + j + 1 by omega]; ring
  have h := T.nestCaps_fsh (NS n k) (n * j) n (by omega) (fun i hi => hΔ i hi)
  rw [show NS n k + n * j = n * (k + 1 + j) by rw [NS_eq]; ring,
    show NS n k - n * j - n = n * (k - j) by omega] at h
  rw [capsNM, blkM, blkM, T.comp_assoc, T.comp_assoc, T.eqH_fsh, T.eqH_fsh, ← T.comp_assoc,
    ← T.comp_assoc, h]

/-- Sliding the return-cable projectors round the caps onto cables already carrying a projector. -/
theorem capsNM_slide (n k : ℕ) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) :
    ∀ js : List ℕ, (∀ j ∈ js, j ≤ k) → ∀ X : T.End (NS n (2 * k + 1)),
      (∀ p ≤ k, T.blkM n (2 * k + 1) p * X = X) →
      T.comp (T.capsNM n k) ((js.map (fun j => T.blkM n (2 * k + 1) (k + 1 + j))).prod * X) =
        T.comp (T.capsNM n k) X
  | [], _, X, _ => by simp
  | j :: js, hjs, X, hX => by
    have hj := hjs j List.mem_cons_self
    have hjs' : ∀ j' ∈ js, j' ≤ k := fun j' h' => hjs j' (List.mem_cons_of_mem _ h')
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, mul_def, ← T.comp_assoc, T.capsNM_blkM n k j hj hΔ, T.comp_assoc, ← mul_def]
    have hc : T.blkM n (2 * k + 1) (k - j) * (js.map (fun j => T.blkM n (2 * k + 1) (k + 1 + j))).prod =
        (js.map (fun j => T.blkM n (2 * k + 1) (k + 1 + j))).prod * T.blkM n (2 * k + 1) (k - j) := by
      have := T.blkM_comm_prod n (2 * k + 1) (k - j) (by omega) (js.map (fun j => k + 1 + j))
        (by intro q hq; obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hq; have := hjs' j' hj'; omega)
      rw [List.map_map] at this; exact this
    rw [← mul_assoc, hc, mul_assoc, hX (k - j) (by omega), capsNM_slide n k hΔ js hjs' X hX]

/-- **The nested lemma with projectors.** Projectors on all `2k + 2` cables, `x` on the first `k + 1`, closed by
the nested caps and cups: the closure of `PoutM · x` on `k + 1` cables. Needs `Δ_j ≠ 0` for `j < n` (the slide
and the idempotence). -/
theorem tr_nest_PoutM (n k : ℕ) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) (x : T.End (NS n k)) :
    T.tr 0 (T.comp (T.capsNM n k) (T.comp (T.PoutM n (2 * k + 1) * T.embM n k x) (T.cupsNM n k))) =
      T.tr (NS n k) (T.PoutM n k * x) := by
  have hL : ∀ p ∈ List.range (k + 1), p ≤ k := fun p hp => by simp at hp; omega
  have hL' : ∀ p ∈ List.range (k + 1), p ≤ 2 * k + 1 := fun p hp => by simp at hp; omega
  have hR : ∀ q ∈ (List.range (k + 1)).map (fun j => k + 1 + j), q ≤ 2 * k + 1 := by
    intro q hq; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq; simp at hj; omega
  rw [T.tr_eq_nestM n k, T.embM_mul, T.PoutM_range n k, T.embM_prod n k _ hL, T.PoutM_split]
  have hcomm := T.prod_comm_prod n (2 * k + 1) (List.range (k + 1)) ((List.range (k + 1)).map (fun j => k + 1 + j))
    hL' hR
  simp only [List.map_map, Function.comp_def] at hcomm
  rw [hcomm, mul_assoc, ← T.comp_assoc, ← T.comp_assoc]
  congr 2
  refine T.capsNM_slide n k hΔ (List.range (k + 1)) (fun j hj => by simp at hj; omega) _ ?_
  intro p hp
  rw [← mul_assoc, T.blkM_absorb n (2 * k + 1) p hΔ _ (by simp; omega) hL']

/-- **The nested plat, projectors once.** The Markov closure of a `(k + 1)`-braid, drawn as the nested
`(2k + 2)`-plat with a projector on every cable, has the Kauffman–Lins closure value of the braid. -/
theorem tr_nested_plat_cableM (A : K) (n k : ℕ) (w : List ℤ) (hv : Valid k w) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    T.tr 0 (T.comp (T.capsNM n k) (T.comp (T.PoutM n (2 * k + 1) * T.cableM A n (2 * k + 1) w) (T.cupsNM n k))) =
      T.tr (NS n k) (T.PoutM n k * T.cableM A n k w) := by
  rw [← T.embM_cableM A n k w hv, T.tr_nest_PoutM n k hΔ]

/-- **The Kauffman–Lins invariant of a Markov closure, in nested-plat form.** -/
theorem klJonesM_eq_nested (A : K) (n k : ℕ) (w : List ℤ) (hv : Valid k w) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    T.klJonesM A n k w = ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
      T.tr 0 (T.comp (T.capsNM n k) (T.comp (T.PoutM n (2 * k + 1) * T.cableM A n (2 * k + 1) w) (T.cupsNM n k)))
        / Δ T.δ n := by
  rw [T.tr_nested_plat_cableM A n k w hv hΔ]; rfl

theorem cupsG_congr_m (C q : ℕ) {m m' : ℕ} (h : m = m') :
    T.cupsG C q m' = T.comp (T.eqH (by omega : C + 2 * m = C + 2 * m')) (T.cupsG C q m) := by
  subst h; rw [T.eqH_self, T.id_comp]

/-! ### The nested insertion plan and the Markov trace -/

theorem tr_mul_swap {N : ℕ} (x y : T.End N) : T.tr N (x * y) = T.tr N (y * x) := by
  rw [T.mul_def, T.mul_def, T.tr_comp]

/-! ### Casts -/

/-- Conjugation by the cast `eqH h`. -/
noncomputable def conjH {a b : ℕ} (h : a = b) (x : T.End a) : T.End b :=
  T.comp (T.eqH h) (T.comp x (T.eqH h.symm))

theorem conjH_mul {a b : ℕ} (h : a = b) (x y : T.End a) : T.conjH h (x * y) = T.conjH h x * T.conjH h y := by
  subst h; simp only [conjH, T.eqH_self, T.id_comp, T.comp_id]

theorem conjH_one {a b : ℕ} (h : a = b) : T.conjH h 1 = 1 := by
  subst h; simp only [conjH, T.eqH_self, T.id_comp, T.comp_id]

theorem conjH_Xab {a b : ℕ} (h : a = b) (B : K) (p c d : ℕ) : T.conjH h (T.Xab B a p c d) = T.Xab B b p c d := by
  subst h; simp only [conjH, T.eqH_self, T.id_comp, T.comp_id]

theorem conjH_fsh {a b : ℕ} (h : a = b) (p c : ℕ) : T.conjH h (T.fsh a p c) = T.fsh b p c := by
  subst h; simp only [conjH, T.eqH_self, T.id_comp, T.comp_id]

theorem conjH_wrn {a b : ℕ} (h : a = b) (j : ℕ) (h' : a + j = b + j) (x : T.End a) :
    T.conjH h' (T.wrn j x) = T.wrn j (T.conjH h x) := by
  subst h; simp only [conjH, T.eqH_self, T.id_comp, T.comp_id]

/-- A closure read through a cast. -/
theorem closure_conjH {a b : ℕ} (h : a = b) (caps : T.Hom a 0) (M : T.End a) (cups : T.Hom 0 a) :
    T.comp caps (T.comp M cups) =
      T.comp (T.comp caps (T.eqH h.symm)) (T.comp (T.conjH h M) (T.comp (T.eqH h) cups)) := by
  subst h; simp only [conjH, T.eqH_self, T.id_comp, T.comp_id]

theorem tgtN_NS (n : ℕ) (k : ℕ) : tgtN n (k + 1) = NS n k := by
  rw [tgtN_eq, NS_eq]; ring

/-! ### The word and the projectors -/

theorem conjH_crossK (A : K) (n L k : ℕ) (h : tgtN n L = NS n k) (l : ℤ) :
    T.conjH h (T.crossK A n L l) = T.crossM A n k l := by
  rw [crossK, conjH_Xab, crossM, tgtN_eq, mul_comm]

theorem conjH_cableK (A : K) (n L k : ℕ) (h : tgtN n L = NS n k) :
    ∀ w, T.conjH h (T.cableK A n L w) = T.cableM A n k w
  | [] => T.conjH_one h
  | l :: w => by rw [cableK, cableM, conjH_mul, conjH_cableK A n L k h w, conjH_crossK]

theorem wrn_prod_blkM (n K : ℕ) : ∀ ps : List ℕ, (∀ p ∈ ps, p ≤ K) →
    T.wrn n ((ps.map (T.blkM n K)).prod) = (ps.map (T.blkM n (K + 1))).prod
  | [], _ => by show T.wrn n (T.id _) = T.id _; exact T.wrn_id _ _
  | p :: ps, h => by
    simp only [List.map_cons, List.prod_cons]
    rw [mul_def, T.wrn_comp, wrn_prod_blkM n K ps (fun q hq => h q (List.mem_cons_of_mem _ hq)), blkM,
      T.wrn_fsh' _ _ _ _ (blkM_fit n K p (h p List.mem_cons_self))]
    rfl

theorem PoutM_succ (n k : ℕ) :
    T.PoutM n (k + 1) = T.comp (T.wrn n (T.PoutM n k)) (T.blkM n (k + 1) (k + 1)) := by
  rw [T.PoutM_range n (k + 1), show List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] from List.range_succ,
    List.map_append, List.prod_append, T.PoutM_range n k, T.wrn_prod_blkM n k _ (fun p hp => by simp at hp; omega)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_def]
  rfl

theorem conjH_PoutC (n : ℕ) : ∀ k (h : tgtN n (k + 1) = NS n k), T.conjH h (T.PoutC n (k + 1)) = T.PoutM n k
  | 0, h => by
    show T.conjH (a := tgtN n 0 + n) (b := NS n 0) h
      (T.wrn n (T.PoutC n 0) * T.fsh (tgtN n 0 + n) (tgtN n 0) n) = _
    rw [conjH_mul, show T.wrn n (T.PoutC n 0) = 1 from T.wrn_id _ _, conjH_one, one_mul, conjH_fsh, PoutM_range]
    simp [blkM, tgtN]
  | k + 1, h => by
    show T.conjH (a := tgtN n (k + 1) + n) (b := NS n k + n) h
      (T.wrn n (T.PoutC n (k + 1)) * T.fsh (tgtN n (k + 1) + n) (tgtN n (k + 1)) n) = _
    rw [conjH_mul, T.conjH_wrn (tgtN_NS n k) n h, conjH_PoutC n k, conjH_fsh, PoutM_succ, blkM, tgtN_eq,
      mul_comm (k + 1) n, mul_def]
    rfl

/-! ### The nested cups and caps of the insertion plan are the nested arcs -/

theorem nestedPlan_succ (m : ℕ) : nestedPlan (m + 1) = m :: nestedPlan m := by
  simp [nestedPlan, List.range_succ]

theorem tgtN_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : tgtN n a ≤ tgtN n b := by
  rw [tgtN_eq, tgtN_eq]; exact Nat.mul_le_mul_right n h

theorem insC_cupsG (n m : ℕ) : ∀ j, T.insC n m j =
    T.comp (T.eqH (by show _ = tgtN n (m + j) + n + n; omega : tgtN n (m + j) + 2 * n = tgtN n (m + j + 2)))
      (T.cupsG (tgtN n (m + j)) (tgtN n m) n)
  | 0 => rfl
  | j + 1 => by
    show T.wrn n (T.insC n m j) = _
    rw [insC_cupsG n m j, T.wrn_comp, T.wrn_eqH, T.wrn_cupsG _ _ _ _ (tgtN_mono n (by omega)), ← T.comp_assoc,
      T.eqH_comp_eqH]
    rfl

theorem insCK_cupsG (n m K : ℕ) (hmK : m ≤ K) : T.insCK n m K =
    T.comp (T.eqH (by show _ = tgtN n K + n + n; omega : tgtN n K + 2 * n = tgtN n (K + 2)))
      (T.cupsG (tgtN n K) (tgtN n m) n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmK
  rw [insCK_eq, insC_cupsG]

theorem wrn_capsG (C q m j : ℕ) (hq : q ≤ C) :
    T.wrn j (T.capsG C q m) = T.comp (T.capsG (C + j) q m) (T.eqH (by omega : C + 2 * m + j = C + j + 2 * m)) := by
  induction m with
  | zero => show T.wrn j (T.id C) = T.comp (T.id (C + j)) (T.id (C + j)); rw [T.wrn_id, T.comp_id]
  | succ m ih =>
    show T.wrn j (T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m))) =
      T.comp (T.comp (T.capsG (C + j) q m) (T.cap (C + j + 2 * m) (q + m)))
        (T.eqH (by omega : C + 2 * m + 2 + j = C + j + 2 * m + 2))
    rw [T.wrn_comp, ih, T.wrn_cap' _ _ _ (by omega), T.comp_assoc, ← T.comp_assoc (T.eqH _) (T.cap _ _), T.eqH_cap,
      T.comp_assoc, T.eqH_comp_eqH, T.comp_assoc]

theorem insCap_capsG (n m : ℕ) : ∀ j, T.insCap n m j =
    T.comp (T.capsG (tgtN n (m + j)) (tgtN n m) n)
      (T.eqH (by show tgtN n (m + j) + n + n = _; omega : tgtN n (m + j + 2) = tgtN n (m + j) + 2 * n))
  | 0 => rfl
  | j + 1 => by
    show T.wrn n (T.insCap n m j) = _
    rw [insCap_capsG n m j, T.wrn_comp, T.wrn_eqH, T.wrn_capsG _ _ _ _ (tgtN_mono n (by omega)), T.comp_assoc,
      T.eqH_comp_eqH]
    rfl

theorem insCapK_capsG (n m K : ℕ) (hmK : m ≤ K) : T.insCapK n m K =
    T.comp (T.capsG (tgtN n K) (tgtN n m) n)
      (T.eqH (by show tgtN n K + n + n = _; omega : tgtN n (K + 2) = tgtN n K + 2 * n)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmK
  rw [insCapK_eq, insCap_capsG]

theorem cups_step {C q N M n : ℕ} (hC : 0 + 2 * M = C) (hq : 0 + M = q) (e1 : C + 2 * n = N)
    (e' : 0 + 2 * (M + n) = N) :
    T.comp (T.comp (T.eqH e1) (T.cupsG C q n)) (T.comp (T.eqH hC) (T.cupsG 0 0 M)) =
      T.comp (T.eqH e') (T.cupsG 0 0 (M + n)) := by
  subst hC hq e1
  rw [T.eqH_self, T.eqH_self, T.id_comp, T.id_comp, T.cupsG_add 0 0 M n]

theorem caps_step {C q N M n : ℕ} (hC : C = 0 + 2 * M) (hq : q = 0 + M) (e1 : N = C + 2 * n)
    (e' : N = 0 + 2 * (M + n)) :
    T.comp (T.comp (T.capsG 0 0 M) (T.eqH hC)) (T.comp (T.capsG C q n) (T.eqH e1)) =
      T.comp (T.capsG 0 0 (M + n)) (T.eqH e') := by
  subst hC hq e1
  rw [T.eqH_self, T.eqH_self, T.comp_id, T.comp_id, T.capsG_add 0 0 M n]

/-- The cups of the nested insertion plan are `n m` nested cups. -/
theorem cupsOfK_nested (n : ℕ) : ∀ m, T.cupsOfK n (nestedPlan m) (2 * m) =
    T.comp (T.eqH (by rw [tgtN_eq]; ring : 0 + 2 * (n * m) = tgtN n (2 * m))) (T.cupsG 0 0 (n * m))
  | 0 => by show T.id 0 = T.comp (T.id 0) (T.id 0); rw [T.comp_id]
  | m + 1 => by
    rw [nestedPlan_succ]
    show T.comp (T.insCK n m (2 * m)) (T.cupsOfK n (nestedPlan m) (2 * m)) = _
    rw [T.insCK_cupsG n m (2 * m) (by omega), cupsOfK_nested n m]
    exact T.cups_step (by rw [tgtN_eq]; ring) (by rw [tgtN_eq]; ring) _ _

/-- The caps of the nested insertion plan are `n m` nested caps. -/
theorem capsOfK_nested (n : ℕ) : ∀ m, T.capsOfK n (nestedPlan m) (2 * m) =
    T.comp (T.capsG 0 0 (n * m)) (T.eqH (by rw [tgtN_eq]; ring : tgtN n (2 * m) = 0 + 2 * (n * m)))
  | 0 => by show T.id 0 = T.comp (T.id 0) (T.id 0); rw [T.comp_id]
  | m + 1 => by
    rw [nestedPlan_succ]
    show T.comp (T.capsOfK n (nestedPlan m) (2 * m)) (T.insCapK n m (2 * m)) = _
    rw [T.insCapK_capsG n m (2 * m) (by omega), capsOfK_nested n m]
    exact T.caps_step (by rw [tgtN_eq]; ring) (by rw [tgtN_eq]; ring) _ _

theorem capsG_congr_m (C q : ℕ) {m m' : ℕ} (h : m = m') :
    T.capsG C q m' = T.comp (T.capsG C q m) (T.eqH (by omega : C + 2 * m' = C + 2 * m)) := by
  subst h; rw [T.eqH_self, T.comp_id]

theorem cupsOfK_nestedM (n k : ℕ) (h : tgtN n (2 * (k + 1)) = NS n (2 * k + 1)) :
    T.comp (T.eqH h) (T.cupsOfK n (nestedPlan (k + 1)) (2 * (k + 1))) = T.cupsNM n k := by
  rw [cupsOfK_nested, cupsNM, nestCups, T.cupsG_congr_m 0 0 (NS_eq n k)]
  simp only [← T.comp_assoc, T.eqH_comp_eqH]

theorem capsOfK_nestedM (n k : ℕ) (h : tgtN n (2 * (k + 1)) = NS n (2 * k + 1)) :
    T.comp (T.capsOfK n (nestedPlan (k + 1)) (2 * (k + 1))) (T.eqH h.symm) = T.capsNM n k := by
  rw [capsOfK_nested, capsNM, nestCaps, T.capsG_congr_m 0 0 (NS_eq n k).symm]
  simp only [T.comp_assoc, T.eqH_comp_eqH]

/-! ### Pout on both sides is Pout once -/

theorem nestCups_fsh (N a k : ℕ) (hk : a + k ≤ N) (hΔ : ∀ i, i < k → Δ T.δ i ≠ 0) :
    T.comp (T.fsh (N + N) (N + a) k) (T.nestCups N) = T.comp (T.fsh (N + N) (N - a - k) k) (T.nestCups N) := by
  have h := T.fsh_cupsG_mirror 0 0 N a k hk le_rfl hΔ
  rw [show 0 + N + a = N + a by omega, show 0 + N - a - k = N - a - k by omega] at h
  unfold nestCups
  rw [← T.comp_assoc, ← T.comp_assoc, ← T.eqH_fsh, ← T.eqH_fsh, T.comp_assoc, T.comp_assoc, h]

/-- Under the nested cups, the projector on return cable `k + 1 + j` equals the one on cable `k - j`. -/
theorem cupsNM_blkM (n k j : ℕ) (hj : j ≤ k) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) :
    T.comp (T.blkM n (2 * k + 1) (k + 1 + j)) (T.cupsNM n k) =
      T.comp (T.blkM n (2 * k + 1) (k - j)) (T.cupsNM n k) := by
  have hN : NS n k = n * (k - j) + n * j + n := by
    rw [NS_eq, show k + 1 = (k - j) + j + 1 by omega]; ring
  have h := T.nestCups_fsh (NS n k) (n * j) n (by omega) (fun i hi => hΔ i hi)
  rw [show NS n k + n * j = n * (k + 1 + j) by rw [NS_eq]; ring,
    show NS n k - n * j - n = n * (k - j) by omega] at h
  rw [cupsNM, blkM, blkM, ← T.comp_assoc, ← T.comp_assoc, ← T.eqH_fsh, ← T.eqH_fsh, T.comp_assoc,
    T.comp_assoc, h]

theorem cupsNM_slide (n k : ℕ) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) :
    ∀ js : List ℕ, (∀ j ∈ js, j ≤ k) → ∀ X : T.End (NS n (2 * k + 1)),
      (∀ p ≤ k, X * T.blkM n (2 * k + 1) p = X) →
      T.comp (X * (js.map (fun j => T.blkM n (2 * k + 1) (k + 1 + j))).prod) (T.cupsNM n k) =
        T.comp X (T.cupsNM n k)
  | [], _, X, _ => by simp
  | j :: js, hjs, X, hX => by
    have hj := hjs j List.mem_cons_self
    have hjs' : ∀ j' ∈ js, j' ≤ k := fun j' h' => hjs j' (List.mem_cons_of_mem _ h')
    have hc : ∀ p ≤ 2 * k + 1, T.blkM n (2 * k + 1) p * (js.map (fun j => T.blkM n (2 * k + 1) (k + 1 + j))).prod =
        (js.map (fun j => T.blkM n (2 * k + 1) (k + 1 + j))).prod * T.blkM n (2 * k + 1) p := by
      intro p hp
      have := T.blkM_comm_prod n (2 * k + 1) p hp (js.map (fun j => k + 1 + j))
        (by intro q hq; obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hq; have := hjs' j' hj'; omega)
      rw [List.map_map] at this; exact this
    simp only [List.map_cons, List.prod_cons]
    rw [hc (k + 1 + j) (by omega), ← mul_assoc, T.mul_def (X * _) (T.blkM _ _ (k + 1 + j)), T.comp_assoc,
      T.cupsNM_blkM n k j hj hΔ, ← T.comp_assoc, ← T.mul_def, mul_assoc, ← hc (k - j) (by omega), ← mul_assoc,
      hX (k - j) (by omega), cupsNM_slide n k hΔ js hjs' X hX]

theorem prod_absorb (n K : ℕ) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) (ps : List ℕ) (hps : ∀ q ∈ ps, q ≤ K) :
    ∀ qs : List ℕ, (∀ q ∈ qs, q ∈ ps) →
      (qs.map (T.blkM n K)).prod * (ps.map (T.blkM n K)).prod = (ps.map (T.blkM n K)).prod
  | [], _ => by simp
  | q :: qs, h => by
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, prod_absorb n K hΔ ps hps qs (fun q' h' => h q' (List.mem_cons_of_mem _ h')),
      T.blkM_absorb n K q hΔ ps (h q List.mem_cons_self) hps]

theorem PoutM_idem (n k : ℕ) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) : T.PoutM n k * T.PoutM n k = T.PoutM n k := by
  rw [T.PoutM_range]
  exact T.prod_absorb n k hΔ _ (fun q hq => by simp at hq; omega) _ (fun q hq => hq)

/-- Over the nested cups, the projectors on the return cables are absorbed by those on the first `k + 1`. -/
theorem PoutM_cupsNM (n k : ℕ) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    T.comp (T.PoutM n (2 * k + 1)) (T.cupsNM n k) = T.comp (T.embM n k (T.PoutM n k)) (T.cupsNM n k) := by
  have hL : ∀ p ∈ List.range (k + 1), p ≤ k := fun p hp => by simp at hp; omega
  have hL' : ∀ p ∈ List.range (k + 1), p ≤ 2 * k + 1 := fun p hp => by simp at hp; omega
  rw [T.PoutM_split, T.PoutM_range n k, T.embM_prod n k _ hL]
  refine T.cupsNM_slide n k hΔ (List.range (k + 1)) hL _ ?_
  intro p hp
  rw [← T.blkM_comm_prod n (2 * k + 1) p (by omega) _ hL',
    T.blkM_absorb n (2 * k + 1) p hΔ _ (by simp; omega) hL']

/-- **The nested plat with projectors on both sides of the word.** -/
theorem tr_nested_plat_PoutM2 (A : K) (n k : ℕ) (w : List ℤ) (hv : Valid k w) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    T.tr 0 (T.comp (T.capsNM n k) (T.comp (T.PoutM n (2 * k + 1) * T.cableM A n (2 * k + 1) w *
      T.PoutM n (2 * k + 1)) (T.cupsNM n k))) = T.tr (NS n k) (T.PoutM n k * T.cableM A n k w) := by
  have e : ∀ E : T.End (NS n (2 * k + 1)),
      T.comp (T.PoutM n (2 * k + 1) * E * T.PoutM n (2 * k + 1)) (T.cupsNM n k) =
        T.comp (T.PoutM n (2 * k + 1) * E * T.embM n k (T.PoutM n k)) (T.cupsNM n k) := by
    intro E
    rw [T.mul_def (_ * E), T.comp_assoc, T.PoutM_cupsNM n k hΔ, ← T.comp_assoc, ← T.mul_def]
  rw [← T.embM_cableM A n k w hv, e, mul_assoc, ← T.embM_mul, T.tr_nest_PoutM n k hΔ, T.tr_mul_swap,
    mul_assoc, T.PoutM_idem n k hΔ, T.tr_mul_swap]

/-! ### The bracket of the nested insertion plan -/

/-- **The plat bracket of the nested insertion plan is the Markov trace.**  For a word on `k + 1` strands, the
bracket of the `2k + 2`-cable nested plat (insertion plan `nestedPlan (k + 1)` at the bottom and the top, `PoutC` on
both sides of the word) equals the closure `tr (PoutM · cableM)` of `klJonesM`. -/
theorem platBracketPlan_nested_eq_trM (A : K) (n k : ℕ) (w : List ℤ) (hv : Valid k w)
    (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    T.platBracketPlan A n (2 * (k + 1)) (nestedPlan (k + 1)) (nestedPlan (k + 1)) w =
      T.tr (NS n k) (T.PoutM n k * T.cableM A n k w) := by
  have h : tgtN n (2 * (k + 1)) = NS n (2 * k + 1) := tgtN_NS n (2 * k + 1)
  unfold platBracketPlan
  rw [T.closure_conjH h, conjH_mul, conjH_mul, T.conjH_cableK A n _ (2 * k + 1) h,
    show T.conjH h (T.PoutC n (2 * (k + 1))) = T.PoutM n (2 * k + 1) from T.conjH_PoutC n (2 * k + 1) h,
    T.capsOfK_nestedM n k h, T.cupsOfK_nestedM n k h]
  exact T.tr_nested_plat_PoutM2 A n k w hv hΔ

/-! ### Headlines on plats -/

/-- **The nested-plat lemma.**  The plat bracket of `Plat.ofBraid (k + 1) w` (the Markov closure of a `(k + 1)`-braid
drawn as the `(2k + 2)`-plat with the nested pairings `(i, 2k + 3 − i)` at the bottom and the top, no extra
crossings) is the Kauffman–Lins Markov closure `tr (PoutM · cableM)` of the braid, for every `Valid k` word, in every
Temperley–Lieb category with `Δ_j ≠ 0` for `j < n`. -/
theorem platBracket_ofBraid (A : K) (n k : ℕ) (w : List ℤ) (hv : Valid k w) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    T.platBracket A n (ofBraid (k + 1) w) = T.tr (NS n k) (T.PoutM n k * T.cableM A n k w) := by
  unfold platBracket
  simp only [ofBraid, cupPlan_nested]
  exact T.platBracketPlan_nested_eq_trM A n k w hv hΔ

/-- **The plat invariant of a Markov closure is the Markov invariant**: `klJonesP` of `Plat.ofBraid (k + 1) w` is
`klJonesM` of `w` (the plat writhe of the nested plat is the exponent sum, `platWrithe_ofBraid`). -/
theorem klJonesP_ofBraid (A : K) (n k : ℕ) (w : List ℤ) (hv : Valid k w) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) :
    T.klJonesP A n (ofBraid (k + 1) w) = T.klJonesM A n k w := by
  rw [klJonesP, T.platBracket_ofBraid A n k w hv hΔ, platWrithe_ofBraid k w hv]
  rfl

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.tr_eq_nest
#print axioms JonesRec.TLC.TLCat.fsh_cupsG_mirror
#print axioms JonesRec.TLC.TLCat.tr_nest_PoutM
#print axioms JonesRec.TLC.TLCat.tr_nested_plat_cableM
#print axioms JonesRec.TLC.TLCat.cupsOfK_nestedM
#print axioms JonesRec.TLC.TLCat.capsOfK_nestedM
#print axioms JonesRec.TLC.TLCat.tr_nested_plat_PoutM2
#print axioms JonesRec.TLC.TLCat.platBracketPlan_nested_eq_trM
#print axioms JonesRec.TLC.TLCat.platBracket_ofBraid
#print axioms JonesRec.TLC.TLCat.klJonesP_ofBraid
