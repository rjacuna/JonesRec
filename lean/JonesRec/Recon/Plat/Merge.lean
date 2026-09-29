import JonesRec.Recon.Plat.Word
import JonesRec.Recon.MStrand.Merge

/-!
# Merging the cable projectors of a plat knot

`Recon/Plat/Word.lean` writes the plat bracket as the closure `tr (PoutM · cableW (platWord P))` on the `2b`
cables, the braid followed by the cabled cup–caps of the pairings.  This file proves that for a plat knot the `2b`
cable projectors merge into `f_n` on the first cable (`tr_PoutP_knot`), and then, as for Markov closures
(`Recon/MStrand/Cut.lean`), that closing the other cables and taking the augmentation gives the bracket
(`tr_PoutP_cable`).  The genericity needed is `Δ_j ≠ 0` for `j < n` only.

* **Across a cup or a cap.**  A projector on one leg of a cabled cup equals one on the other leg (`fsh_Ecab`;
  below the cap, `Ecab_fsh`, the cup lemma in the opposite category), from `fsh_cupsG_slide'`, the library's slide
  with genericity only up to the block size.  Blocks to the left or right of a cabled cup pass it
  (`fsh_cup_left`, `fsh_cupsG_left`, `fsh_cupsNN_left`, `fsh_cupsNN_right`).
* **Across the cups of an insertion plan.**  `planPartner plan c` is the cable joined to cable `c` (from `0`) by
  the cups of the plan: the head `m` joins `m` and `m + 1`, the other cables are the tail's.  A projector on cable
  `c` just above the cups equals one on `planPartner plan c` (`cupsOfK_slide`), and just below the caps likewise
  (`capsOfK_slide'`, through `opCat_cupsOfK`).  On the cables of `KLJonesM` these are `PcM_mul_Eword` and
  `Eword_mul_PcM`.
* **Abstract merge** (`Recon.M.tr_merge_rel`).  Commuting projectors, idempotent at `0`, a relation along which one
  moves round the closure past any `Q` commuting with all of them, every index related to `0`: the projectors on any
  list of indices are absorbed into the one at `0`.  For a plat the relation (`platRel`) is `i ~ σ_bot i` (across
  the cups) and `i ~ π⁻¹ σ_top π i` (up through the braid, across the caps, down again), and `tr_PoutP_merge` is
  the merge under the hypothesis that it connects every cable to cable `0`.
* **Pairings.**  The peel of a non-crossing pairing pairs each position with the one at its partner index
  (`peel_isPair`); the pairs are then disjoint (`flat_nodup`, a count: `2 · #pairs` positions cover all `L`), so
  `partner p (c + 1) = planPartner (cupPlan L p) c + 1` (`partner_eq_planPartner`).  `planPartner` is a
  fixed-point-free involution (`planPartner_invol`).
* **Orbits** (`InvPair`).  For fixed-point-free involutions `a`, `τ` of `1, …, L`, the iterates of `f = a ∘ τ`
  return within `L` steps (`period`, pigeonhole), `orbitMin` is constant on orbits and is counted by `orbitCount`
  once per orbit, and `s`, `a s` never share an orbit (`bipartite`: `a f^r = (τ a)^r a`, so `f^{2r} s = a s` makes
  `f^r s` a fixed point of `a`, and `f^{2r+1} s = a s` one of `τ`).  So each component of the graph of `a` and `τ`
  carries at least two orbits (`conn_of_orbitCount`: fewer than four orbits means one component) and exactly the
  orbits of `s` and `a s` (`orbitCount_of_conn`).
* **The plat.**  `retMap P = partner P.bot ∘ capRet P`, both fixed-point-free involutions of the bottom positions
  (`invPair_plat`).  `platConnected_iff`: the graph of the two is connected (`PlatConnected P`) iff
  `platComponents P = 1`.  Read on the cables, a step of the graph is a step of `platRel` (`platRel_step`,
  `thru_perm`, `thruInv_perm`), so for a plat knot every cable is `platRel`-joined to cable `0` (`platRel_conn`).

**Headlines.**
* `tr_PoutP_knot`: for `IsPlatKnot P`, `δ = −A² − A⁻²`, `A ≠ 0` and `Δ_j ≠ 0` (`j < n`),
  `platBracket A n P = tr_{NS n P.k}(f_n · cableW A n P.k (platWord P))`.
* `tr_PoutP_cable`: if moreover `δ ≠ 0`, `Δ_j ≠ 0` for `j ≤ n` and `cutM (cableW (platWord P)) − c • 1` lies in
  the ideal of `End n`, then `platBracket A n P = c · Δ_n`; the cut word lies in `JW.A` (`cutM_platWord_mem_A`).
* `platConnected_iff`.

The Temperley–Lieb facts (the crossing–projector slides behind `cable_mul_PcM`, `JW.idem`, `tr_f_mul_cutM`,
`tr_f_mul_of_decomp`) are the project's own; Mathlib supplies the pigeonhole principle
(`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`), periodic points and list permutations.
-/

namespace JonesRec
namespace TLC
namespace TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open JW Engine.Plat

/-! ### A projector across a cabled cup or cap -/

/-- `fsh_cupsG_slide` with genericity only up to the size of the sliding block (`fsh_cupsG_mirror` at `a = 0`). -/
theorem fsh_cupsG_slide' (C q m k : ℕ) (hk : k ≤ m) (hC : q ≤ C) (hΔ : ∀ i, i < k → Δ T.δ i ≠ 0) :
    T.comp (T.fsh (C + 2 * m) (q + m) k) (T.cupsG C q m) =
      T.comp (T.fsh (C + 2 * m) (q + m - k) k) (T.cupsG C q m) := by
  have h := T.fsh_cupsG_mirror C q m 0 k (by omega) hC hΔ
  simpa using h

/-- A projector on the right leg of the cabled cup equals one on the left leg. -/
theorem fsh_Ecab (C q n : ℕ) (hC : q ≤ C) (hΔ : ∀ i, i < n → Δ T.δ i ≠ 0) :
    T.fsh (C + 2 * n) (q + n) n * T.Ecab C q n = T.fsh (C + 2 * n) q n * T.Ecab C q n := by
  have h := T.fsh_cupsG_slide' C q n n le_rfl hC hΔ
  rw [Nat.add_sub_cancel] at h
  simp only [Ecab, mul_def, ← T.comp_assoc, h]

/-- Below the cabled cap, likewise (the cup lemma in the opposite category). -/
theorem Ecab_fsh (C q n : ℕ) (hC : q ≤ C) (hΔ : ∀ i, i < n → Δ T.δ i ≠ 0) :
    T.Ecab C q n * T.fsh (C + 2 * n) (q + n) n = T.Ecab C q n * T.fsh (C + 2 * n) q n := by
  have h := T.opCat.fsh_cupsG_slide' C q n n le_rfl hC (by simpa using hΔ)
  rw [Nat.add_sub_cancel, opCat_comp, opCat_comp, opCat_cupsG, opCat_fsh, opCat_fsh] at h
  simp only [Ecab, mul_def, T.comp_assoc, h]

/-- A cup to the right of a block passes it. -/
theorem fsh_cup_left (N i k b : ℕ) (hkb : k + b ≤ i) (hi : i ≤ N) :
    T.comp (T.fsh (N + 2) k b) (T.cup N i) = T.comp (T.cup N i) (T.fsh N k b) := by
  refine T.cup_rel_f N i (T.tlShift (N + 2) k) (T.tlShift N k) rfl b fun j hj1 hj2 => ?_
  rw [tlShift_e, tlShift_e]
  have h := T.e_cup_farL N (k + j - 1) i (by omega) hi
  rwa [show k + j - 1 + 1 = k + j by omega] at h

/-- Nested cups to the right of a block pass it. -/
theorem fsh_cupsG_left (C q k b : ℕ) (hkb : k + b ≤ q) (hq : q ≤ C) : ∀ m,
    T.comp (T.fsh (C + 2 * m) k b) (T.cupsG C q m) = T.comp (T.cupsG C q m) (T.fsh C k b)
  | 0 => by show T.comp (T.fsh C k b) (T.id C) = T.comp (T.id C) (T.fsh C k b); rw [T.comp_id, T.id_comp]
  | m + 1 => by
    show T.comp (T.fsh (C + 2 * m + 2) k b) (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) =
      T.comp (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) (T.fsh C k b)
    rw [← T.comp_assoc, T.fsh_cup_left (C + 2 * m) (q + m) k b (by omega) (by omega), T.comp_assoc,
      fsh_cupsG_left C q k b hkb hq m, T.comp_assoc]

/-! ### Projectors on the cables of an insertion plan -/

/-- A projector on the right leg of a cabled cup equals one on the left leg (`C + n + n` layout). -/
theorem fsh_cupsNN_slide (C q n : ℕ) (hq : q ≤ C) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) :
    T.comp (T.fsh (C + n + n) (q + n) n) (T.cupsNN C q n) = T.comp (T.fsh (C + n + n) q n) (T.cupsNN C q n) := by
  have h := T.fsh_cupsG_slide' C q n n le_rfl hq hΔ
  rw [Nat.add_sub_cancel] at h
  unfold cupsNN
  rw [← T.comp_assoc, ← T.comp_assoc, ← T.eqH_fsh, ← T.eqH_fsh, T.comp_assoc, T.comp_assoc, h]

/-- A block left of a cabled cup passes it. -/
theorem fsh_cupsNN_left (C q n k : ℕ) (hk : k + n ≤ q) (hq : q ≤ C) :
    T.comp (T.fsh (C + n + n) k n) (T.cupsNN C q n) = T.comp (T.cupsNN C q n) (T.fsh C k n) := by
  unfold cupsNN
  rw [← T.comp_assoc, ← T.eqH_fsh, T.comp_assoc, T.fsh_cupsG_left C q k n hk hq n, T.comp_assoc]

/-- A block right of a cabled cup passes it. -/
theorem fsh_cupsNN_right (C q n k : ℕ) (hq : q ≤ k) (hk : k + n ≤ C) :
    T.comp (T.fsh (C + n + n) (k + n + n) n) (T.cupsNN C q n) = T.comp (T.cupsNN C q n) (T.fsh C k n) := by
  unfold cupsNN
  rw [← T.comp_assoc, ← T.eqH_fsh, T.comp_assoc, show k + n + n = k + 2 * n by omega,
    T.fsh_cupsG C q n k n hq hk, T.comp_assoc]

end TLCat
end TLC

namespace Recon.M
open TLC TLC.TLCat

variable {K : Type*} [Field K] (T : TLCat K)

/-- **Abstract merge.** Commuting projectors `P i`, idempotent at `0`; a relation `R` along which a projector moves
round the closure of `C` past any `Q` commuting with all of them; every index `R`-connected to `0`.  Then the
projectors on any list of indices are absorbed into `P 0`. -/
theorem tr_merge_rel {N k : ℕ} (P : Fin (k + 1) → T.End N) (C : T.End N)
    (hcomm : ∀ i j, P i * P j = P j * P i) (hidem : P 0 * P 0 = P 0) (R : Fin (k + 1) → Fin (k + 1) → Prop)
    (hmove : ∀ Q : T.End N, (∀ i, P i * Q = Q * P i) → ∀ i j, R i j → T.tr N (Q * P i * C) = T.tr N (Q * P j * C))
    (hconn : ∀ i, Relation.ReflTransGen R i 0) :
    ∀ L : List (Fin (k + 1)), T.tr N (P 0 * (L.map P).prod * C) = T.tr N (P 0 * C)
  | [] => by simp
  | j :: L => by
    set Q := P 0 * (L.map P).prod
    have hcL : ∀ i (L : List (Fin (k + 1))), P i * (L.map P).prod = (L.map P).prod * P i := by
      intro i L; induction L with
      | nil => simp
      | cons a L ih => rw [List.map_cons, List.prod_cons, ← mul_assoc, hcomm i a, mul_assoc, ih, mul_assoc]
    have hQ : P 0 * ((j :: L).map P).prod = Q * P j := by
      rw [List.map_cons, List.prod_cons, hcL j L, ← mul_assoc]
    have hcQ : ∀ i, P i * Q = Q * P i := fun i => by
      simp only [Q]; rw [← mul_assoc, hcomm i 0, mul_assoc, hcL i L, mul_assoc]
    have hwalk : ∀ i, Relation.ReflTransGen R i 0 → T.tr N (Q * P i * C) = T.tr N (Q * P 0 * C) := by
      intro i h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hab _ ih => rw [hmove Q hcQ _ _ hab, ih]
    have habs : Q * P 0 = Q := by
      simp only [Q]; rw [mul_assoc, ← hcL 0 L, ← mul_assoc, hidem]
    rw [hQ, hwalk j (hconn j), habs]
    exact tr_merge_rel P C hcomm hidem R hmove hconn L

end Recon.M

namespace Engine.Plat

/-- **The partner cable under the cups of an insertion plan** (cables from `0`): the head `m` joins cables `m` and
`m + 1`; the other cables are those of the tail, with the two new cables skipped. -/
def planPartner : List ℕ → ℕ → ℕ
  | [], c => c
  | m :: plan, c =>
    if c = m then m + 1 else if c = m + 1 then m else
      let d := planPartner plan (if c < m then c else c - 2)
      if d < m then d else d + 2

theorem planPartner_lt : ∀ plan : List ℕ, PlanOK plan → ∀ c, c < 2 * plan.length → planPartner plan c < 2 * plan.length
  | [], _, c, h => h
  | m :: plan, hp, c, h => by
    have ih := planPartner_lt plan hp.2
    have hm := hp.1
    simp only [List.length_cons] at h ⊢
    simp only [planPartner]
    split_ifs with h1 h2 h3 h4 h5 <;> first
      | omega
      | (have := ih c (by omega); omega)
      | (have := ih (c - 2) (by omega); omega)

end Engine.Plat

namespace TLC
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat K)
open JW Engine.Plat

/-- **Projectors slide round the cups of an insertion plan**: the projector on cable `c` just above the cups equals
the one on its partner cable `planPartner plan c`.  Genericity `Δ_i ≠ 0` for `i < n` only. -/
theorem cupsOfK_slide (n : ℕ) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) : ∀ plan : List ℕ, PlanOK plan → ∀ c, c < 2 * plan.length →
    T.comp (T.fsh (tgtN n (2 * plan.length)) (tgtN n c) n) (T.cupsOfK n plan (2 * plan.length)) =
      T.comp (T.fsh (tgtN n (2 * plan.length)) (tgtN n (planPartner plan c)) n) (T.cupsOfK n plan (2 * plan.length))
  | [], _, c, h => rfl
  | m :: plan, hp, c, h => by
    have ih := cupsOfK_slide n hΔ plan hp.2
    have hm := hp.1
    simp only [List.length_cons] at h
    show T.comp (T.fsh (tgtN n (2 * plan.length) + n + n) (tgtN n c) n)
        (T.comp (T.insCK n m (2 * plan.length)) (T.cupsOfK n plan (2 * plan.length))) =
      T.comp (T.fsh (tgtN n (2 * plan.length) + n + n) (tgtN n (planPartner (m :: plan) c)) n)
        (T.comp (T.insCK n m (2 * plan.length)) (T.cupsOfK n plan (2 * plan.length)))
    rw [T.insCK_eq_NN n m _ hm]
    have hmK : tgtN n m ≤ tgtN n (2 * plan.length) := tgtN_mono n hm
    simp only [planPartner]
    by_cases h1 : c = m
    · subst h1; rw [if_pos rfl, ← T.comp_assoc, ← T.comp_assoc]
      exact congrArg (T.comp · (T.cupsOfK n plan _)) (T.fsh_cupsNN_slide _ _ n hmK hΔ).symm
    by_cases h2 : c = m + 1
    · subst h2; rw [if_neg h1, if_pos rfl, ← T.comp_assoc, ← T.comp_assoc]
      exact congrArg (T.comp · (T.cupsOfK n plan _)) (T.fsh_cupsNN_slide _ _ n hmK hΔ)
    rw [if_neg h1, if_neg h2]
    -- move the projector below the new cup, slide it round the old cups, move it back
    have hdown : T.comp (T.fsh (tgtN n (2 * plan.length) + n + n) (tgtN n c) n) (T.cupsNN (tgtN n (2 * plan.length)) (tgtN n m) n) =
        T.comp (T.cupsNN (tgtN n (2 * plan.length)) (tgtN n m) n)
          (T.fsh (tgtN n (2 * plan.length)) (tgtN n (if c < m then c else c - 2)) n) := by
      by_cases hc : c < m
      · rw [if_pos hc]
        exact T.fsh_cupsNN_left _ _ n _ (tgtN_mono n (show c + 1 ≤ m by omega)) hmK
      · rw [if_neg hc]
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
        rw [show c' + 2 - 2 = c' by omega]
        exact T.fsh_cupsNN_right _ _ n _ (tgtN_mono n (by omega)) (tgtN_mono n (show c' + 1 ≤ 2 * plan.length by omega))
    have hc' : (if c < m then c else c - 2) < 2 * plan.length := by split_ifs <;> omega
    have hd := planPartner_lt plan hp.2 _ hc'
    have hup : ∀ d, d < 2 * plan.length →
        T.comp (T.cupsNN (tgtN n (2 * plan.length)) (tgtN n m) n) (T.fsh (tgtN n (2 * plan.length)) (tgtN n d) n) =
          T.comp (T.fsh (tgtN n (2 * plan.length) + n + n) (tgtN n (if d < m then d else d + 2)) n)
            (T.cupsNN (tgtN n (2 * plan.length)) (tgtN n m) n) := by
      intro d hd
      by_cases hdm : d < m
      · rw [if_pos hdm]
        exact (T.fsh_cupsNN_left _ _ n _ (tgtN_mono n (show d + 1 ≤ m by omega)) hmK).symm
      · rw [if_neg hdm]
        exact (T.fsh_cupsNN_right _ _ n _ (tgtN_mono n (by omega)) (tgtN_mono n (show d + 1 ≤ 2 * plan.length by omega))).symm
    rw [← T.comp_assoc, hdown, T.comp_assoc, ih _ hc', ← T.comp_assoc, hup _ hd, T.comp_assoc]

theorem cupsOfK_slide' (n : ℕ) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) (L : ℕ) (plan : List ℕ) (hp : PlanOK plan)
    (hL : 2 * plan.length = L) (c : ℕ) (hc : c < L) :
    T.comp (T.fsh (tgtN n L) (tgtN n c) n) (T.cupsOfK n plan L) =
      T.comp (T.fsh (tgtN n L) (tgtN n (planPartner plan c)) n) (T.cupsOfK n plan L) := by
  subst hL; exact T.cupsOfK_slide n hΔ plan hp c hc

theorem opCat_insCK (n m K : ℕ) (h : m ≤ K) :
    (T.opCat.insCK n m K : T.Hom (tgtN n (K + 2)) (tgtN n K)) = T.insCapK n m K := by
  rw [T.opCat.insCK_eq_NN n m K h, T.insCapK_eq_NN n m K h]
  show T.comp (T.opCat.cupsG _ _ n : T.Hom _ _) (T.opCat.eqH _ : T.Hom _ _) = _
  rw [opCat_cupsG, opCat_eqH]; rfl

theorem opCat_cupsOfK (n : ℕ) : ∀ plan : List ℕ, PlanOK plan →
    (T.opCat.cupsOfK n plan (2 * plan.length) : T.Hom (tgtN n (2 * plan.length)) 0) = T.capsOfK n plan (2 * plan.length)
  | [], _ => rfl
  | m :: plan, hp => by
    show T.comp (T.opCat.cupsOfK n plan (2 * plan.length) : T.Hom _ 0) (T.opCat.insCK n m (2 * plan.length) : T.Hom _ _) =
      T.comp (T.capsOfK n plan (2 * plan.length)) (T.insCapK n m (2 * plan.length))
    rw [opCat_cupsOfK n plan hp.2, T.opCat_insCK n m _ hp.1]

/-- **Projectors slide round the caps of an insertion plan** (the cup lemma in the opposite category). -/
theorem capsOfK_slide' (n : ℕ) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) (L : ℕ) (plan : List ℕ) (hp : PlanOK plan)
    (hL : 2 * plan.length = L) (c : ℕ) (hc : c < L) :
    T.comp (T.capsOfK n plan L) (T.fsh (tgtN n L) (tgtN n c) n) =
      T.comp (T.capsOfK n plan L) (T.fsh (tgtN n L) (tgtN n (planPartner plan c)) n) := by
  subst hL
  have h := T.opCat.cupsOfK_slide n (by simpa using hΔ) plan hp c hc
  rw [opCat_comp, opCat_comp, T.opCat_cupsOfK n plan hp, opCat_fsh, opCat_fsh] at h
  exact h

end TLCat
end TLC

namespace Engine.Plat

/-- `planPartner` on `Fin (k + 1)` (the cable itself if the partner is out of range, which never happens for the
plans of a plat). -/
def finPP (plan : List ℕ) (k : ℕ) (i : Fin (k + 1)) : Fin (k + 1) :=
  if h : planPartner plan i < k + 1 then ⟨planPartner plan i, h⟩ else i

theorem finPP_val (plan : List ℕ) (k : ℕ) (i : Fin (k + 1)) (h : planPartner plan i < k + 1) :
    ((finPP plan k i : Fin (k + 1)) : ℕ) = planPartner plan i := by
  simp [finPP, h]

/-- **The transport relation of a plat** on its `2b` cables (from `0`): a projector just above the cups on cable `i`
equals one on the partner of `i` under the cups; one just below the caps, carried down through the braid by its
permutation `π`, equals one on `π⁻¹` of the cap partner of `π i`. -/
def platRel (P : Plat) (i j : Fin (P.k + 1)) : Prop :=
  j = finPP (cupPlan (2 * P.b) P.bot) P.k i ∨
    j = (TLC.wordPermM P.k P.word)⁻¹ (finPP (cupPlan (2 * P.b) P.top) P.k (TLC.wordPermM P.k P.word i))

end Engine.Plat

namespace TLC
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat K)
open JW Engine.Plat

/-- The cabled cup–caps of a plat are the cups over the caps of its pairings, on `NS n P.k` strands. -/
theorem cableW_Eword (A : K) (n : ℕ) (b : ℕ) (P : Engine.Plat) (hb : P.b = b + 1) (hP : IsPlat P)
    (h : tgtN n (2 * (b + 1)) = NS n (2 * b + 1)) :
    T.cableW A n (2 * b + 1) ((Eword P).map Letter.E) =
      T.conjH h (T.comp (T.cupsOfK n (cupPlan (2 * (b + 1)) P.bot) (2 * (b + 1)))
        (T.capsOfK n (cupPlan (2 * (b + 1)) P.top) (2 * (b + 1)))) := by
  obtain ⟨-, -, hbot, htop⟩ := hP
  rw [hb] at hbot htop
  obtain ⟨-, hb1, hb2⟩ := cupPlan_spec hbot
  obtain ⟨-, ht1, ht2⟩ := cupPlan_spec htop
  rw [T.cupsOfK_comp_capsOfK' n _ _ _ hb1 ht1 (by omega) hb2,
    show T.conjH h (T.cableEK n (2 * (b + 1)) _) = _ from T.conjH_cableEK A n (2 * b) h _, Eword, hb, List.map_map]
  rfl

theorem PcM_eq_conjH (n b : ℕ) (h : tgtN n (2 * (b + 1)) = NS n (2 * b + 1)) (i : Fin (2 * b + 1 + 1)) :
    T.PcM n (2 * b + 1) i = T.conjH h (T.fsh (tgtN n (2 * (b + 1))) (tgtN n i) n) := by
  rw [conjH_fsh, PcM, tgtN_eq, Nat.mul_comm (i : ℕ) n]

/-- **A projector just above the cups moves to the partner cable.** -/
theorem PcM_mul_Eword (A : K) (n : ℕ) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) (P : Engine.Plat) (hP : IsPlat P)
    (i : Fin (P.k + 1)) :
    T.PcM n P.k i * T.cableW A n P.k ((Eword P).map Letter.E) =
      T.PcM n P.k (finPP (cupPlan (2 * P.b) P.bot) P.k i) * T.cableW A n P.k ((Eword P).map Letter.E) := by
  obtain ⟨b, w, bot, top⟩ := P
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := hP.1; simp only at this; omega⟩
  have h : tgtN n (2 * (b + 1)) = NS n (2 * b + 1) := tgtN_NS n (2 * b + 1)
  obtain ⟨-, hb1, hb2⟩ := cupPlan_spec (L := 2 * (b + 1)) (p := bot) hP.2.2.1
  have hi : (i : ℕ) < 2 * b + 1 + 1 := i.2
  have hlt := planPartner_lt _ hb1 i (by omega)
  show T.PcM n (2 * b + 1) i * T.cableW A n (2 * b + 1) _ =
    T.PcM n (2 * b + 1) (finPP (cupPlan (2 * (b + 1)) bot) (2 * b + 1) i) * T.cableW A n (2 * b + 1) _
  rw [T.cableW_Eword A n b _ rfl hP h, T.PcM_eq_conjH n b h, T.PcM_eq_conjH n b h, ← conjH_mul, ← conjH_mul,
    mul_def, mul_def, ← T.comp_assoc, ← T.comp_assoc,
    T.cupsOfK_slide' n hΔ _ _ hb1 hb2 i (by omega), finPP_val _ _ _ (by omega)]

/-- **A projector just below the caps moves to the partner cable.** -/
theorem Eword_mul_PcM (A : K) (n : ℕ) (hΔ : ∀ i < n, Δ T.δ i ≠ 0) (P : Engine.Plat) (hP : IsPlat P)
    (i : Fin (P.k + 1)) :
    T.cableW A n P.k ((Eword P).map Letter.E) * T.PcM n P.k i =
      T.cableW A n P.k ((Eword P).map Letter.E) * T.PcM n P.k (finPP (cupPlan (2 * P.b) P.top) P.k i) := by
  obtain ⟨b, w, bot, top⟩ := P
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := hP.1; simp only at this; omega⟩
  have h : tgtN n (2 * (b + 1)) = NS n (2 * b + 1) := tgtN_NS n (2 * b + 1)
  obtain ⟨-, ht1, ht2⟩ := cupPlan_spec (L := 2 * (b + 1)) (p := top) hP.2.2.2
  have hi : (i : ℕ) < 2 * b + 1 + 1 := i.2
  have hlt := planPartner_lt _ ht1 i (by omega)
  show T.cableW A n (2 * b + 1) _ * T.PcM n (2 * b + 1) i =
    T.cableW A n (2 * b + 1) _ * T.PcM n (2 * b + 1) (finPP (cupPlan (2 * (b + 1)) top) (2 * b + 1) i)
  rw [T.cableW_Eword A n b _ rfl hP h, T.PcM_eq_conjH n b h, T.PcM_eq_conjH n b h, ← conjH_mul, ← conjH_mul,
    mul_def, mul_def, T.comp_assoc, T.comp_assoc,
    T.capsOfK_slide' n hΔ _ _ ht1 ht2 i (by omega), finPP_val _ _ _ (by omega)]

/-- **Merge along the plat relation.**  If every cable is joined to cable `0` by the transport relation, the `2b`
cable projectors of `tr (PoutM · cableW (platWord P))` reduce to `f_n` on the first cable. -/
theorem tr_PoutP_merge (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n : ℕ) (hΔ : ∀ j < n, Δ T.δ j ≠ 0)
    (P : Engine.Plat) (hP : IsPlat P) (hconn : ∀ i, Relation.ReflTransGen (platRel P) i 0) :
    T.tr (NS n P.k) (T.PoutM n P.k * T.cableW A n P.k (platWord P)) =
      T.tr (NS n P.k) (T.f (NS n P.k) n * T.cableW A n P.k (platWord P)) := by
  have hv : Valid P.k P.word := hP.2.1
  set π := wordPermM P.k P.word
  set E := T.cableW A n P.k ((Eword P).map Letter.E)
  set β := T.cableM A n P.k P.word
  have hC : T.cableW A n P.k (platWord P) = E * β := by rw [platWord, cableW_append, cableW_map_X]
  have hβ : ∀ i, β * T.PcM n P.k i = T.PcM n P.k (π i) * β := Recon.cable_mul_PcM T A hA hδA n P.k P.word hv
  have hEt : ∀ c, E * T.PcM n P.k c = E * T.PcM n P.k (finPP (cupPlan (2 * P.b) P.top) P.k c) :=
    T.Eword_mul_PcM A n hΔ P hP
  have hEb : ∀ c, T.PcM n P.k c * E = T.PcM n P.k (finPP (cupPlan (2 * P.b) P.bot) P.k c) * E :=
    T.PcM_mul_Eword A n hΔ P hP
  have hmove : ∀ Q : T.End (NS n P.k), (∀ i, T.PcM n P.k i * Q = Q * T.PcM n P.k i) → ∀ i j, platRel P i j →
      T.tr (NS n P.k) (Q * T.PcM n P.k i * (E * β)) = T.tr (NS n P.k) (Q * T.PcM n P.k j * (E * β)) := by
    intro Q hQ i j hij
    rcases hij with rfl | rfl
    · rw [← mul_assoc, mul_assoc Q, hEb i, ← mul_assoc, ← mul_assoc]
    · set y := finPP (cupPlan (2 * P.b) P.top) P.k (π i)
      have hy : π (π⁻¹ y) = y := by simp
      calc T.tr (NS n P.k) (Q * T.PcM n P.k i * (E * β))
          = T.tr (NS n P.k) ((E * β) * (Q * T.PcM n P.k i)) := T.tr_mul_swap _ _
        _ = T.tr (NS n P.k) (E * (β * T.PcM n P.k i) * Q) := by rw [← hQ]; simp only [mul_assoc]
        _ = T.tr (NS n P.k) (E * T.PcM n P.k (π i) * β * Q) := by rw [hβ]; simp only [mul_assoc]
        _ = T.tr (NS n P.k) (E * T.PcM n P.k y * β * Q) := by rw [hEt]
        _ = T.tr (NS n P.k) (E * (β * T.PcM n P.k (π⁻¹ y)) * Q) := by rw [hβ, hy]; simp only [mul_assoc]
        _ = T.tr (NS n P.k) ((E * β) * (Q * T.PcM n P.k (π⁻¹ y))) := by rw [← hQ]; simp only [mul_assoc]
        _ = T.tr (NS n P.k) (Q * T.PcM n P.k (π⁻¹ y) * (E * β)) := T.tr_mul_swap _ _
  have key := Recon.M.tr_merge_rel T (T.PcM n P.k) (E * β) (Recon.PcM_comm T n P.k) (Recon.PcM_idem T n P.k hΔ 0)
    (platRel P) hmove hconn (List.finRange (P.k + 1))
  rw [hC, Recon.PoutM_eq T n P.k hΔ, PoutM, prodPcM, key, PcM, Fin.val_zero, Nat.mul_zero, ← T.f_eq_fsh_zero]

end TLCat
end TLC

namespace Engine.Plat
open TLC


theorem getD_dropPair_lt {j d : ℕ} {pos : List ℕ} (hd : d < j) (hj : j + 2 ≤ pos.length) :
    (dropPair j pos).getD d 0 = pos.getD d 0 := by
  simp [dropPair, List.getD_eq_getElem?_getD, List.getElem?_append_left, hd, show d < pos.length by omega]

theorem getD_dropPair_ge {j d : ℕ} {pos : List ℕ} (hd : j ≤ d) (hj : j + 2 ≤ pos.length) :
    (dropPair j pos).getD d 0 = pos.getD (d + 2) 0 := by
  simp only [dropPair, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp [List.getElem?_drop]
  congr 2; omega

theorem isPair_comm (p : List (ℕ × ℕ)) (a c : ℕ) : isPair p a c = isPair p c a := by
  unfold isPair; congr 1; funext q; rw [Bool.or_comm]

theorem findAdj_spec (p : List (ℕ × ℕ)) : ∀ (pos : List ℕ) (j : ℕ), findAdj p pos = some j →
    isPair p (pos.getD j 0) (pos.getD (j + 1) 0) = true
  | a :: c :: rest, j, h => by
    simp only [findAdj] at h
    split_ifs at h with h1
    · cases h; exact h1
    · obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 h
      exact findAdj_spec p (c :: rest) j' hj'
  | [], j, h => by simp [findAdj] at h
  | [_], j, h => by simp [findAdj] at h

/-- **The peel pairs each position with the one at its partner index.** -/
theorem peel_isPair (p : List (ℕ × ℕ)) :
    ∀ (f : ℕ) (pos plan : List ℕ), peel p f pos = some plan →
      ∀ c < pos.length, isPair p (pos.getD c 0) (pos.getD (planPartner plan c) 0) = true
  | f, [], plan, h, c, hc => by simp at hc
  | 0, _ :: _, plan, h, c, hc => by simp [peel] at h
  | f + 1, a :: pos, plan, h, c, hc => by
    simp only [peel] at h
    split at h
    · cases h
    · rename_i j hj
      obtain ⟨plan', hp', rfl⟩ := Option.map_eq_some_iff.1 h
      have h1 := findAdj_le p _ j hj
      have h2 := length_dropPair h1
      have hpair := findAdj_spec p _ j hj
      have ih := peel_isPair p f _ plan' hp'
      have hok := peel_spec p f _ plan' hp'
      simp only [planPartner]
      by_cases e1 : c = j
      · subst e1; rw [if_pos rfl]; exact hpair
      by_cases e2 : c = j + 1
      · subst e2; rw [if_neg e1, if_pos rfl, isPair_comm]; exact hpair
      rw [if_neg e1, if_neg e2]
      set c' := if c < j then c else c - 2 with hc'
      have hc'lt : c' < (dropPair j (a :: pos)).length := by rw [hc']; split_ifs <;> omega
      have hgc : (a :: pos).getD c 0 = (dropPair j (a :: pos)).getD c' 0 := by
        rw [hc']; split_ifs with hcj
        · rw [getD_dropPair_lt hcj h1]
        · rw [getD_dropPair_ge (by omega) h1]; congr 1; omega
      have hd := planPartner_lt plan' hok.1 c' (by omega)
      have hgd : (a :: pos).getD (if planPartner plan' c' < j then planPartner plan' c' else planPartner plan' c' + 2) 0 =
          (dropPair j (a :: pos)).getD (planPartner plan' c') 0 := by
        split_ifs with hdj
        · rw [getD_dropPair_lt hdj h1]
        · rw [getD_dropPair_ge (by omega) h1]
      rw [hgc, hgd]
      exact ih c' hc'lt

/-- The positions of the pairs, in order. -/
def flat (p : List (ℕ × ℕ)) : List ℕ := p.flatMap fun q => [q.1, q.2]

theorem mem_flat_of_isPair {p : List (ℕ × ℕ)} {x y : ℕ} (h : isPair p x y = true) : x ∈ flat p ∧ y ∈ flat p := by
  simp only [isPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · subst h1 h2; exact ⟨List.mem_flatMap.2 ⟨q, hq, by simp⟩, List.mem_flatMap.2 ⟨q, hq, by simp⟩⟩
  · subst h1 h2; exact ⟨List.mem_flatMap.2 ⟨q, hq, by simp⟩, List.mem_flatMap.2 ⟨q, hq, by simp⟩⟩

theorem getD_range'_one {L c : ℕ} (hc : c < L) : (List.range' 1 L).getD c 0 = c + 1 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_range']; omega

/-- A non-crossing pairing, peeled: each position `c + 1` is paired with `planPartner plan c + 1`. -/
theorem isPair_cupPlan {L : ℕ} {p : List (ℕ × ℕ)} (h : IsNCPairing L p = true) (c : ℕ) (hc : c < L) :
    isPair p (c + 1) (planPartner (cupPlan L p) c + 1) = true := by
  obtain ⟨hpl, hok, hlen⟩ := cupPlan_spec h
  have := peel_isPair p L _ _ hpl c (by simpa using hc)
  rwa [getD_range'_one hc, getD_range'_one (planPartner_lt _ hok c (by omega) |>.trans_eq hlen)] at this

/-- The pairs of a non-crossing pairing are disjoint. -/
theorem flat_nodup {L : ℕ} {p : List (ℕ × ℕ)} (h : IsNCPairing L p = true) : (flat p).Nodup := by
  have hlen : (flat p).length = L := by
    have := h; simp only [IsNCPairing, Bool.and_eq_true, beq_iff_eq] at this
    simp [flat, List.length_flatMap]; omega
  have hsub : List.range' 1 L ⊆ flat p := by
    intro x hx
    rw [List.mem_range'_1] at hx
    have := (mem_flat_of_isPair (isPair_cupPlan h (x - 1) (by omega))).1
    rwa [show x - 1 + 1 = x by omega] at this
  have hsp : (List.range' 1 L).Subperm (flat p).dedup :=
    List.subperm_of_subset List.nodup_range' (fun x hx => List.mem_dedup.2 (hsub hx))
  have hle := hsp.length_le
  simp only [List.length_range'] at hle
  have heq := (List.dedup_sublist (flat p)).eq_of_length (by have := (List.dedup_sublist (flat p)).length_le; omega)
  rw [← heq]; exact List.nodup_dedup _

theorem partner_of_isPair {p : List (ℕ × ℕ)} (hnd : (flat p).Nodup) {x y : ℕ} (h : isPair p x y = true) :
    partner p x = y := by
  have hdisj : ∀ q ∈ p, ∀ q' ∈ p, x ∈ [q.1, q.2] → x ∈ [q'.1, q'.2] → q = q' := by
    intro q hq q' hq' h1 h2
    by_contra hne
    have hpw := (List.nodup_flatMap.1 hnd).2
    haveI : Std.Symm (Function.onFun List.Disjoint fun q : ℕ × ℕ => [q.1, q.2]) := ⟨fun _ _ h => h.symm⟩
    exact (hpw.forall hq hq' hne) h1 h2
  have hnd2 : ∀ q ∈ p, q.1 ≠ q.2 := by
    intro q hq
    have := (List.nodup_flatMap.1 hnd).1 q hq
    simpa using this
  simp only [isPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨q, hq, hxy⟩ := h
  refine partner_eq (fun q' hq' => ⟨fun e => ?_, fun e => ?_⟩) ⟨q, hq, by rcases hxy with ⟨h1, -⟩ | ⟨-, h2⟩ <;> simp [*]⟩
  · have := hdisj q hq q' hq' (by rcases hxy with ⟨h1, -⟩ | ⟨-, h2⟩ <;> simp [*]) (by simp [e])
    subst this
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact absurd (e.trans h2.symm) (hnd2 q hq |> fun h' => by rw [h1] at h'; intro h''; exact h' (by omega))
  · have := hdisj q hq q' hq' (by rcases hxy with ⟨h1, -⟩ | ⟨-, h2⟩ <;> simp [*]) (by simp [e])
    subst this
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (e.trans h1.symm) (by have := hnd2 q hq; omega)
    · exact h1

/-- **The partner of a position under a non-crossing pairing is read off the cup plan.** -/
theorem partner_eq_planPartner {L : ℕ} {p : List (ℕ × ℕ)} (h : IsNCPairing L p = true) (c : ℕ) (hc : c < L) :
    partner p (c + 1) = planPartner (cupPlan L p) c + 1 :=
  partner_of_isPair (flat_nodup h) (isPair_cupPlan h c hc)

theorem planPartner_cons_lift (m : ℕ) (plan : List ℕ) (d : ℕ) :
    planPartner (m :: plan) (if d < m then d else d + 2) =
      if planPartner plan d < m then planPartner plan d else planPartner plan d + 2 := by
  by_cases hd : d < m
  · simp only [planPartner, if_pos hd, if_neg (show d ≠ m by omega), if_neg (show d ≠ m + 1 by omega)]
  · simp only [planPartner, if_neg hd, if_neg (show d + 2 ≠ m by omega), if_neg (show d + 2 ≠ m + 1 by omega),
      if_neg (show ¬ d + 2 < m by omega), Nat.add_sub_cancel]

theorem planPartner_cons_other (m : ℕ) (plan : List ℕ) (c : ℕ) (e1 : c ≠ m) (e2 : c ≠ m + 1) :
    planPartner (m :: plan) c = let d := planPartner plan (if c < m then c else c - 2)
      if d < m then d else d + 2 := by
  simp only [planPartner, if_neg e1, if_neg e2]

theorem planPartner_invol : ∀ plan : List ℕ, PlanOK plan → ∀ c, c < 2 * plan.length →
    planPartner plan (planPartner plan c) = c ∧ planPartner plan c ≠ c
  | [], _, c, h => by simp at h
  | m :: plan, hp, c, h => by
    have ih := planPartner_invol plan hp.2
    have hlt := planPartner_lt plan hp.2
    simp only [List.length_cons] at h
    by_cases e1 : c = m
    · subst e1; simp [planPartner]
    by_cases e2 : c = m + 1
    · subst e2; simp [planPartner]
    rw [planPartner_cons_other m plan c e1 e2]
    have hm := hp.1
    have hc'lt : (if c < m then c else c - 2) < 2 * plan.length := by split_ifs <;> omega
    obtain ⟨ih1, ih2⟩ := ih _ hc'lt
    simp only
    rw [planPartner_cons_lift, ih1]
    constructor
    · split_ifs <;> omega
    · intro e; apply ih2; split_ifs at e ⊢ <;> omega

/-! ### Orbits of a product of two fixed-point-free involutions -/

/-- `a` and `τ` are fixed-point-free involutions of `1, …, L`. -/
structure InvPair (L : ℕ) (a τ : ℕ → ℕ) : Prop where
  a_mem : ∀ s, 1 ≤ s → s ≤ L → 1 ≤ a s ∧ a s ≤ L
  a_a : ∀ s, 1 ≤ s → s ≤ L → a (a s) = s
  a_ne : ∀ s, 1 ≤ s → s ≤ L → a s ≠ s
  t_mem : ∀ s, 1 ≤ s → s ≤ L → 1 ≤ τ s ∧ τ s ≤ L
  t_t : ∀ s, 1 ≤ s → s ≤ L → τ (τ s) = s
  t_ne : ∀ s, 1 ≤ s → s ≤ L → τ s ≠ s

/-- One step along `a` or `τ`. -/
def InvAdj (a τ : ℕ → ℕ) (x y : ℕ) : Prop := y = a x ∨ y = τ x

namespace InvPair

theorem foldl_min_mem : ∀ (l : List ℕ) (a0 : ℕ), l.foldl min a0 = a0 ∨ l.foldl min a0 ∈ l
  | [], _ => Or.inl rfl
  | x :: l, a0 => by
    rw [List.foldl_cons]
    rcases foldl_min_mem l (min a0 x) with h | h
    · rw [h]; rcases min_choice a0 x with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rw [h']; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- `u` is in the forward orbit of `s`. -/
def SameOrb (a τ : ℕ → ℕ) (s u : ℕ) : Prop := ∃ t, (fun x => a (τ x))^[t] s = u

theorem sameOrb_trans {a τ : ℕ → ℕ} {s u v : ℕ} (h1 : SameOrb a τ s u) (h2 : SameOrb a τ u v) : SameOrb a τ s v := by
  obtain ⟨t1, rfl⟩ := h1; obtain ⟨t2, rfl⟩ := h2
  exact ⟨t2 + t1, Function.iterate_add_apply _ _ _ _⟩

theorem conn_iter (a τ : ℕ → ℕ) (s : ℕ) : ∀ t, Relation.ReflTransGen (InvAdj a τ) s ((fun x => a (τ x))^[t] s)
  | 0 => Relation.ReflTransGen.refl
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact ((conn_iter a τ s t).tail (Or.inr rfl)).tail (Or.inl rfl)


theorem orbitMin_attained {L : ℕ} {a τ : ℕ → ℕ} (s : ℕ) : ∃ t, t ≤ L ∧ orbitMin (fun x => a (τ x)) L s = (fun x => a (τ x))^[t] s := by
  rcases foldl_min_mem ((List.range (L + 1)).map fun t => (fun x => a (τ x))^[t] s) s with h | h
  · exact ⟨0, Nat.zero_le _, h⟩
  · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    exact ⟨t, by simp at ht; omega, e.symm⟩


variable {L : ℕ} {a τ : ℕ → ℕ} (H : InvPair L a τ)
include H


theorem f_mem {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) : 1 ≤ a (τ s) ∧ a (τ s) ≤ L :=
  H.a_mem _ (H.t_mem s hs.1 hs.2).1 (H.t_mem s hs.1 hs.2).2

theorem iter_mem {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) : ∀ t, 1 ≤ (fun x => a (τ x))^[t] s ∧ (fun x => a (τ x))^[t] s ≤ L
  | 0 => hs
  | t + 1 => by rw [Function.iterate_succ_apply']; exact H.f_mem (iter_mem hs t)

theorem g_f {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) : τ (a (a (τ s))) = s := by
  rw [H.a_a _ (H.t_mem s hs.1 hs.2).1 (H.t_mem s hs.1 hs.2).2, H.t_t s hs.1 hs.2]

theorem f_inj {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ L) (hy : 1 ≤ y ∧ y ≤ L) (h : a (τ x) = a (τ y)) : x = y := by
  rw [← H.g_f hx, h, H.g_f hy]

theorem iter_inj : ∀ t {x y : ℕ}, 1 ≤ x ∧ x ≤ L → 1 ≤ y ∧ y ≤ L →
    (fun x => a (τ x))^[t] x = (fun x => a (τ x))^[t] y → x = y
  | 0, _, _, _, _, h => h
  | t + 1, x, y, hx, hy, h => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact H.f_inj hx hy (iter_inj t (H.f_mem hx) (H.f_mem hy) h)

theorem period {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) : ∃ p, 1 ≤ p ∧ p ≤ L ∧ (fun x => a (τ x))^[p] s = s := by
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (L + 1)) (t := Finset.Icc 1 L) (by simp) (f := fun t => (fun x => a (τ x))^[t] s)
    (fun t _ => by simp only [Finset.coe_Icc, Set.mem_Icc]; exact H.iter_mem hs t)
  simp only [Finset.mem_range] at hx hy
  have key : ∀ x y, x < y → y < L + 1 → (fun x => a (τ x))^[x] s = (fun x => a (τ x))^[y] s →
      ∃ p, 1 ≤ p ∧ p ≤ L ∧ (fun x => a (τ x))^[p] s = s := by
    intro x y hxy hy h
    refine ⟨y - x, by omega, by omega, ?_⟩
    rw [show y = x + (y - x) by omega, Function.iterate_add_apply] at h
    exact (H.iter_inj x hs (H.iter_mem hs _) h).symm
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key x y h hy hxy
  · exact key y x h hx hxy.symm

theorem orbitMin_le_all {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) (t : ℕ) :
    orbitMin (fun x => a (τ x)) L s ≤ (fun x => a (τ x))^[t] s := by
  obtain ⟨p, hp1, hpL, hp⟩ := H.period hs
  rw [← Function.IsPeriodicPt.iterate_mod_apply hp t]
  exact orbitMin_le_iter _ s (by have := Nat.mod_lt t hp1; omega)

theorem sameOrb_symm {s u : ℕ} (hs : 1 ≤ s ∧ s ≤ L) (h : SameOrb a τ s u) : SameOrb a τ u s := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨p, hp1, -, hp⟩ := H.period hs
  refine ⟨p * t - t, ?_⟩
  rw [← Function.iterate_add_apply, show p * t - t + t = p * t by
    have : t ≤ p * t := Nat.le_mul_of_pos_left t hp1; omega]
  exact Function.IsPeriodicPt.mul_const hp t

theorem orbitMin_congr {s u : ℕ} (hs : 1 ≤ s ∧ s ≤ L) (h : SameOrb a τ s u) :
    orbitMin (fun x => a (τ x)) L u = orbitMin (fun x => a (τ x)) L s := by
  obtain ⟨t, rfl⟩ := h
  have hu := H.iter_mem hs t
  apply le_antisymm
  · obtain ⟨j, -, hj⟩ := orbitMin_attained (a := a) (τ := τ) (L := L) s
    obtain ⟨t', ht'⟩ := H.sameOrb_symm hs ⟨t, rfl⟩
    rw [hj]
    calc orbitMin (fun x => a (τ x)) L ((fun x => a (τ x))^[t] s)
        ≤ (fun x => a (τ x))^[j + t'] ((fun x => a (τ x))^[t] s) := H.orbitMin_le_all hu _
      _ = (fun x => a (τ x))^[j] s := by rw [Function.iterate_add_apply, ht']
  · obtain ⟨j, -, hj⟩ := orbitMin_attained (a := a) (τ := τ) (L := L) ((fun x => a (τ x))^[t] s)
    rw [hj, ← Function.iterate_add_apply]
    exact H.orbitMin_le_all hs _

theorem orbitMin_fixed {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) :
    orbitMin (fun x => a (τ x)) L (orbitMin (fun x => a (τ x)) L s) = orbitMin (fun x => a (τ x)) L s ∧
      1 ≤ orbitMin (fun x => a (τ x)) L s ∧ orbitMin (fun x => a (τ x)) L s ≤ L := by
  obtain ⟨j, -, hj⟩ := orbitMin_attained (a := a) (τ := τ) (L := L) s
  refine ⟨?_, by rw [hj]; exact H.iter_mem hs j⟩
  rw [H.orbitMin_congr hs ⟨j, hj.symm⟩]

theorem sameOrb_of_orbitMin {s u : ℕ} (_hs : 1 ≤ s ∧ s ≤ L) (hu : 1 ≤ u ∧ u ≤ L)
    (h : orbitMin (fun x => a (τ x)) L s = orbitMin (fun x => a (τ x)) L u) : SameOrb a τ s u := by
  obtain ⟨j, -, hj⟩ := orbitMin_attained (a := a) (τ := τ) (L := L) s
  obtain ⟨j', -, hj'⟩ := orbitMin_attained (a := a) (τ := τ) (L := L) u
  have h1 : SameOrb a τ s (orbitMin (fun x => a (τ x)) L s) := ⟨j, hj.symm⟩
  have h2 : SameOrb a τ (orbitMin (fun x => a (τ x)) L s) u := by
    rw [h]; exact H.sameOrb_symm hu ⟨j', hj'.symm⟩
  exact sameOrb_trans h1 h2

theorem a_iter {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) : ∀ r,
    a ((fun x => a (τ x))^[r] s) = (fun x => τ (a x))^[r] (a s)
  | 0 => rfl
  | r + 1 => by
    have hv := H.iter_mem hs r
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← a_iter hs r,
      H.a_a _ (H.t_mem _ hv.1 hv.2).1 (H.t_mem _ hv.1 hv.2).2, H.a_a _ hv.1 hv.2]

theorem g_iter_f_iter {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) (j : ℕ) : ∀ r,
    (fun x => τ (a x))^[r] ((fun x => a (τ x))^[r + j] s) = (fun x => a (τ x))^[j] s
  | 0 => by simp
  | r + 1 => by
    rw [Function.iterate_succ_apply, show r + 1 + j = (r + j) + 1 by omega, Function.iterate_succ_apply',
      H.g_f (H.iter_mem hs _), g_iter_f_iter hs j r]

/-- **Bipartite**: `a s` is never in the forward orbit of `s` under `a ∘ τ`. -/
theorem bipartite {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) (t : ℕ) : (fun x => a (τ x))^[t] s ≠ a s := by
  intro h
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' t
  · have hv := H.iter_mem hs r
    apply H.a_ne _ hv.1 hv.2
    rw [H.a_iter hs r, ← h, two_mul, H.g_iter_f_iter hs r r]
  · have hv := H.iter_mem hs r
    apply H.t_ne _ hv.1 hv.2
    have e : a ((fun x => a (τ x))^[r] s) = a (τ ((fun x => a (τ x))^[r] s)) := by
      rw [H.a_iter hs r, ← h, show 2 * r + 1 = r + (r + 1) by omega, H.g_iter_f_iter hs (r + 1) r,
        Function.iterate_succ_apply']
    have := congrArg a e
    rw [H.a_a _ hv.1 hv.2, H.a_a _ (H.t_mem _ hv.1 hv.2).1 (H.t_mem _ hv.1 hv.2).2] at this
    exact this.symm

theorem conn_mem {s u : ℕ} (h : Relation.ReflTransGen (InvAdj a τ) s u) (hs : 1 ≤ s ∧ s ≤ L) : 1 ≤ u ∧ u ≤ L := by
  induction h with
  | refl => exact hs
  | tail _ hst ih =>
    rcases hst with rfl | rfl
    · exact H.a_mem _ ih.1 ih.2
    · exact H.t_mem _ ih.1 ih.2

theorem conn_symm {s u : ℕ} (h : Relation.ReflTransGen (InvAdj a τ) s u) (hs : 1 ≤ s ∧ s ≤ L) :
    Relation.ReflTransGen (InvAdj a τ) u s := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v w hsv hvw ih =>
    have hv := H.conn_mem hsv hs
    refine Relation.ReflTransGen.head ?_ ih
    rcases hvw with rfl | rfl
    · exact Or.inl (H.a_a _ hv.1 hv.2).symm
    · exact Or.inr (H.t_t _ hv.1 hv.2).symm

theorem four_le_orbitCount {x1 x2 x3 x4 : ℕ} (h1 : 1 ≤ x1 ∧ x1 ≤ L) (h2 : 1 ≤ x2 ∧ x2 ≤ L)
    (h3 : 1 ≤ x3 ∧ x3 ≤ L) (h4 : 1 ≤ x4 ∧ x4 ≤ L)
    (d12 : orbitMin (fun x => a (τ x)) L x1 ≠ orbitMin (fun x => a (τ x)) L x2)
    (d13 : orbitMin (fun x => a (τ x)) L x1 ≠ orbitMin (fun x => a (τ x)) L x3)
    (d14 : orbitMin (fun x => a (τ x)) L x1 ≠ orbitMin (fun x => a (τ x)) L x4)
    (d23 : orbitMin (fun x => a (τ x)) L x2 ≠ orbitMin (fun x => a (τ x)) L x3)
    (d24 : orbitMin (fun x => a (τ x)) L x2 ≠ orbitMin (fun x => a (τ x)) L x4)
    (d34 : orbitMin (fun x => a (τ x)) L x3 ≠ orbitMin (fun x => a (τ x)) L x4) :
    4 ≤ orbitCount (fun x => a (τ x)) L := by
  unfold orbitCount
  have hmem : ∀ y, 1 ≤ y ∧ y ≤ L → orbitMin (fun x => a (τ x)) L y ∈
      (List.range' 1 L).filter fun s => orbitMin (fun x => a (τ x)) L s == s := by
    intro y hy
    obtain ⟨hfix, hm1, hm2⟩ := H.orbitMin_fixed hy
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨hm1, by omega⟩, by rw [hfix]; exact beq_self_eq_true _⟩
  have hnd : [orbitMin (fun x => a (τ x)) L x1, orbitMin (fun x => a (τ x)) L x2,
      orbitMin (fun x => a (τ x)) L x3, orbitMin (fun x => a (τ x)) L x4].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨d12, d13, d14⟩, ⟨d23, d24⟩, ?_⟩
    simpa using d34
  have hsub : [orbitMin (fun x => a (τ x)) L x1, orbitMin (fun x => a (τ x)) L x2,
      orbitMin (fun x => a (τ x)) L x3, orbitMin (fun x => a (τ x)) L x4] ⊆
      (List.range' 1 L).filter fun s => orbitMin (fun x => a (τ x)) L s == s := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hmem _ h1
    · exact hmem _ h2
    · exact hmem _ h3
    · exact hmem _ h4
  exact (List.subperm_of_subset hnd hsub).length_le

/-- **One component from few orbits.**  If `a ∘ τ` has fewer than four orbits on `1, …, L` (counted by their least
elements, as `orbitCount` does), then every point is joined to `1` by steps along `a` and `τ`.  Each component of
the graph of `a` and `τ` carries at least two orbits: `s` and `a s` never share one (`bipartite`). -/
theorem conn_of_orbitCount (hL : 1 ≤ L) (hc : orbitCount (fun x => a (τ x)) L < 4) :
    ∀ s, 1 ≤ s ∧ s ≤ L → Relation.ReflTransGen (InvAdj a τ) s 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨s0, hs0, hn⟩ := hne
  have h1 : 1 ≤ 1 ∧ 1 ≤ L := ⟨le_rfl, hL⟩
  have ha1 := H.a_mem 1 le_rfl hL
  have has0 := H.a_mem s0 hs0.1 hs0.2
  have step_a : ∀ x, 1 ≤ x ∧ x ≤ L → Relation.ReflTransGen (InvAdj a τ) x (a x) :=
    fun x _ => Relation.ReflTransGen.single (Or.inl rfl)
  have conn_of : ∀ x y, 1 ≤ x ∧ x ≤ L → SameOrb a τ x y → Relation.ReflTransGen (InvAdj a τ) x y := by
    intro x y _ ⟨t, ht⟩; rw [← ht]; exact conn_iter a τ x t
  -- the six distinctions
  have d12 : orbitMin (fun x => a (τ x)) L 1 ≠ orbitMin (fun x => a (τ x)) L (a 1) := fun e => by
    obtain ⟨t, ht⟩ := H.sameOrb_of_orbitMin h1 ha1 e; exact H.bipartite h1 t ht
  have d34 : orbitMin (fun x => a (τ x)) L s0 ≠ orbitMin (fun x => a (τ x)) L (a s0) := fun e => by
    obtain ⟨t, ht⟩ := H.sameOrb_of_orbitMin hs0 has0 e; exact H.bipartite hs0 t ht
  have d13 : orbitMin (fun x => a (τ x)) L 1 ≠ orbitMin (fun x => a (τ x)) L s0 := fun e =>
    hn (H.conn_symm (conn_of 1 s0 h1 (H.sameOrb_of_orbitMin h1 hs0 e)) h1)
  have d14 : orbitMin (fun x => a (τ x)) L 1 ≠ orbitMin (fun x => a (τ x)) L (a s0) := fun e => by
    have c := conn_of 1 (a s0) h1 (H.sameOrb_of_orbitMin h1 has0 e)
    have c' : Relation.ReflTransGen (InvAdj a τ) 1 s0 := c.tail (Or.inl (H.a_a s0 hs0.1 hs0.2).symm)
    exact hn (H.conn_symm c' h1)
  have d23 : orbitMin (fun x => a (τ x)) L (a 1) ≠ orbitMin (fun x => a (τ x)) L s0 := fun e => by
    have c := conn_of (a 1) s0 ha1 (H.sameOrb_of_orbitMin ha1 hs0 e)
    exact hn (H.conn_symm ((step_a 1 h1).trans c) h1)
  have d24 : orbitMin (fun x => a (τ x)) L (a 1) ≠ orbitMin (fun x => a (τ x)) L (a s0) := fun e => by
    have c := conn_of (a 1) (a s0) ha1 (H.sameOrb_of_orbitMin ha1 has0 e)
    have c' := ((step_a 1 h1).trans c).tail (Or.inl (H.a_a s0 hs0.1 hs0.2).symm)
    exact hn (H.conn_symm c' h1)
  exact absurd hc (not_lt.2 (H.four_le_orbitCount h1 ha1 hs0 has0 d12 d13 d14 d23 d24 d34))

theorem g_iter_sameOrb {x : ℕ} (hx : 1 ≤ x ∧ x ≤ L) (t : ℕ) : SameOrb a τ x ((fun y => τ (a y))^[t] x) := by
  obtain ⟨p, hp1, -, hp⟩ := H.period hx
  refine ⟨p * t - t, ?_⟩
  have e : (fun y => a (τ y))^[t + (p * t - t)] x = x := by
    rw [show t + (p * t - t) = p * t by have : t ≤ p * t := Nat.le_mul_of_pos_left t hp1; omega]
    exact Function.IsPeriodicPt.mul_const hp t
  have := H.g_iter_f_iter hx (p * t - t) t
  rw [e] at this
  exact this.symm

theorem t_eq_a_f {y : ℕ} (hy : 1 ≤ y ∧ y ≤ L) : τ y = a (a (τ y)) :=
  (H.a_a _ (H.t_mem y hy.1 hy.2).1 (H.t_mem y hy.1 hy.2).2).symm

/-- Along `a` and `τ`, one stays in the orbits of `s` and `a s`. -/
theorem conn_orbits {s : ℕ} (hs : 1 ≤ s ∧ s ≤ L) {x : ℕ} (h : Relation.ReflTransGen (InvAdj a τ) s x) :
    SameOrb a τ s x ∨ SameOrb a τ (a s) x := by
  have has := H.a_mem s hs.1 hs.2
  induction h with
  | refl => exact Or.inl ⟨0, rfl⟩
  | @tail u v _ huv ih =>
    rcases ih with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rcases huv with rfl | rfl
      · right; rw [H.a_iter hs t]; exact H.g_iter_sameOrb has t
      · right
        rw [H.t_eq_a_f (H.iter_mem hs t), ← Function.iterate_succ_apply' (fun x => a (τ x)), H.a_iter hs]
        exact H.g_iter_sameOrb has _
    · rcases huv with rfl | rfl
      · left; rw [H.a_iter has t, H.a_a s hs.1 hs.2]; exact H.g_iter_sameOrb hs t
      · left
        rw [H.t_eq_a_f (H.iter_mem has t), ← Function.iterate_succ_apply' (fun x => a (τ x)), H.a_iter has,
          H.a_a s hs.1 hs.2]
        exact H.g_iter_sameOrb hs _

/-- **One component gives exactly two orbits.** -/
theorem orbitCount_of_conn (hL : 1 ≤ L) (hconn : ∀ s, 1 ≤ s ∧ s ≤ L → Relation.ReflTransGen (InvAdj a τ) s 1) :
    orbitCount (fun x => a (τ x)) L = 2 := by
  have h1 : 1 ≤ 1 ∧ 1 ≤ L := ⟨le_rfl, hL⟩
  have ha1 := H.a_mem 1 le_rfl hL
  have d12 : orbitMin (fun x => a (τ x)) L 1 ≠ orbitMin (fun x => a (τ x)) L (a 1) := fun e => by
    obtain ⟨t, ht⟩ := H.sameOrb_of_orbitMin h1 ha1 e; exact H.bipartite h1 t ht
  have hmem : ∀ y, 1 ≤ y ∧ y ≤ L → orbitMin (fun x => a (τ x)) L y ∈
      (List.range' 1 L).filter fun s => orbitMin (fun x => a (τ x)) L s == s := by
    intro y hy
    obtain ⟨hfix, hm1, hm2⟩ := H.orbitMin_fixed hy
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨hm1, by omega⟩, by rw [hfix]; exact beq_self_eq_true _⟩
  have hnd2 : [orbitMin (fun x => a (τ x)) L 1, orbitMin (fun x => a (τ x)) L (a 1)].Nodup := by
    simpa using d12
  have hfnd : ((List.range' 1 L).filter fun s => orbitMin (fun x => a (τ x)) L s == s).Nodup :=
    List.Nodup.filter _ List.nodup_range'
  have hsub1 : ((List.range' 1 L).filter fun s => orbitMin (fun x => a (τ x)) L s == s) ⊆
      [orbitMin (fun x => a (τ x)) L 1, orbitMin (fun x => a (τ x)) L (a 1)] := by
    intro x hx
    rw [List.mem_filter, List.mem_range'_1, beq_iff_eq] at hx
    obtain ⟨hxL, hfix⟩ := hx
    have hS : 1 ≤ x ∧ x ≤ L := ⟨hxL.1, by omega⟩
    rcases H.conn_orbits h1 (H.conn_symm (hconn x hS) hS) with ho | ho
    · rw [← hfix, H.orbitMin_congr h1 ho]; exact List.mem_cons_self
    · rw [← hfix, H.orbitMin_congr ha1 ho]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hsub2 : [orbitMin (fun x => a (τ x)) L 1, orbitMin (fun x => a (τ x)) L (a 1)] ⊆
      ((List.range' 1 L).filter fun s => orbitMin (fun x => a (τ x)) L s == s) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hmem _ h1
    · exact hmem _ ha1
  have l1 := (List.subperm_of_subset hfnd hsub1).length_le
  have l2 := (List.subperm_of_subset hnd2 hsub2).length_le
  simp only [List.length_cons, List.length_nil] at l1 l2
  unfold orbitCount
  omega

end InvPair

/-! ### The plat: one component means one class of cables -/

theorem thru_thruInv : ∀ (w : List ℤ) (x : ℕ), thru w (thruInv w x) = x
  | [], _ => rfl
  | l :: w, x => by rw [thruInv_cons, thru_cons, swapPos_swapPos, thru_thruInv w]

/-- Up through the braid from bottom position `s`, along the cap, and down through the braid. -/
def capRet (P : Plat) (s : ℕ) : ℕ := thruInv P.word (partner P.top (thru P.word s))

theorem partner_facts {L : ℕ} {p : List (ℕ × ℕ)} (h : IsNCPairing L p = true) (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ L) :
    (1 ≤ partner p s ∧ partner p s ≤ L) ∧ partner p (partner p s) = s ∧ partner p s ≠ s := by
  obtain ⟨-, hok, hlen⟩ := cupPlan_spec h
  obtain ⟨c, rfl⟩ : ∃ c, s = c + 1 := ⟨s - 1, by omega⟩
  have hlt := planPartner_lt _ hok c (by omega)
  obtain ⟨hinv, hne⟩ := planPartner_invol _ hok c (by omega)
  rw [partner_eq_planPartner h c (by omega)]
  refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
  rw [partner_eq_planPartner h _ (by omega), hinv]

theorem k_add_one (P : Plat) (hP : IsPlat P) : P.k + 1 = 2 * P.b := by
  have := hP.1; unfold k; omega

/-- The bottom pairing and the cap return are fixed-point-free involutions of the bottom positions. -/
theorem invPair_plat (P : Plat) (hP : IsPlat P) : InvPair (2 * P.b) (partner P.bot) (capRet P) := by
  have hv : Valid P.k P.word := hP.2.1
  have hk := k_add_one P hP
  have htop := partner_facts hP.2.2.2
  have hth : ∀ s, 1 ≤ s → s ≤ 2 * P.b → 1 ≤ thru P.word s ∧ thru P.word s ≤ 2 * P.b := fun s h1 h2 => by
    have := thru_mem hv (x := s) ⟨h1, by omega⟩; omega
  have hthi : ∀ s, 1 ≤ s → s ≤ 2 * P.b → 1 ≤ thruInv P.word s ∧ thruInv P.word s ≤ 2 * P.b := fun s h1 h2 => by
    have := thruInv_mem hv (x := s) ⟨h1, by omega⟩; omega
  refine ⟨fun s h1 h2 => (partner_facts hP.2.2.1 s h1 h2).1, fun s h1 h2 => (partner_facts hP.2.2.1 s h1 h2).2.1,
    fun s h1 h2 => (partner_facts hP.2.2.1 s h1 h2).2.2, fun s h1 h2 => ?_, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · have h3 := hth s h1 h2
    have h4 := (htop _ h3.1 h3.2).1
    exact hthi _ h4.1 h4.2
  · have h3 := hth s h1 h2
    unfold capRet
    rw [thru_thruInv, (htop _ h3.1 h3.2).2.1, thruInv_thru]
  · have h3 := hth s h1 h2
    intro e
    unfold capRet at e
    have := congrArg (thru P.word) e
    rw [thru_thruInv] at this
    exact (htop _ h3.1 h3.2).2.2 this

/-- **A plat knot is connected**: every bottom position is joined to position `1` by steps along the bottom pairing
and along the cap return (`conn_of_orbitCount`, since one component is two orbits of the return map). -/
theorem conn_of_isPlatKnot (P : Plat) (hP : IsPlatKnot P) :
    ∀ s, 1 ≤ s ∧ s ≤ 2 * P.b → Relation.ReflTransGen (InvAdj (partner P.bot) (capRet P)) s 1 := by
  have hc := hP.2
  unfold platComponents at hc
  exact (invPair_plat P hP.1).conn_of_orbitCount (by have := hP.1.1; omega) (by
    show orbitCount (retMap P) (2 * P.b) < 4; omega)

/-- Bottom position `s` as a cable (from `0`). -/
def toFin (k s : ℕ) : Fin (k + 1) := ⟨(s - 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

theorem toFin_val {k s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ k + 1) : ((toFin k s : Fin (k + 1)) : ℕ) = s - 1 :=
  Nat.mod_eq_of_lt (by omega)

theorem platRel_step (P : Plat) (hP : IsPlat P) {u t : ℕ} (hu : 1 ≤ u ∧ u ≤ 2 * P.b)
    (h : InvAdj (partner P.bot) (capRet P) u t) : platRel P (toFin P.k u) (toFin P.k t) := by
  have hv : Valid P.k P.word := hP.2.1
  have hk := k_add_one P hP
  have hI := invPair_plat P hP
  set i := toFin P.k u with hi_def
  have hi : (i : ℕ) = u - 1 := toFin_val hu.1 (by omega)
  rcases h with rfl | rfl
  · left
    obtain ⟨-, hok, hlen⟩ := cupPlan_spec hP.2.2.1
    have hpp := partner_eq_planPartner hP.2.2.1 (u - 1) (by omega)
    rw [show u - 1 + 1 = u by omega] at hpp
    have hlt := planPartner_lt _ hok (u - 1) (by omega)
    have hm := hI.a_mem u hu.1 hu.2
    apply Fin.ext
    rw [toFin_val hm.1 (by omega), finPP_val _ _ _ (by rw [hi]; omega), hi, hpp]
    omega
  · right
    set π := TLC.wordPermM P.k P.word
    obtain ⟨-, hok, hlen⟩ := cupPlan_spec hP.2.2.2
    have hthru : thru P.word u = (π i : ℕ) + 1 := by
      rw [← thru_perm hv i, hi, show u - 1 + 1 = u by omega]
    have hlt := planPartner_lt _ hok (π i) (by omega)
    have hpt : partner P.top ((π i : ℕ) + 1) = (finPP (cupPlan (2 * P.b) P.top) P.k (π i) : ℕ) + 1 := by
      rw [partner_eq_planPartner hP.2.2.2 _ (by omega), finPP_val _ _ _ (by omega)]
    have hret : capRet P u = ((π⁻¹ (finPP (cupPlan (2 * P.b) P.top) P.k (π i)) : Fin (P.k + 1)) : ℕ) + 1 := by
      unfold capRet; rw [hthru, hpt, thruInv_perm hv]
    have hm := hI.t_mem u hu.1 hu.2
    apply Fin.ext
    rw [toFin_val hm.1 (by omega), hret]
    omega

/-- **The transport relation of a plat knot joins every cable to cable `0`.** -/
theorem platRel_conn (P : Plat) (hP : IsPlatKnot P) (i : Fin (P.k + 1)) : Relation.ReflTransGen (platRel P) i 0 := by
  have hk := k_add_one P hP.1
  have hI := invPair_plat P hP.1
  have hs : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ 2 * P.b := ⟨by omega, by omega⟩
  have key : ∀ t, Relation.ReflTransGen (InvAdj (partner P.bot) (capRet P)) ((i : ℕ) + 1) t →
      Relation.ReflTransGen (platRel P) (toFin P.k ((i : ℕ) + 1)) (toFin P.k t) := by
    intro t h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v hsu huv ih => exact ih.tail (platRel_step P hP.1 (hI.conn_mem hsu hs) huv)
  have := key 1 (conn_of_isPlatKnot P hP _ hs)
  have e1 : toFin P.k ((i : ℕ) + 1) = i := Fin.ext (by rw [toFin_val (by omega) (by omega)]; omega)
  have e2 : toFin P.k 1 = 0 := Fin.ext (by rw [toFin_val le_rfl (by omega)]; rfl)
  rwa [e1, e2] at this

/-- The closure of the plat is connected: every bottom position is joined to `1` by the bottom pairing and the cap
return. -/
def PlatConnected (P : Plat) : Prop :=
  ∀ s, 1 ≤ s ∧ s ≤ 2 * P.b → Relation.ReflTransGen (InvAdj (partner P.bot) (capRet P)) s 1

/-- **Connectivity ↔ one component**: for a plat, the graph of the bottom pairing and the cap return is connected
exactly when `platComponents P = 1`. -/
theorem platConnected_iff (P : Plat) (hP : IsPlat P) : PlatConnected P ↔ platComponents P = 1 := by
  have hI := invPair_plat P hP
  have hL : 1 ≤ 2 * P.b := by have := hP.1; omega
  constructor
  · intro h
    unfold platComponents
    rw [show orbitCount (retMap P) (2 * P.b) = 2 from hI.orbitCount_of_conn hL h]
  · intro h
    exact conn_of_isPlatKnot P ⟨hP, h⟩

end Engine.Plat

namespace TLC
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat K)
open JW Engine.Plat

/-- **Merge headline.**  For a plat knot, with `δ = −A² − A⁻²` and `Δ_j ≠ 0` for `j < n`, the plat bracket is the
closure of `f_n` on the first cable times the plat word: all `2b` cable projectors merge into one along the single
component. -/
theorem tr_PoutP_knot (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n : ℕ) (hΔ : ∀ j < n, Δ T.δ j ≠ 0)
    (P : Engine.Plat) (hP : IsPlatKnot P) :
    T.platBracket A n P = T.tr (NS n P.k) (T.f (NS n P.k) n * T.cableW A n P.k (platWord P)) := by
  rw [T.platBracket_eq_trW A hA hδA n hΔ P hP.1, T.tr_PoutP_merge A hA hδA n hΔ P hP.1 (platRel_conn P hP)]

/-- The cut plat word lies in the Temperley–Lieb algebra of `n` strands. -/
theorem cutM_platWord_mem_A (A : K) (n : ℕ) (P : Engine.Plat) (hP : IsPlat P) :
    Recon.cutM T n P.k (T.cableW A n P.k (platWord P)) ∈ JW.A (T.tl n) n :=
  Recon.cutM_mem_A T n P.k (T.cableW_mem_A A n P.k _ (platWord_valid P hP))

/-- **Merge + cut + augmentation**, plats.  For a plat knot, if the plat word with all but the first cable closed
(`cutM`) is `c • 1` modulo the ideal of `End n`, the plat bracket is `c · Δ_n`. -/
theorem tr_PoutP_cable (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n : ℕ) (hΔ : JW.Good (T.tl n) n)
    (hΔ' : ∀ j < n, Δ T.δ j ≠ 0) (P : Engine.Plat) (hP : IsPlatKnot P) {c : K}
    (hc : Recon.cutM T n P.k (T.cableW A n P.k (platWord P)) - c • 1 ∈ JW.I (T.tl n) n) :
    T.platBracket A n P = c * JW.Δ T.δ n := by
  rw [T.tr_PoutP_knot A hA hδA n hΔ' P hP, Recon.tr_f_mul_cutM, Recon.tr_f_mul_of_decomp T hδ n hΔ hc]

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.fsh_Ecab
#print axioms JonesRec.TLC.TLCat.Ecab_fsh
#print axioms JonesRec.Recon.M.tr_merge_rel
#print axioms JonesRec.TLC.TLCat.cupsOfK_slide
#print axioms JonesRec.TLC.TLCat.capsOfK_slide'
#print axioms JonesRec.TLC.TLCat.tr_PoutP_merge
#print axioms JonesRec.Engine.Plat.partner_eq_planPartner
#print axioms JonesRec.Engine.Plat.InvPair.conn_of_orbitCount
#print axioms JonesRec.Engine.Plat.InvPair.orbitCount_of_conn
#print axioms JonesRec.Engine.Plat.platConnected_iff
#print axioms JonesRec.Engine.Plat.platRel_conn
#print axioms JonesRec.TLC.TLCat.tr_PoutP_knot
#print axioms JonesRec.TLC.TLCat.tr_PoutP_cable
