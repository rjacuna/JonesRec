import JonesRec.TL.Plat.Orth

/-!
# The plat engine computes the Kauffman–Lins plat bracket

`Engine/Plat/Algorithm.lean` defines the plat engine `closureP A n L bot top w`: start from the cup vector of the
insertion plan `bot` on the admissible label paths of `L` cables, apply the letters of `w` by `letterStep`, and
close against the cup vector of `top` weighted by `metric`.  `TL/KLPlat.lean` defines the categorical bracket
`platBracketPlan A n L bot top w = tr₀(capsOfK top ∘ (PoutC · cableK w · PoutC) ∘ cupsOfK bot)`.  This file proves
they are equal for every number of cables `L = 2b ≥ 2`, every pair of valid insertion plans and every word.

* **`closureP_eq_platBracketPlan`.**  In every Temperley–Lieb category with a dagger, loop value
  `δ = −(A² + A⁻²) ≠ 0`, `A² ≠ A⁻²` and `Δ_k ≠ 0` for `k ≤ 2bn`: for valid plans `bot`, `top` (`PlanOK`) of the
  same length `b ≥ 1` and every word in `σ₁^{±1}, …, σ_{2b−1}^{±1}`,
  `closureP A n (2b) bot top w = platBracketPlan A n (2b) bot top w`.  Route: the projected cups are the state of
  `cupVec bot` (`PoutC_cupsOfK`), the word acts on states as the engine's fold (`cableK_st`), the projectors fix
  states (`PoutC_st`); the caps are the dagger of the projected cups of `top` (`dag_cupsOfK`, `dag_PoutC`), so
  against one comb they give `cupVec top p · metric p` by comb orthogonality (`orth_same`, `orth_diff`,
  `NT_eq_metric`); the engine's eager tables read back as functions (`closureP_eq`).
* **`closureP_eq_platBracketPlan_of_qint`**: the same with genericity in the engine's terms, `[k] ≠ 0` for
  `1 ≤ k ≤ 2bn + 2` (`Δ_k` up to `k = 2bn` is `[k + 1]`; `δ ≠ 0` is `[2] ≠ 0`, needed at `n = 0`).
* **`closureP_eq_platBracket`**: on a plat `P` (`IsPlat P`: `b ≥ 1`, letters in range, non-crossing perfect
  pairings, whose insertion plans are valid by `cupPlan_spec`), `EngineP.closure A P n = platBracket A n P`, under
  `[k] ≠ 0` for `k ≤ 2bn + 2`.
* **The Markov closure.**  `closureP_eq_platBracketPlan_nested`: the nested plan on `2m` cables;
  `closureP_nested_eq_trM`: for a `Valid k` word, the engine's closure of the nested `(2k + 2)`-plat is
  `tr_{NS n k}(PoutM n k · cableM A n k w)` (with `platBracketPlan_nested_eq_trM`, `TL/KLPlat.lean`), under
  `[j] ≠ 0` for `j ≤ 2(k + 1)n + 2`; `klJonesM_eq_closureP`: `klJonesM` is the framing-corrected engine closure.

The genericity order `2bn + 2` is that of the categorical identity (the comb on `2b` cables has root labels up to
`2bn` in the middle of the word).  It is larger than the engine's own denominator order `platGenOrder b n = bn + 1`;
the certified chain reaches the latter through a transcendental point, as the 3-strand chain does.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open Engine.Plat

/-- **The engine's closure is the plat bracket**: every plat on `2b ≥ 2` cables whose bottom and top are valid
cup-insertion plans, every word in `σ₁^{±1}, …, σ_{2b−1}^{±1}`, every colour `n`, in every dagger Temperley–Lieb
category with loop value `−(A² + A⁻²)` and `Δ_k ≠ 0` for `k ≤ 2bn`. -/
theorem closureP_eq_platBracketPlan (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n : ℕ) (bot top : List ℕ) (hb : PlanOK bot) (ht : PlanOK top) (hlen : top.length = bot.length)
    (hne : bot ≠ []) (hΔ : ∀ k ≤ 2 * bot.length * n, JW.Δ T.δ k ≠ 0) (w : List ℤ)
    (hw : ∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ 2 * bot.length) :
    closureP A n (2 * bot.length) bot top w = T.platBracketPlan A n (2 * bot.length) bot top w := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * bot.length = k + 1 := ⟨2 * bot.length - 1, by
    have : bot.length ≠ 0 := fun h => hne (List.length_eq_zero_iff.1 h)
    omega⟩
  have hcup := T.PoutC_cupsOfK D hδ0 A hA h4 hδA n (2 * bot.length * n) hΔ bot hb le_rfl
  have hcupt := T.PoutC_cupsOfK D hδ0 A hA h4 hδA n (2 * bot.length * n) hΔ top ht (by rw [hlen])
  have hdag := T.dag_cupsOfK D n top ht
  rw [hlen] at hcupt hdag
  rw [hk] at hcup hcupt hdag hΔ hw ⊢
  have hword : T.comp (T.PoutC n (k + 1) * T.cableK A n (k + 1) w * T.PoutC n (k + 1)) (T.cupsOfK n bot (k + 1)) =
      T.st n (k + 1) (w.foldl (letterStep A n (paths n (k + 1))) (cupVec A n bot)) := by
    rw [T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc, hcup,
      T.cableK_st D hδ0 A hA h4 hδA n (k + 1) hΔ w hw, T.PoutC_st n (k + 1) hΔ]
  have hΔp : ∀ (q : List ℕ), AP n (k + 1) q → ∀ m ≤ k + 1, ∀ i ≤ lab q m + n, JW.Δ T.δ i ≠ 0 :=
    fun q hq m hm i hi => hΔ i (by
      have := hq.lab_le m hm
      rcases Nat.lt_or_ge m (k + 1) with h | h
      · have : (m + 1) * n ≤ (k + 1) * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.succ_mul] at this; omega
      · obtain rfl : m = k + 1 := by omega
        rw [hq.2.2.2] at hi
        have : 1 * n ≤ (k + 1) * n := Nat.mul_le_mul_right n (by omega)
        omega)
  have hcaps : ∀ p ∈ (paths n (k + 1)).toFinset, T.comp (T.capsOfK n top (k + 1)) (T.combT n (lab p) (k + 1) 0) =
      (cupVec A n top p * metric A n (k + 1) p) • T.id 0 := by
    intro p hp
    have hP := mem_paths'.1 hp
    rw [← hdag, ← T.PoutC_combT n (lab p) (k + 1) 0 (fun i hi j hj => hΔp p hP i (by omega) j hj), ← T.comp_assoc,
      ← T.dag_PoutC D n (k + 1), ← D.dag_comp, hcupt]
    unfold st
    rw [map_sum, T.fsum_comp, Finset.sum_eq_single p]
    · rw [map_smul, T.comp_smul_left, T.orth_same D hδ0 n (lab p) (lab p) hP.2.1 k (fun _ _ => rfl)
          (fun m hm => hΔp p hP m (by omega)) 0,
        smul_smul, show T.f 0 0 = T.id 0 from JW.f_zero _]
      congr 1
      rw [← T.NT_eq_metric A hA h4 hδA hδ0 n (k + 1) p hP hΔ]
      show _ = _ * (T.NT n (lab p) k * (T.θg (lab p k) n (lab p (k + 1)) / JW.Δ T.δ (lab p (k + 1))))
      rw [hP.2.2.2]
    · intro q hq hqp
      have hQ := mem_paths'.1 hq
      have hd : ∃ m < k + 1, lab p m ≠ lab q m := by
        by_contra h
        push Not at h
        exact hqp (ext_lab (by rw [hP.1, hQ.1]) fun i hi => by
          rw [hQ.1] at hi
          rcases Nat.lt_or_ge i (k + 1) with h' | h'
          · exact (h i h').symm
          · obtain rfl : i = k + 1 := by omega
            rw [hP.2.2.2, hQ.2.2.2])
      rw [map_smul, T.comp_smul_left,
        T.orth_diff D hδ0 n (lab p) (lab q) hP.2.1 hQ.2.1 (k + 1) (fun m hm => hΔp p hP m (by omega)) hd 0 0,
        smul_zero]
    · intro h; exact absurd hp h
  unfold platBracketPlan
  rw [hword]
  unfold st
  rw [T.comp_fsum, map_sum, closureP_eq, ← List.sum_toFinset _ (paths_nodup n (k + 1))]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [T.comp_smul_right, hcaps p hp, smul_smul, map_smul, T.tr_zero, smul_eq_mul, mul_one]
  ring

/-- **The same, genericity in the engine's terms**: `[k] ≠ 0` for `1 ≤ k ≤ 2bn + 2`. -/
theorem closureP_eq_platBracketPlan_of_qint (D : Dagger T) (A : K) (hA : A ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n : ℕ) (bot top : List ℕ) (hb : PlanOK bot) (ht : PlanOK top)
    (hlen : top.length = bot.length) (hne : bot ≠ [])
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * bot.length * n + 2 → Engine.qint A k ≠ 0) (w : List ℤ)
    (hw : ∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ 2 * bot.length) :
    closureP A n (2 * bot.length) bot top w = T.platBracketPlan A n (2 * bot.length) bot top w := by
  have h4 := h4_of_qint A (hq 1 le_rfl (by omega))
  have hδ0 := δ_ne_of_qint A hδA (hq 1 le_rfl (by omega)) (hq 2 (by omega) (by omega))
  have hΔ := Δ_ne_of_qint A hA hδA (2 * bot.length * n) (fun k h1 h2 => hq k h1 (by omega))
  exact T.closureP_eq_platBracketPlan D hδ0 A hA h4 hδA n bot top hb ht hlen hne hΔ w hw

/-- **The plat engine computes the Kauffman–Lins plat bracket**: for every plat `P` on `2b` strands (`IsPlat P`:
`b ≥ 1`, letters `±1, …, ±(2b − 1)`, non-crossing perfect pairings at the bottom and the top) and every colour `n`,
`EngineP.closure A P n = platBracket A n P` in every dagger Temperley–Lieb category with loop value `−(A² + A⁻²)`
where `[1], …, [2bn + 2] ≠ 0`.  Links are allowed. -/
theorem closureP_eq_platBracket (D : Dagger T) (A : K) (hA : A ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (P : Engine.Plat) (hP : IsPlat P) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * P.b * n + 2 → Engine.qint A k ≠ 0) :
    EngineP.closure A P n = T.platBracket A n P := by
  obtain ⟨hb1, hwr, hbot, htop⟩ := hP
  obtain ⟨-, hbok, hblen⟩ := cupPlan_spec hbot
  obtain ⟨-, htok, htlen⟩ := cupPlan_spec htop
  unfold EngineP.closure platBracket
  generalize cupPlan (2 * P.b) P.bot = bot at hbok hblen ⊢
  generalize cupPlan (2 * P.b) P.top = top at htok htlen ⊢
  rw [← hblen]
  refine T.closureP_eq_platBracketPlan_of_qint D A hA hδA n bot top hbok htok (by omega)
    (fun h => by rw [h] at hblen; simp at hblen; omega) (by rw [hblen]; exact hq) P.word
    (fun l hl => ⟨(hwr l hl).1, by have := (hwr l hl).2; omega⟩)

/-- **The Markov closure of any braid on `m ≥ 1` strands, drawn as the nested `2m`-plat.** -/
theorem closureP_eq_platBracketPlan_nested (D : Dagger T) (A : K) (hA : A ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (m n : ℕ) (hm : 1 ≤ m)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * m * n + 2 → Engine.qint A k ≠ 0) (w : List ℤ)
    (hw : ∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ 2 * m) :
    closureP A n (2 * m) (nestedPlan m) (nestedPlan m) w =
      T.platBracketPlan A n (2 * m) (nestedPlan m) (nestedPlan m) w := by
  have hlen := length_nestedPlan m
  have := T.closureP_eq_platBracketPlan_of_qint D A hA hδA n (nestedPlan m) (nestedPlan m) (planOK_nested m)
    (planOK_nested m) rfl (fun h => by rw [← List.length_eq_zero_iff, hlen] at h; omega)
    (by rw [hlen]; exact hq) w (by rw [hlen]; exact hw)
  rwa [hlen] at this

/-- **The Markov link**: for a `Valid k` word, the engine's closure of the nested `(2k + 2)`-plat is the
Kauffman–Lins Markov trace `tr_{NS n k}(PoutM n k · cableM A n k w)`, under `[j] ≠ 0` for `j ≤ 2(k + 1)n + 2`. -/
theorem closureP_nested_eq_trM (D : Dagger T) (A : K) (hA : A ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n k : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint A j ≠ 0) (w : List ℤ) (hv : Valid k w) :
    closureP A n (2 * (k + 1)) (nestedPlan (k + 1)) (nestedPlan (k + 1)) w =
      T.tr (NS n k) (T.PoutM n k * T.cableM A n k w) := by
  rw [T.closureP_eq_platBracketPlan_nested D A hA hδA (k + 1) n (by omega) hq w
    (fun l hl => ⟨(hv l hl).1, by have := (hv l hl).2; omega⟩)]
  refine T.platBracketPlan_nested_eq_trM A n k w hv (fun j hj => ?_)
  have hn : n ≤ 2 * (k + 1) * n := Nat.le_mul_of_pos_left n (by omega)
  exact Δ_ne_of_qint A hA hδA (2 * (k + 1) * n) (fun i h1 h2 => hq i h1 (by omega)) j (by omega)

/-- **`klJonesM` from the engine**: the Kauffman–Lins invariant of the Markov closure is the framing-corrected
engine closure of the nested plat. -/
theorem klJonesM_eq_closureP (D : Dagger T) (A : K) (hA : A ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n k : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint A j ≠ 0) (w : List ℤ) (hv : Valid k w) :
    T.klJonesM A n k w = ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
      closureP A n (2 * (k + 1)) (nestedPlan (k + 1)) (nestedPlan (k + 1)) w / JW.Δ T.δ n := by
  rw [T.closureP_nested_eq_trM D A hA hδA n k hq w hv]; rfl

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.closureP_eq_platBracketPlan
#print axioms JonesRec.TLC.TLCat.closureP_eq_platBracketPlan_of_qint
#print axioms JonesRec.TLC.TLCat.closureP_eq_platBracket
#print axioms JonesRec.TLC.TLCat.closureP_eq_platBracketPlan_nested
#print axioms JonesRec.TLC.TLCat.closureP_nested_eq_trM
#print axioms JonesRec.TLC.TLCat.klJonesM_eq_closureP
