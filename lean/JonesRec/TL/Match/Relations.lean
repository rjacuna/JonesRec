import JonesRec.TL.Match.Gens

/-!
# The matchings model, IV: the planar relations at partition level

The relations of `Cat.lean`, each with its loop count, as equalities of partitions: the loop (`loop_comp`, one
loop), the two zigzags (`zig_comp` in `Gens.lean`, `zag_comp`; no loop), far commutation of two caps, two cups,
a cap and a cup in either order (`cap_cap_comp`, `cup_cup_comp`, `cap_cup_comp`, `cup_cap_comp`; no loop), and
the two closure counts: `tr_wr_e_count` (closing the added strand through the last cap–cup gives back the
closure of `p`) and `ncl_idP_zero`.

The proofs follow one pattern: rewrite both sides with the local formulas of `Gens.lean`, turn them into kernels
of explicit labellings of the boundary written without dependent proofs (`sv`: side and value), and compare the
labels by `split_ifs; omega`. `tr_wr_e_count` identifies the annulus of the closure with `p ⊔ closer` pulled back
along `min j n`.
-/

namespace JonesRec
namespace TLC
namespace Match

open Function

/-! ### Far commutation of two cups, by kernel labels -/

/-- Labels of `cup j ∘ cup i` at a boundary point `(side, value)`. -/
def LL (i j : ℕ) : Bool × ℕ → ℕ ⊕ Unit
  | (false, p) => Sum.inl (if p < i then p else p + 2)
  | (true, p) => if j ≤ p ∧ p < j + 2 then Sum.inr () else
      Sum.inl (if (if p < j then p else p - 2) < i then (if p < j then p else p - 2)
        else if (if p < j then p else p - 2) < i + 2 then i else (if p < j then p else p - 2))

theorem cupcup_lab (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n + 2) (u : Fin n ⊕ Fin (n + 4)) :
    (Sum.map (cupL n i) id ∘ cupπ (n + 2) j hj) u = LL i j (sv u) := by
  rcases u with ⟨p, hp⟩ | ⟨p, hp⟩
  · rfl
  · simp only [comp_apply, cupπ, sv, LL]
    split_ifs <;> simp_all [cupL] <;> omega

set_option maxHeartbeats 1600000 in
theorem cup_cup_comp (n i k : ℕ) (h : i + k ≤ n) :
    comp (cupP (n + 2) (i + 2 + k)) (cupP n i) = comp (cupP (n + 2) i) (cupP n (i + k)) := by
  rw [show cupP n i = Setoid.ker (cupL n i) from rfl, show cupP n (i + k) = Setoid.ker (cupL n (i + k)) from rfl,
    comp_cup_ker _ _ (by omega), comp_cup_ker _ _ (by omega),
    ker_congr (cupcup_lab n i (i + 2 + k) (by omega) (by omega)),
    ker_congr (cupcup_lab n (i + k) i (by omega) (by omega))]
  ext u w
  simp only [Setoid.ker_def]
  rcases u with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases w with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    simp only [sv, LL] <;> split_ifs <;> simp <;> omega

/-! ### The loop, the zigzags, far commutation, the Markov count -/

section relations
theorem loop_comp (n i : ℕ) (hi : i ≤ n) : comp (capP n i) (cupP n i) = idP n := by
  rw [comp_cap n i hi]
  ext u w
  rw [Setoid.comap_rel, sup_pairS_iff]
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    simp only [cupP_apply, idP_apply, cupL, idL, skip, Sum.map_inl, Sum.map_inr, id, Sum.elim_inl,
      Sum.elim_inr] <;>
    split_ifs <;> (try simp only [true_and, and_true, true_or, or_true, iff_true, true_iff] at *) <;> omega
theorem loop_nloops (n i : ℕ) (hi : i ≤ n) : nloops (capP n i) (cupP n i) = 1 := by
  apply nloops_cap_of_not_reach n i hi
  rintro ⟨v, hv⟩
  rw [sup_pairS_iff] at hv
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
    simp only [cupP_apply, cupL, skip, Sum.map_inl, Sum.map_inr, id, Sum.elim_inl,
      Sum.elim_inr] at hv <;>
    split_ifs at hv <;> (try simp only [Fin.val_mk] at *) <;> (try split_ifs at hv) <;>
    (try simp only [true_and, and_true] at *) <;> omega
theorem zig_nloops' (n i : ℕ) (hi : i ≤ n) : nloops (capP (n + 1) i) (cupP (n + 1) (i + 1)) = 0 :=
  zig_loops n i hi
theorem zag_comp (n i : ℕ) (hi : i ≤ n) : comp (capP (n + 1) (i + 1)) (cupP (n + 1) i) = idP (n + 1) := by
  rw [comp_cap (n + 1) (i + 1) (by omega)]
  ext u w
  rw [Setoid.comap_rel, sup_pairS_iff]
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    simp only [cupP_apply, idP_apply, cupL, idL, skip, Sum.map_inl, Sum.map_inr, id, Sum.elim_inl,
      Sum.elim_inr] <;>
    split_ifs <;> (try simp only [true_and, and_true, true_or, or_true, iff_true, true_iff] at *) <;> omega
theorem zag_nloops (n i : ℕ) (hi : i ≤ n) : nloops (capP (n + 1) (i + 1)) (cupP (n + 1) i) = 0 := by
  refine nloops_cap_of_reach (n + 1) (i + 1) (by omega) _ ⟨Sum.inr ⟨i, by omega⟩, ?_⟩
  refine (le_sup_left : cupP (n + 1) i ≤ _) ?_
  simp only [cupP_apply, cupL, skip, Sum.map_inr, Sum.elim_inr]
  split_ifs <;> simp_all
theorem cap_cap_comp (n i k : ℕ) (h : i + k ≤ n) :
    comp (capP n i) (capP (n + 2) (i + 2 + k)) = comp (capP n (i + k)) (capP (n + 2) i) := by
  rw [comp_cap n i (by omega), comp_cap n (i + k) h]
  unfold capP
  rw [ker_sup_pairS, ker_sup_pairS, comap_ker, comap_ker]
  apply ker_congr
  rintro (⟨j, hj⟩ | ⟨t, ht⟩)
  · simp only [Function.comp_apply, Sum.map_inl, id, capL, Sum.elim_inl, Sum.elim_inr]
    split_ifs <;> omega
  · simp only [Function.comp_apply, Sum.map_inr, capL, skip, Sum.elim_inr]
    by_cases h1 : t < i
    · have h2 : t < i + k := by omega
      simp only [h1, h2, if_true]
      split_ifs <;> omega
    · by_cases h2 : t < i + k
      · simp only [h1, h2, if_true, if_false]
        split_ifs <;> omega
      · simp only [h1, h2, if_false]
        split_ifs <;> omega
/-- Labels of `cap (i+2+k) ∘ cup i` (left side of `cap_cup_comp`). -/
private def u7L1 (i k : ℕ) : Bool × ℕ → ℕ
  | (false, p) => if p < i then p else if p = i + k + 1 then i + k + 2 else p + 2
  | (true, t) => if t < i then t else if t < i + 2 then i else if t < i + 2 + k then t else t + 2
/-- Labels of `cup i ∘ cap (i+k)` (right side of `cap_cup_comp`). -/
private def u7L2 (i k : ℕ) : Bool × ℕ → ℕ ⊕ Unit
  | (false, p) => Sum.inl (if p < i + k then p else if p < i + k + 2 then i + k else p)
  | (true, t) => if t < i then Sum.inl t else if t < i + 2 then Sum.inr () else
      if t < i + k + 2 then Sum.inl (t - 2) else Sum.inl t
private theorem u7_lab1 (n i k : ℕ) (h : i + k ≤ n) (u : Fin (n + 2) ⊕ Fin (n + 2)) :
    ((fun v => if cupL (n + 2) i v = cupL (n + 2) i (Sum.inr ⟨i + 2 + k + 1, by omega⟩) then
        cupL (n + 2) i (Sum.inr ⟨i + 2 + k, by omega⟩) else cupL (n + 2) i v) ∘
      Sum.map id (skip (n + 2) (i + 2 + k))) u = u7L1 i k (sv u) := by
  rcases u with ⟨p, hp⟩ | ⟨t, ht⟩
  · simp only [Function.comp_apply, Sum.map_inl, id, cupL, Sum.elim_inl, Sum.elim_inr, sv, u7L1]
    split_ifs <;> omega
  · simp only [Function.comp_apply, Sum.map_inr, cupL, Sum.elim_inr, sv, u7L1, skip]
    by_cases h1 : t < i + 2 + k
    · simp only [h1, if_true]
      split_ifs <;> omega
    · simp only [h1, if_false]
      split_ifs <;> omega
private theorem u7_lab2 (n i k : ℕ) (h : i + k ≤ n) (u : Fin (n + 2) ⊕ Fin (n + 2)) :
    (Sum.map (capL n (i + k)) id ∘ cupπ n i (by omega)) u = u7L2 i k (sv u) := by
  rcases u with ⟨p, hp⟩ | ⟨t, ht⟩
  · simp only [Function.comp_apply, cupπ, Sum.map_inl, capL, Sum.elim_inl, sv, u7L2]
  · simp only [Function.comp_apply, sv, u7L2]
    by_cases h1 : t < i
    · rw [cupπ_lt n i (by omega) t ht h1]
      simp only [Sum.map_inl, capL, Sum.elim_inr, h1, if_true]
      split_ifs <;> (try simp only [Sum.inl.injEq]) <;> omega
    · by_cases h2 : t < i + 2
      · rw [cupπ_mid n i (by omega) t ht ⟨by omega, h2⟩]
        simp only [Sum.map_inr, h1, h2, if_true, if_false, id]
      · rw [cupπ_ge n i (by omega) t ht (by omega)]
        simp only [Sum.map_inl, capL, Sum.elim_inr, h1, h2, if_false]
        split_ifs <;> (try simp only [Sum.inl.injEq]) <;> omega
/-- Labels of `cap i ∘ cup (i+2+k)` (left side of `cup_cap_comp`). -/
private def u7M1 (i k : ℕ) : Bool × ℕ → ℕ
  | (false, p) => if p < i then p else if p < i + 2 then i else if p < i + 2 + k then p else p + 2
  | (true, t) => if t < i then t else if t < i + k then t + 2 else if t < i + k + 2 then i + 2 + k else t + 2
/-- Labels of `cup (i+k) ∘ cap i` (right side of `cup_cap_comp`). -/
private def u7M2 (i k : ℕ) : Bool × ℕ → ℕ ⊕ Unit
  | (false, p) => Sum.inl (if p < i then p else if p < i + 2 then i else p)
  | (true, t) => if t < i + k then Sum.inl (if t < i then t else t + 2) else
      if t < i + k + 2 then Sum.inr () else Sum.inl t
private theorem u7_lab3 (n i k : ℕ) (h : i + k ≤ n) (u : Fin (n + 2) ⊕ Fin (n + 2)) :
    ((fun v => if cupL (n + 2) (i + 2 + k) v = cupL (n + 2) (i + 2 + k) (Sum.inr ⟨i + 1, by omega⟩) then
        cupL (n + 2) (i + 2 + k) (Sum.inr ⟨i, by omega⟩) else cupL (n + 2) (i + 2 + k) v) ∘
      Sum.map id (skip (n + 2) i)) u = u7M1 i k (sv u) := by
  rcases u with ⟨p, hp⟩ | ⟨t, ht⟩
  · simp only [Function.comp_apply, Sum.map_inl, id, cupL, Sum.elim_inl, Sum.elim_inr, sv, u7M1]
    split_ifs <;> omega
  · simp only [Function.comp_apply, Sum.map_inr, cupL, Sum.elim_inr, sv, u7M1, skip]
    by_cases h1 : t < i
    · simp only [h1, if_true]
      split_ifs <;> omega
    · simp only [h1, if_false]
      split_ifs <;> omega
private theorem u7_lab4 (n i k : ℕ) (h : i + k ≤ n) (u : Fin (n + 2) ⊕ Fin (n + 2)) :
    (Sum.map (capL n i) id ∘ cupπ n (i + k) h) u = u7M2 i k (sv u) := by
  rcases u with ⟨p, hp⟩ | ⟨t, ht⟩
  · simp only [Function.comp_apply, cupπ, Sum.map_inl, capL, Sum.elim_inl, sv, u7M2]
  · simp only [Function.comp_apply, sv, u7M2]
    by_cases h1 : t < i + k
    · rw [cupπ_lt n (i + k) h t ht h1]
      simp only [Sum.map_inl, capL, Sum.elim_inr, h1, if_true]
    · by_cases h2 : t < i + k + 2
      · rw [cupπ_mid n (i + k) h t ht ⟨by omega, h2⟩]
        simp only [Sum.map_inr, h1, h2, if_true, if_false, id]
      · rw [cupπ_ge n (i + k) h t ht (by omega)]
        simp only [Sum.map_inl, capL, Sum.elim_inr, h1, h2, if_false]
        split_ifs <;> (try simp only [Sum.inl.injEq]) <;> omega
set_option maxHeartbeats 1600000 in
theorem cap_cup_comp (n i k : ℕ) (h : i + k ≤ n) :
    comp (capP (n + 2) (i + 2 + k)) (cupP (n + 2) i) = comp (cupP n i) (capP n (i + k)) := by
  rw [comp_cap (n + 2) (i + 2 + k) (by omega), show capP n (i + k) = Setoid.ker (capL n (i + k)) from rfl,
    comp_cup_ker n i (by omega)]
  unfold cupP
  rw [ker_sup_pairS, comap_ker, ker_congr (u7_lab1 n i k h), ker_congr (u7_lab2 n i k h)]
  ext u w
  simp only [Setoid.ker_def]
  rcases u with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases w with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    simp only [sv, u7L1, u7L2] <;> split_ifs <;> simp <;> omega
theorem cap_cup_nloops (n i k : ℕ) (h : i + k ≤ n) : nloops (capP (n + 2) (i + 2 + k)) (cupP (n + 2) i) = 0 := by
  refine nloops_cap_of_reach (n + 2) (i + 2 + k) (by omega) _ ⟨Sum.inl ⟨i + k, by omega⟩, ?_⟩
  refine (le_sup_left : cupP (n + 2) i ≤ _) ?_
  simp only [cupP_apply, cupL, Sum.map_inl, id, Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> omega
set_option maxHeartbeats 1600000 in
theorem cup_cap_comp (n i k : ℕ) (h : i + k ≤ n) :
    comp (capP (n + 2) i) (cupP (n + 2) (i + 2 + k)) = comp (cupP n (i + k)) (capP n i) := by
  rw [comp_cap (n + 2) i (by omega), show capP n i = Setoid.ker (capL n i) from rfl,
    comp_cup_ker n (i + k) h]
  unfold cupP
  rw [ker_sup_pairS, comap_ker, ker_congr (u7_lab3 n i k h), ker_congr (u7_lab4 n i k h)]
  ext u w
  simp only [Setoid.ker_def]
  rcases u with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases w with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    simp only [sv, u7M1, u7M2] <;> split_ifs <;> simp <;> omega
theorem cup_cap_nloops (n i k : ℕ) (h : i + k ≤ n) : nloops (capP (n + 2) i) (cupP (n + 2) (i + 2 + k)) = 0 := by
  refine nloops_cap_of_reach (n + 2) i (by omega) _ ⟨Sum.inl ⟨i, by omega⟩, ?_⟩
  refine (le_sup_left : cupP (n + 2) (i + 2 + k) ≤ _) ?_
  simp only [cupP_apply, cupL, Sum.map_inl, id, Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> omega
/-- Labels of `E := cup n ∘ cap n` (through strands `j < n`, bottom cap and top cup at `n, n+1`). -/
private def u8F (n : ℕ) : Fin (n + 2) ⊕ Fin (n + 2) → ℕ ⊕ Unit
  | Sum.inl j => Sum.inl (if (j : ℕ) < n then j else n)
  | Sum.inr j => if (j : ℕ) < n then Sum.inl j else Sum.inr ()

private theorem u8E (n : ℕ) : comp (cupP n n) (capP n n) = Setoid.ker (u8F n) := by
  rw [show capP n n = Setoid.ker (capL n n) from rfl, comp_cup_ker n n le_rfl]
  apply ker_congr
  rintro (⟨j, hj⟩ | ⟨j, hj⟩)
  · simp only [comp_apply, cupπ, Sum.map_inl, capL, Sum.elim_inl, u8F]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · simp only [comp_apply, cupπ, u8F]
    split_ifs <;> simp_all [capL] <;> omega

/-- The collapse of the annulus onto `p ⊔ closer`: `min j n`. -/
private def u8c (n : ℕ) (j : Fin (n + 2)) : Fin (n + 1) := ⟨min (j : ℕ) n, by omega⟩
private def u8π (n : ℕ) : Fin (n + 2) ⊕ Fin (n + 2) → Fin (n + 1) ⊕ Fin (n + 1)
  | Sum.inl j => Sum.inr (u8c n j)
  | Sum.inr j => Sum.inl (u8c n j)
private def u8σ (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 2) ⊕ Fin (n + 2)
  | Sum.inl j => Sum.inr (Fin.castSucc j)
  | Sum.inr j => Sum.inl (Fin.castSucc j)
/-- The value of a point, collapsed. -/
private def u8v (n : ℕ) : Fin (n + 2) ⊕ Fin (n + 2) → ℕ
  | Sum.inl j => j
  | Sum.inr j => j
private def u8m (n : ℕ) : Fin (n + 2) ⊕ Fin (n + 2) → ℕ
  | Sum.inl j => min (j : ℕ) n
  | Sum.inr j => min (j : ℕ) n

private theorem u8πσ (n : ℕ) (v : Fin (n + 1) ⊕ Fin (n + 1)) : u8π n (u8σ n v) = v := by
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [u8π, u8σ, u8c] <;> congr 1 <;> ext <;> simp <;> omega

private theorem u8π_surj (n : ℕ) : Surjective (u8π n) := fun v => ⟨u8σ n v, u8πσ n v⟩

private theorem u8cl (n : ℕ) (u w : Fin (n + 2) ⊕ Fin (n + 2)) (h : u8m n u = u8m n w) :
    closer (Fin (n + 1)) (u8π n u) (u8π n w) := by
  show Sum.elim id id _ = Sum.elim id id _
  rcases u with u | u <;> rcases w with w | w <;> exact Fin.ext h

private theorem u8F_m (n : ℕ) (u w : Fin (n + 2) ⊕ Fin (n + 2)) (h : u8F n u = u8F n w) :
    u8m n u = u8m n w := by
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    simp only [u8F, u8m] at h ⊢ <;> split_ifs at h <;> simp_all <;> omega

private theorem u8wr (n : ℕ) (u : Fin (n + 2) ⊕ Fin (n + 2)) :
    wrπ (n + 1) (n + 1) (Sum.swap u) =
      if u8v n u < n + 1 then Sum.inl (u8π n u)
      else Sum.inr () := by
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [Sum.swap_inl, Sum.swap_inr, wrπ, u8v] <;>
    split_ifs <;> first | rfl | (simp only [u8π, u8c]; congr 2; ext; (try dsimp only); omega)

private theorem u8wrσ (n : ℕ) (v : Fin (n + 1) ⊕ Fin (n + 1)) :
    wrπ (n + 1) (n + 1) (Sum.swap (u8σ n v)) = Sum.inl v := by
  rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [u8σ, wrπ, hj]

private theorem u8key (n : ℕ) (p : Part (Fin (n + 1)) (Fin (n + 1))) :
    annulus (wrP p) (comp (cupP n n) (capP n n)) = (p ⊔ closer (Fin (n + 1))).comap (u8π n) := by
  set A := annulus (wrP p) (comp (cupP n n) (capP n n))
  set R := p ⊔ closer (Fin (n + 1))
  have hE : ∀ u w, u8F n u = u8F n w → A u w := fun u w h =>
    (le_sup_left : comp (cupP n n) (capP n n) ≤ A) (by rw [u8E]; exact h)
  have hX : ∀ u w, addPt p (wrπ (n + 1) (n + 1) (Sum.swap u)) (wrπ (n + 1) (n + 1) (Sum.swap w)) → A u w :=
    fun u w h => (le_sup_right : (wrP p).comap Sum.swap ≤ A) h
  apply le_antisymm
  · refine sup_le (fun u w h => ?_) (fun u w h => ?_)
    · rw [u8E] at h
      exact (le_sup_right : closer _ ≤ R) (u8cl n u w (u8F_m n u w h))
    · have h' : addPt p (wrπ (n + 1) (n + 1) (Sum.swap u)) (wrπ (n + 1) (n + 1) (Sum.swap w)) := h
      rw [u8wr n u, u8wr n w] at h'
      show R (u8π n u) (u8π n w)
      split_ifs at h' with h1 h2 h2
      · exact (le_sup_left : p ≤ R) ((addPt_inl_inl _ _ _).1 h')
      · exact absurd h' (addPt_inl_inr _ _ _)
      · exact absurd h' (addPt_inr_inl _ _ _)
      · refine (le_sup_right : closer _ ≤ R) (u8cl n u w ?_)
        rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases w with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
          simp only [u8m, u8v] at h1 h2 ⊢ <;> omega
  · have back : ∀ v, A v (u8σ n (u8π n v)) := by
      intro v
      apply hE
      rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [u8π, u8σ, u8c, u8F, Fin.val_castSucc] <;>
        split_ifs <;> first | rfl | omega | (congr 1; omega)
    have ba : ∀ j : Fin (n + 1), A (Sum.inr (Fin.castSucc j)) (Sum.inl (Fin.castSucc j)) := by
      rintro ⟨j, hj⟩
      by_cases hjn : j < n
      · apply hE; simp [u8F, hjn]
      · have hjn' : j = n := by omega
        subst hjn'
        have e1 : A (Sum.inr (Fin.castSucc ⟨j, hj⟩)) (Sum.inr (Fin.last (j + 1))) := by
          apply hE; simp [u8F]
        have e2 : A (Sum.inr (Fin.last (j + 1))) (Sum.inl (Fin.last (j + 1))) := by
          apply hX; simp [wrπ]
        have e3 : A (Sum.inl (Fin.last (j + 1))) (Sum.inl (Fin.castSucc ⟨j, hj⟩)) := by
          apply hE; simp [u8F]
        exact A.trans' (A.trans' e1 e2) e3
    have emb : R ≤ A.comap (u8σ n) := by
      refine sup_le (fun u w h => ?_) (fun u w h => ?_)
      · show A _ _
        apply hX
        rw [u8wrσ, u8wrσ]
        exact (addPt_inl_inl _ _ _).2 h
      · have h' : Sum.elim id id u = Sum.elim id id w := h
        show A _ _
        rcases u with j | j <;> rcases w with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h' <;>
          subst h'
        · exact A.refl' _
        · exact ba j
        · exact A.symm' (ba j)
        · exact A.refl' _
    intro u w h
    exact A.trans' (A.trans' (back u) (emb h)) (A.symm' (back w))

/-- The partition-level `tr_wr_e`: closing the added strand through the last cap–cup. -/
theorem tr_wr_e_count (n : ℕ) (p : Part (Fin (n + 1)) (Fin (n + 1))) :
    nloops (wrP p) (comp (cupP n n) (capP n n)) + ncl (comp (wrP p) (comp (cupP n n) (capP n n))) = ncl p := by
  rw [nloops_add_ncl, u8key, card_comap_surj _ (u8π_surj n)]
  rfl
theorem ncl_idP_zero : ncl (idP 0) = 0 := by
  rw [ncl]
  exact Nat.card_of_isEmpty
end relations

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.Match.cup_cup_comp
#print axioms JonesRec.TLC.Match.loop_comp
#print axioms JonesRec.TLC.Match.loop_nloops
#print axioms JonesRec.TLC.Match.zag_comp
#print axioms JonesRec.TLC.Match.cap_cap_comp
#print axioms JonesRec.TLC.Match.cap_cup_comp
#print axioms JonesRec.TLC.Match.cup_cap_comp
#print axioms JonesRec.TLC.Match.tr_wr_e_count
#print axioms JonesRec.TLC.Match.ncl_idP_zero
