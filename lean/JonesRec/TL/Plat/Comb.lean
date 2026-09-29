import JonesRec.TL.Plat.RecoupleG

/-!
# The comb basis on any number of cables: letters and cups act as the plat engine says

The plat engine (`Engine/Plat/Algorithm.lean`) keeps a vector on the admissible label paths of `L` cables of colour
`n`.  This file reads such a vector as a morphism and proves that a cabled letter and a projected cabled cup act on
it exactly as the engine's `letterStep` and `cupVec` recursion do.

* **Combs.**  `tgtN n k` is `k` cables of `n` strands, left-nested so that `tgtN n (k + 1) = tgtN n k + n` by `rfl`
  (`tgtN_eq`: it is `k n`).  `combT n c k z : z → tgtN n k` is the left comb with labels `c 0 = 0`, `c 1`, …,
  `c (k − 1)` and root `z` (`c m` the fusion of the first `m` cables; the Python's `c_j` is `c (j + 1)`).  Two
  levels of a comb are a y-tree on the comb below (`combT_two`).
* **A letter on a comb.**  A generated map on the left commutes with the crossing of the two cables on its right
  (`wrnn_Xab`, by induction through `wrnn_e`, `wrnn_X`, `wrnn_sOver`), so the crossing of cables `k + 1, k + 2`
  acts on a comb of any length through `genBlock (c k) n (c (k + 2))` on the label `c (k + 1)` alone
  (`cross_combT`, from `RecoupleG.crossX_vY`).
* **A cup on a comb.**  A cup placed right of a generated map commutes with it (`cup_end_gen`, `cup_wrn_gen`,
  `cupsG_gen`: the planar interchange law, by word induction from the `cup_cup` / `cup_cap` axioms).  `cupE n P` is
  the bare `n`-cabled cup at the right end of `P` strands and `cupRP n P` the projected one; both commute with a
  generated map on their left (`cupE_exch`, `cupRP_exch`), and `cupRP` is the top of the channel-`0` e-tree
  (`vE_zero_eq`: `vE x n x 0 = cupRP n x ∘ f_x`, via `shiftL_Vg_zero`).  `insP n m j` is the projected cabled cup
  after cable `m` with `j` cables to its right; on a comb it gives `∑_y cupAmp(c m, y)` times the comb with the
  labels `y, c m` inserted after index `m` (`insP_combT`) — the engine's `cup_amplitudes` step.
* **States.**  `st n L V = ∑_{p ∈ paths n L} V p • combT n (lab p) L 0` reads a function on paths as a morphism.
  **`insP_st`**: inserting a projected cabled cup after cable `m` maps the state of `V` to the state of the engine's
  next cup vector (reindexing by the bijection `(p, y) ↦ insPath m y p` onto the paths with `c (m + 2) = c m`,
  inverse `p' ↦ (delPath m p', c (m + 1))`).  **`crossK_st`**: the cabled letter `crossK A n L l` (cables
  `|l|, |l| + 1`) maps the state of `V` to the state of `letterStep A n (paths n L) V l` (reindexing by the
  involution `(p, y') ↦ (p.set j y', c j)` of the pairs (path, admissible new label)).  **`cableK_st`**: the cabled
  word `cableK` (first letter applied first) maps the state of `V` to that of `w.foldl letterStep V`.

Genericity is always a bound `Δ_k ≠ 0` for `k` up to the number of strands (`insP_st`, `crossK_st`: `k ≤ L n`).
The paths, their label bookkeeping (`lab_set`, `lab_insPath`, `lab_delPath`, `AP.*`) and the engine's functions are
`Engine/Plat/Algorithm.lean`; the trees, `shiftL`, `fsh` and the cup and cap axioms are the project's TL library.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open Engine.Plat

/-! ### The comb basis on `k` cables and a letter acting on it -/

section Comb

/-- `k` cables of `n` strands: `k n` strands, left-nested so that `tgtN n (k + 1) = tgtN n k + n` by `rfl`. -/
def tgtN (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => tgtN n k + n

/-- **The left comb** on `k` cables with labels `c 0 = 0` (vacuum), `c 1` (= `n`), …, `c (k-1)` below the root and
root `z`: `c m` is the fusion of the first `m` cables. The labels enter only through `c m`, `m < k`, and the root is
an explicit argument, so relabelling never changes the type. (`skein/modjones.py`'s `c_j` is `c (j + 1)` here.) -/
noncomputable def combT (n : ℕ) (c : ℕ → ℕ) : (k : ℕ) → (z : ℕ) → T.Hom z (tgtN n k)
  | 0, z => T.Vg 0 0 z
  | k + 1, z => T.comp (T.wrn n (combT n c k (c k))) (T.Vg (c k) n z)

theorem combT_congr (n : ℕ) {c c' : ℕ → ℕ} : ∀ k, (∀ m < k, c m = c' m) → ∀ z, T.combT n c k z = T.combT n c' k z
  | 0, _, _ => rfl
  | k + 1, h, z => by
    show T.comp (T.wrn n (T.combT n c k (c k))) (T.Vg (c k) n z) =
      T.comp (T.wrn n (T.combT n c' k (c' k))) (T.Vg (c' k) n z)
    rw [h k (by omega), combT_congr n k (fun m hm => h m (by omega))]

theorem combT_mem_gen (n : ℕ) (c : ℕ → ℕ) : ∀ k z, T.combT n c k z ∈ T.Gen z (tgtN n k)
  | 0, _ => T.VgM_mem_gen _ _ _ _
  | k + 1, _ => T.gen_comp (T.wrn_mem_gen (combT_mem_gen n c k (c k)) n) (T.VgM_mem_gen _ _ _ _)

/-- Two levels of the comb are a y-tree on top of the comb below. -/
theorem combT_two (n : ℕ) (c : ℕ → ℕ) (k z : ℕ) :
    T.combT n c (k + 2) z = T.comp (T.wrn n (T.wrn n (T.combT n c k (c k)))) (T.vY (c k) n z (c (k + 1))) := by
  show T.comp (T.wrn n (T.comp (T.wrn n (T.combT n c k (c k))) (T.Vg (c k) n (c (k + 1))))) (T.Vg (c (k + 1)) n z) = _
  rw [T.wrn_comp, T.comp_assoc]
  rfl

/-! #### Interchange: a generated map on the left commutes with the crossing of the two cables to its right -/

theorem wrnn_e {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) (n : ℕ) :
    ∀ j i, 1 ≤ i → i < n + j →
      T.comp (T.wrn j (T.wrn n u)) (T.e (a + n + j) (a + i)) = T.comp (T.e (b + n + j) (b + i)) (T.wrn j (T.wrn n u)) := by
  intro j
  induction j with
  | zero => intro i h1 h2; exact T.wrn_e_gen hu n i h1 h2
  | succ j ih =>
    intro i h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < n + j + 1 by omega) with h | h
    · show T.comp (T.wr (T.wrn j (T.wrn n u))) (T.e (a + n + j + 1) (a + i)) =
        T.comp (T.e (b + n + j + 1) (b + i)) (T.wr (T.wrn j (T.wrn n u)))
      rw [← T.wr_e _ _ (by omega), ← T.wr_e _ _ (by omega), ← T.wr_comp, ← T.wr_comp, ih i h1 h]
    · subst h
      cases j with
      | succ j' =>
        have := T.wr2_e_gen (T.wrn_mem_gen (T.wrn_mem_gen hu n) j')
        rw [show a + (n + (j' + 1)) = a + n + j' + 1 by omega, show b + (n + (j' + 1)) = b + n + j' + 1 by omega]
        exact this
      | zero =>
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have := T.wr2_e_gen (T.wrn_mem_gen hu n')
        exact this

theorem wrnn_X {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) (n : ℕ) (B : K) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i < n + n) :
    T.comp (T.wrn n (T.wrn n u)) (T.X B (a + n + n) (a + i)) = T.comp (T.X B (b + n + n) (b + i)) (T.wrn n (T.wrn n u)) := by
  have he := T.wrnn_e hu n n i h1 h2
  simp only [X, T.comp_add_right, T.comp_add_left, T.comp_smul_right, T.comp_smul_left, he]
  rw [show (1 : T.End (a + n + n)) = T.id _ from rfl, show (1 : T.End (b + n + n)) = T.id _ from rfl,
    T.comp_id, T.id_comp]

theorem wrnn_sOver {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) (n : ℕ) (B : K) (k : ℕ) :
    ∀ b', k + b' < n + n →
      T.comp (T.wrn n (T.wrn n u)) (T.sOver B (a + n + n) (a + k) b') =
        T.comp (T.sOver B (b + n + n) (b + k) b') (T.wrn n (T.wrn n u)) := by
  intro b'
  induction b' with
  | zero => intro _; show T.comp _ (T.id _) = T.comp (T.id _) _; rw [T.comp_id, T.id_comp]
  | succ b' ih =>
    intro h
    have hX := T.wrnn_X hu n B (k + b' + 1) (by omega) (by omega)
    rw [show a + (k + b' + 1) = a + k + b' + 1 by omega, show b + (k + b' + 1) = b + k + b' + 1 by omega] at hX
    show T.comp _ (T.comp (T.X B _ (a + k + b' + 1)) (T.sOver B _ (a + k) b')) =
      T.comp (T.comp (T.X B _ (b + k + b' + 1)) (T.sOver B _ (b + k) b')) _
    rw [← T.comp_assoc, hX, T.comp_assoc, ih (by omega), T.comp_assoc]

/-- **Interchange**: `u ⊗ id_{2n}` commutes with the crossing of the two `n`-cables on its right. -/
theorem wrnn_Xab {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) (n : ℕ) (B : K) :
    ∀ a', a' ≤ n →
      T.comp (T.wrn n (T.wrn n u)) (T.Xab B (a + n + n) a a' n) =
        T.comp (T.Xab B (b + n + n) b a' n) (T.wrn n (T.wrn n u)) := by
  intro a'
  induction a' with
  | zero => intro _; show T.comp _ (T.id _) = T.comp (T.id _) _; rw [T.comp_id, T.id_comp]
  | succ a' ih =>
    intro h
    show T.comp _ (T.comp (T.Xab B _ a a' n) (T.sOver B _ (a + a') n)) =
      T.comp (T.comp (T.Xab B _ b a' n) (T.sOver B _ (b + a') n)) _
    rw [← T.comp_assoc, ih (by omega), T.comp_assoc, T.wrnn_sOver hu n B a' n (by omega), T.comp_assoc]

/-- **A letter on the comb, locally**: the crossing of cables `k+1, k+2` acts on the comb with `k + 2` cables
through `genBlock (c k) n z` on the label `c (k+1)` and nothing else. -/
theorem cross_combT_local (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : HδB T A) (n : ℕ) (c : ℕ → ℕ) (k z : ℕ)
    (hΔ : ∀ m ≤ c k + n + n + z, JW.Δ T.δ m ≠ 0) (pos : Bool) (i : Fin (chY (c k) n z).length)
    (hc : c (k + 1) = (chY (c k) n z).get i) :
    T.comp (T.Xab (if pos then A else A⁻¹) (tgtN n (k + 2)) (tgtN n k) n n) (T.combT n c (k + 2) z) =
      ∑ i', genBlock A (c k) n z pos i i' •
        T.combT n (Function.update c (k + 1) ((chY (c k) n z).get i')) (k + 2) z := by
  have hW := T.wrnn_Xab (T.combT_mem_gen n c k (c k)) n (if pos then A else A⁻¹) n le_rfl
  show T.comp (T.Xab (if pos then A else A⁻¹) (tgtN n k + n + n) (tgtN n k) n n) (T.combT n c (k + 2) z) = _
  rw [T.combT_two, ← T.comp_assoc, ← hW, T.comp_assoc, hc]
  erw [T.crossX_vY D hδ0 A hA h4 hδA (c k) n z hΔ pos i]
  have hlin := map_sum (T.compL (T.wrn n (T.wrn n (T.combT n c k (c k)))))
    (fun i' => genBlock A (c k) n z pos i i' • T.vY (c k) n z ((chY (c k) n z).get i')) Finset.univ
  simp only [compL, LinearMap.coe_mk, AddHom.coe_mk] at hlin
  rw [hlin]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [T.comp_smul_right, T.combT_two]
  have hk : Function.update c (k + 1) ((chY (c k) n z).get i') k = c k := Function.update_of_ne (by omega) _ _
  rw [T.combT_congr n k (c' := Function.update c (k + 1) ((chY (c k) n z).get i'))
    (fun m hm => (Function.update_of_ne (by omega) _ _).symm), hk, Function.update_self]
  rfl

theorem tgtN_eq (n : ℕ) : ∀ k, tgtN n k = k * n
  | 0 => by simp [tgtN]
  | k + 1 => by rw [tgtN, tgtN_eq n k, Nat.succ_mul]

/-- **A letter on the comb of any number of cables**: the crossing of cables `k+1, k+2` acts on the comb with
`K ≥ k + 2` cables (root `z`) through `genBlock (c k) n (c (k+2))` on the label `c (k+1)` alone — the engine's
`plat_closure_general` step for letter `k + 1`. (At `K = k + 2` the block's right label is the root.) -/
theorem cross_combT (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : HδB T A) (n : ℕ) (c : ℕ → ℕ) (k : ℕ)
    (hΔ : ∀ m ≤ c k + n + n + c (k + 2), JW.Δ T.δ m ≠ 0) (pos : Bool) (i : Fin (chY (c k) n (c (k + 2))).length)
    (hc : c (k + 1) = (chY (c k) n (c (k + 2))).get i) :
    ∀ K, k + 2 ≤ K → ∀ z, (K = k + 2 → z = c (k + 2)) →
      T.comp (T.Xab (if pos then A else A⁻¹) (tgtN n K) (tgtN n k) n n) (T.combT n c K z) =
        ∑ i', genBlock A (c k) n (c (k + 2)) pos i i' •
          T.combT n (Function.update c (k + 1) ((chY (c k) n (c (k + 2))).get i')) K z := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro z hz
    rw [hz rfl]
    exact T.cross_combT_local D hδ0 A hA h4 hδA n c k (c (k + 2)) hΔ pos i hc
  | succ K hK ih =>
    intro z _
    have hle : tgtN n k + n + n ≤ tgtN n K := by
      rw [tgtN_eq, tgtN_eq]; nlinarith
    have hX : T.Xab (if pos then A else A⁻¹) (tgtN n (K + 1)) (tgtN n k) n n =
        T.wrn n (T.Xab (if pos then A else A⁻¹) (tgtN n K) (tgtN n k) n n) :=
      (T.wrn_Xab _ _ _ _ n hle).symm
    rw [hX]
    show T.comp (T.wrn n (T.Xab _ (tgtN n K) (tgtN n k) n n))
      (T.comp (T.wrn n (T.combT n c K (c K))) (T.Vg (c K) n z)) = _
    rw [← T.comp_assoc, ← T.wrn_comp, ih (c K) (fun h => by rw [h])]
    have hlin := map_sum (T.wrnL (a := c K) (b := tgtN n K) n)
      (fun i' => genBlock A (c k) n (c (k + 2)) pos i i' •
        T.combT n (Function.update c (k + 1) ((chY (c k) n (c (k + 2))).get i')) K (c K)) Finset.univ
    have hlin' := map_sum (T.compR (T.Vg (c K) n z))
      (fun i' => genBlock A (c k) n (c (k + 2)) pos i i' •
        T.wrn n (T.combT n (Function.update c (k + 1) ((chY (c k) n (c (k + 2))).get i')) K (c K))) Finset.univ
    simp only [wrnL, compR, LinearMap.coe_mk, AddHom.coe_mk] at hlin hlin'
    rw [hlin]
    simp only [T.wrn_smul] at hlin' ⊢
    rw [hlin']
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [T.comp_smul_left]
    have hK' : Function.update c (k + 1) ((chY (c k) n (c (k + 2))).get i') K = c K :=
      Function.update_of_ne (by omega) _ _
    congr 1
    show _ = T.comp (T.wrn n (T.combT n _ K (Function.update c (k + 1) _ K))) (T.Vg (Function.update c (k + 1) _ K) n z)
    rw [hK']

end Comb

/-! ### Exchange: a cup to the right of a generated map -/

theorem cup_end_word {a b : ℕ} {u : T.Hom a b} (hu : T.Word a b u) :
    T.comp (T.cup b b) u = T.comp (T.wr (T.wr u)) (T.cup a a) := by
  induction hu with
  | id => rw [T.wr_id, T.wr_id, T.comp_id, T.id_comp]
  | @cup m i hi x hx ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    have h := T.cup_cup (i + k) i k le_rfl
    rw [show i + 2 + k = i + k + 2 by omega] at h
    rw [T.wr_comp, T.wr_comp, T.wr_cup _ _ hi, T.wr_cup _ _ (by omega), ← T.comp_assoc, h, T.comp_assoc, ih,
      T.comp_assoc]
  | @cap m i hi x hx ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    have h := T.cup_cap (i + k) i k le_rfl
    rw [show i + 2 + k = i + k + 2 by omega] at h
    rw [T.wr_comp, T.wr_comp, T.wr_cap _ _ hi, T.wr_cap _ _ (by omega), ← T.comp_assoc, ← h, T.comp_assoc, ih,
      T.comp_assoc]

theorem cup_end_gen {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    T.comp (T.cup b b) u = T.comp (T.wr (T.wr u)) (T.cup a a) := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact T.cup_end_word hx
  | zero => rw [T.wr_zero, T.wr_zero, T.zero_comp, T.comp_zero]
  | add x y _ _ hx hy => rw [T.wr_add, T.wr_add, T.comp_add_left, T.comp_add_right, hx, hy]
  | smul c x _ hx => rw [T.wr_smul, T.wr_smul, T.comp_smul_left, T.comp_smul_right, hx]

theorem cup_wrn_gen {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    ∀ j i, i ≤ j → T.comp (T.cup (b + j) (b + i)) (T.wrn j u) = T.comp (T.wrn (j + 2) u) (T.cup (a + j) (a + i)) := by
  intro j
  induction j with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact T.cup_end_gen hu
  | succ j ih =>
    intro i hi
    rcases Nat.lt_or_ge j i with h | h
    · obtain rfl : i = j + 1 := by omega
      exact T.cup_end_gen (T.wrn_mem_gen hu (j + 1))
    · show T.comp (T.cup (b + j + 1) (b + i)) (T.wr (T.wrn j u)) =
        T.comp (T.wr (T.wrn (j + 2) u)) (T.cup (a + j + 1) (a + i))
      rw [← T.wr_cup _ _ (by omega), ← T.wr_comp, ih i h, T.wr_comp, T.wr_cup _ _ (by omega)]

theorem cupsG_gen {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    ∀ m, T.comp (T.cupsG b b m) u = T.comp (T.wrn (2 * m) u) (T.cupsG a a m)
  | 0 => by show T.comp (T.id b) u = T.comp u (T.id a); rw [T.id_comp, T.comp_id]
  | m + 1 => by
    show T.comp (T.comp (T.cup (b + 2 * m) (b + m)) (T.cupsG b b m)) u =
      T.comp (T.wrn (2 * m + 2) u) (T.comp (T.cup (a + 2 * m) (a + m)) (T.cupsG a a m))
    rw [T.comp_assoc, cupsG_gen hu m, ← T.comp_assoc, T.cup_wrn_gen hu (2 * m) m (by omega), T.comp_assoc]

theorem cupsG_mem_gen (C q : ℕ) (hq : q ≤ C) : ∀ m, T.cupsG C q m ∈ T.Gen C (C + 2 * m)
  | 0 => T.id_mem_gen _
  | m + 1 => T.gen_comp (T.cup_mem_gen _ _ (by omega)) (cupsG_mem_gen C q hq m)

theorem eqH_wrn {a b j j' : ℕ} (h : j = j') (u : T.Hom a b) :
    T.comp (T.eqH (by omega : b + j = b + j')) (T.wrn j u) = T.comp (T.wrn j' u) (T.eqH (by omega : a + j = a + j')) := by
  subst h; rw [eqH_self, eqH_self, T.id_comp, T.comp_id]

theorem eqH_wrn_add {a b : ℕ} (u : T.Hom a b) (j : ℕ) : ∀ k,
    T.comp (T.eqH (by omega : b + (j + k) = b + j + k)) (T.wrn (j + k) u) =
      T.comp (T.wrn k (T.wrn j u)) (T.eqH (by omega : a + (j + k) = a + j + k))
  | 0 => by rw [eqH_eq_id, eqH_eq_id, T.id_comp, T.comp_id]; rfl
  | k + 1 => by
    show T.comp (T.eqH _) (T.wr (T.wrn (j + k) u)) = T.comp (T.wr (T.wrn k (T.wrn j u))) (T.eqH _)
    have h := eqH_wrn_add u j k
    have e1 : T.eqH (by omega : b + (j + (k + 1)) = b + j + (k + 1)) = T.wr (T.eqH (by omega : b + (j + k) = b + j + k)) :=
      (T.wr_eqH _).symm
    have e2 : T.eqH (by omega : a + (j + (k + 1)) = a + j + (k + 1)) = T.wr (T.eqH (by omega : a + (j + k) = a + j + k)) :=
      (T.wr_eqH _).symm
    rw [e1, e2, ← T.wr_comp, h, T.wr_comp]

/-! ### The cabled cup at the right end, bare and projected -/

/-- The bare `n`-cabled cup at the right end of `P` strands. -/
noncomputable def cupE (n P : ℕ) : T.Hom P (P + n + n) :=
  T.comp (T.eqH (by omega : P + 2 * n = P + n + n)) (T.cupsG P P n)

/-- `f_n ⊗ f_n` on the two cables after `P` strands. -/
noncomputable def Pnew (n P : ℕ) : T.End (P + n + n) := T.fsh (P + n + n) P n * T.fsh (P + n + n) (P + n) n

/-- The projected cabled cup at the right end. -/
noncomputable def cupRP (n P : ℕ) : T.Hom P (P + n + n) := T.comp (T.Pnew n P) (T.cupE n P)

theorem fsh_mem_gen (N k m : ℕ) (h : k + m ≤ N) : T.fsh N k m ∈ T.Gen N N :=
  T.A_le_gen N (T.fsh_mem_A N k m h)

theorem cupE_mem_gen (n P : ℕ) : T.cupE n P ∈ T.Gen P (P + n + n) :=
  T.gen_comp (T.eqH_mem_gen _) (T.cupsG_mem_gen P P le_rfl n)

theorem cupE_exch (n : ℕ) {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    T.comp (T.cupE n b) u = T.comp (T.wrn n (T.wrn n u)) (T.cupE n a) := by
  unfold cupE
  rw [T.comp_assoc, T.cupsG_gen hu n, ← T.comp_assoc, ← T.comp_assoc]
  congr 1
  have h1 := T.eqH_wrn (a := a) (b := b) (two_mul n) u
  have h2 := T.eqH_wrn_add u n n
  calc T.comp (T.eqH (by omega : b + 2 * n = b + n + n)) (T.wrn (2 * n) u)
      = T.comp (T.eqH (by omega : b + (n + n) = b + n + n))
          (T.comp (T.eqH (by omega : b + 2 * n = b + (n + n))) (T.wrn (2 * n) u)) := by
        rw [← T.comp_assoc, T.eqH_comp_eqH]
    _ = T.comp (T.wrn n (T.wrn n u)) (T.eqH (by omega : a + 2 * n = a + n + n)) := by
        rw [h1, ← T.comp_assoc, h2, T.comp_assoc, T.eqH_comp_eqH]

theorem Pnew_exch (n : ℕ) {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    T.comp (T.Pnew n b) (T.wrn n (T.wrn n u)) = T.comp (T.wrn n (T.wrn n u)) (T.Pnew n a) := by
  unfold Pnew
  rw [T.mul_def, T.mul_def, T.comp_assoc, ← T.wrn_fsh n (T.wrn_mem_gen hu n), ← T.comp_assoc, ← T.comp_assoc]
  congr 1
  rw [← T.wrn_fsh' (b + n) b n n le_rfl, ← T.wrn_fsh' (a + n) a n n le_rfl, ← T.wrn_comp, ← T.wrn_comp,
    T.wrn_fsh n hu]

theorem cupRP_exch (n : ℕ) {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    T.comp (T.cupRP n b) u = T.comp (T.wrn n (T.wrn n u)) (T.cupRP n a) := by
  unfold cupRP
  rw [T.comp_assoc, T.cupE_exch n hu, ← T.comp_assoc, T.Pnew_exch n hu, T.comp_assoc]

/-! ### `cupRP` is the top of the channel-`0` e-tree -/

theorem Vg_self_zero (x : ℕ) (hΔ : ∀ k < x, JW.Δ T.δ k ≠ 0) : T.Vg x 0 x = T.f x x := by
  show T.VgM (x + 0) x 0 x = T.f x x
  rw [T.VgM_of_adm 0 0 x (by omega : 0 + x = x) (by omega : 0 + x + 2 * 0 = x + 0) (by omega) (by omega)]
  exact T.castV_zero 0 x _ _ hΔ

theorem shiftL_Vg_zero (hδ : T.δ ≠ 0) (x n : ℕ) :
    T.comp (T.eqH (Nat.add_assoc x n n).symm) ((T.shiftL x hδ).Vg n n 0) = T.cupRP n x := by
  show T.comp (T.eqH _) ((T.shiftL x hδ).VgM (n + n) n n 0) = _
  rw [(T.shiftL x hδ).VgM_of_adm n 0 0 (by omega : 0 + 0 = 0) (by omega : 0 + 0 + 2 * n = n + n) (by omega)
      (by omega), (T.shiftL x hδ).castV_PV _ _ (by omega : n = 0 + n) (by omega : n = 0 + n),
    T.shiftL_PV hδ x 0 0 n n n 0 le_rfl (by omega), T.shiftL_eqH', T.shiftL_comp]
  have hf0 : T.fsh (x + 0) x 0 = T.id (x + 0) := JW.f_zero _
  rw [hf0, T.comp_id]
  unfold cupRP Pnew cupE
  simp only [T.comp_assoc, T.eqH_comp_eqH_assoc, T.mul_def]
  rw [← T.comp_assoc (T.eqH _) (T.fsh _ x n), T.eqH_fsh, T.comp_assoc, ← T.comp_assoc (T.eqH _) (T.fsh _ (x + n) n),
    T.eqH_fsh, T.comp_assoc]
  rfl

theorem vE_zero_eq (hδ : T.δ ≠ 0) (x n : ℕ) (hΔ : ∀ k < x, JW.Δ T.δ k ≠ 0) :
    T.vE hδ x n x 0 = T.comp (T.cupRP n x) (T.f x x) := by
  rw [← T.shiftL_Vg_zero hδ x n, ← T.Vg_self_zero x hΔ]
  unfold vE
  rw [T.comp_assoc]

/-! ### Inserting a projected cabled cup into the comb -/

/-- The projected cabled cup after cable `m`, with `j` cables to its right. -/
noncomputable def insP (n m : ℕ) : (j : ℕ) → T.Hom (tgtN n (m + j)) (tgtN n (m + j + 2))
  | 0 => T.cupRP n (tgtN n m)
  | j + 1 => T.wrn n (insP n m j)

theorem combT_f (n : ℕ) (c : ℕ → ℕ) (k z : ℕ) (hΔ : ∀ i < z, JW.Δ T.δ i ≠ 0) :
    T.comp (T.combT n c k z) (T.f z z) = T.combT n c k z := by
  cases k with
  | zero => exact T.VgM_f hΔ
  | succ k =>
    show T.comp (T.comp (T.wrn n (T.combT n c k (c k))) (T.Vg (c k) n z)) (T.f z z) = _
    rw [T.comp_assoc, T.VgM_f hΔ]; rfl

theorem insF_shift (m y : ℕ) (c : ℕ → ℕ) (j : ℕ) : insF m y c (m + j + 2) = c (m + j) := by
  rcases j with _ | j
  · exact insF_two m y c
  · rw [insF_gt (by omega)]; congr 1

/-- **A cabled cup inserted into the comb**: after cable `m` of a comb on `m + j` cables (root `z`, which is
`c m` when `j = 0`), the projected cabled cup gives `∑_y A(c m, y)` times the comb with the labels `y, c m`
inserted after index `m` — the engine's `cup_amplitudes` step, with `A = cupAmp`. -/
theorem insP_combT (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n m : ℕ) (c : ℕ → ℕ) (hΔ : ∀ k ≤ c m + n + n + c m, JW.Δ T.δ k ≠ 0) :
    ∀ j z, (j = 0 → z = c m) →
      T.comp (T.insP n m j) (T.combT n c (m + j) z) =
        ∑ y ∈ (chY (c m) n (c m)).toFinset, cupAmp A n (c m) y • T.combT n (insF m y c) (m + j + 2) z := by
  intro j
  induction j with
  | zero =>
    intro z hz
    obtain rfl := hz rfl
    show T.comp (T.cupRP n (tgtN n m)) (T.combT n c m (c m)) = _
    have hf := T.combT_f n c m (c m) (fun i hi => hΔ i (by omega))
    rw [← hf, ← T.comp_assoc, T.cupRP_exch n (T.combT_mem_gen n c m (c m)), T.comp_assoc,
      ← T.vE_zero_eq hδ0 (c m) n (fun i hi => hΔ i (by omega)), T.cup_vE0_lab D hδ0 A hA h4 hδA (c m) n hΔ]
    have hlin := map_sum (T.compL (T.wrn n (T.wrn n (T.combT n c m (c m)))))
      (fun y => cupAmp A n (c m) y • T.vY (c m) n (c m) y) (chY (c m) n (c m)).toFinset
    simp only [compL, LinearMap.coe_mk, AddHom.coe_mk] at hlin
    rw [hlin]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [T.comp_smul_right]
    congr 1
    show _ = T.combT n (insF m y c) (m + 2) (c m)
    rw [T.combT_two, insF_le le_rfl, insF_one,
      T.combT_congr n m (c := insF m y c) (c' := c) (fun i hi => insF_le (by omega))]
  | succ j ih =>
    intro z _
    show T.comp (T.wrn n (T.insP n m j)) (T.comp (T.wrn n (T.combT n c (m + j) (c (m + j)))) (T.Vg (c (m + j)) n z)) = _
    rw [← T.comp_assoc, ← T.wrn_comp, ih (c (m + j)) (fun h => by subst h; rfl)]
    have hlin := map_sum (T.wrnL (a := c (m + j)) (b := tgtN n (m + j + 2)) n)
      (fun y => cupAmp A n (c m) y • T.combT n (insF m y c) (m + j + 2) (c (m + j))) (chY (c m) n (c m)).toFinset
    have hlin' := map_sum (T.compR (T.Vg (c (m + j)) n z))
      (fun y => cupAmp A n (c m) y • T.wrn n (T.combT n (insF m y c) (m + j + 2) (c (m + j))))
      (chY (c m) n (c m)).toFinset
    simp only [wrnL, compR, LinearMap.coe_mk, AddHom.coe_mk] at hlin hlin'
    rw [hlin]
    simp only [T.wrn_smul] at hlin' ⊢
    rw [hlin']
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [T.comp_smul_left]
    congr 1
    show _ = T.comp (T.wrn n (T.combT n (insF m y c) (m + j + 2) (insF m y c (m + j + 2))))
      (T.Vg (insF m y c (m + j + 2)) n z)
    rw [insF_shift]

theorem comp_fsum {ι : Type*} {a b c : ℕ} (X : T.Hom b c) (s : Finset ι) (f : ι → T.Hom a b) :
    T.comp X (∑ i ∈ s, f i) = ∑ i ∈ s, T.comp X (f i) := map_sum (T.compL X) f s

theorem fsum_comp {ι : Type*} {a b c : ℕ} (s : Finset ι) (f : ι → T.Hom b c) (X : T.Hom a b) :
    T.comp (∑ i ∈ s, f i) X = ∑ i ∈ s, T.comp (f i) X := map_sum (T.compR X) f s

/-- The state of a function on paths: `∑_p V p • comb p`. -/
noncomputable def st (n L : ℕ) (V : List ℕ → K) : T.Hom 0 (tgtN n L) :=
  ∑ p ∈ (paths n L).toFinset, V p • T.combT n (lab p) L 0

theorem mem_paths' {n L : ℕ} {p : List ℕ} : p ∈ (paths n L).toFinset ↔ AP n L p := by
  rw [List.mem_toFinset, mem_paths]

/-! ### Inserting a cup into a state -/

/-- **A cabled cup inserted into a state** is the engine's next cup vector. -/
theorem insP_st (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n m j : ℕ) (hΔ : ∀ k ≤ (m + j + 2) * n, JW.Δ T.δ k ≠ 0) (V : List ℕ → K) :
    T.comp (T.insP n m j) (T.st n (m + j) V) =
      T.st n (m + j + 2) (fun p => if lab p (m + 2) = lab p m then
        cupAmp A n (lab p m) (lab p (m + 1)) * V (delPath m p) else 0) := by
  unfold st
  rw [T.comp_fsum]
  -- LHS as a sum over (path, new label)
  have hL : ∀ p ∈ (paths n (m + j)).toFinset, T.comp (T.insP n m j) (V p • T.combT n (lab p) (m + j) 0) =
      ∑ y ∈ (chY (lab p m) n (lab p m)).toFinset,
        (V p * cupAmp A n (lab p m) y) • T.combT n (lab (insPath m y p)) (m + j + 2) 0 := by
    intro p hp
    have hP := mem_paths'.1 hp
    have hm : m < p.length := by rw [hP.1]; omega
    have hle := hP.lab_le m (by omega)
    have hle' := hP.lab_le' m (by omega)
    rw [T.comp_smul_right, T.insP_combT D hδ0 A hA h4 hδA n m (lab p)
      (fun k hk => hΔ k (by
        have : 2 * lab p m ≤ (m + j) * n := by
          have h1 : lab p m ≤ m * n := hle
          have h2 : lab p m ≤ j * n := by rw [show m + j - m = j by omega] at hle'; exact hle'
          nlinarith
        nlinarith)) j 0
      (fun h => by subst h; exact hP.2.2.2.symm), Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul, lab_insPath' hm]
  rw [Finset.sum_congr rfl hL, Finset.sum_sigma']
  -- RHS as a sum over the paths with `c (m+2) = c m`
  simp only [ite_smul, zero_smul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => insPath m x.2 x.1) (fun p => ⟨delPath m p, lab p (m + 1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, y⟩ hx
    rw [Finset.mem_sigma] at hx
    have hP := mem_paths'.1 hx.1
    have hm : m < p.length := by rw [hP.1]; omega
    rw [Finset.mem_filter, mem_paths']
    have hI := hP.insPath (m := m) (by omega) (List.mem_toFinset.1 hx.2)
    refine ⟨hI, ?_⟩
    rw [lab_insPath hm, lab_insPath hm, if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos le_rfl]
  · intro p hp
    rw [Finset.mem_filter, mem_paths'] at hp
    have h1 := hp.1
    have h := h1.delPath (L := m + j) (m := m) (by omega) hp.2
    rw [Finset.mem_sigma, mem_paths']
    refine ⟨h.1, List.mem_toFinset.2 ?_⟩
    simp only
    rw [lab_delPath (by rw [hp.1.1]; omega), if_pos le_rfl]
    exact h.2
  · rintro ⟨p, y⟩ hx
    rw [Finset.mem_sigma] at hx
    have hP := mem_paths'.1 hx.1
    have hm : m < p.length := by rw [hP.1]; omega
    simp only [delPath_insPath hm]
    rw [lab_insPath hm, if_neg (by omega), if_pos rfl]
  · intro p hp
    rw [Finset.mem_filter, mem_paths'] at hp
    exact insPath_delPath (by rw [hp.1.1]; omega) hp.2
  · rintro ⟨p, y⟩ hx
    rw [Finset.mem_sigma] at hx
    have hP := mem_paths'.1 hx.1
    have hm : m < p.length := by rw [hP.1]; omega
    simp only
    rw [delPath_insPath hm, lab_insPath hm, lab_insPath hm, if_pos le_rfl, if_neg (by omega), if_pos rfl,
      mul_comm]

/-! ### A letter on a state -/

/-- The cabled letter `±j` on `L` cables of `n` strands (cables `j, j+1`). -/
noncomputable def crossK (A : K) (n L : ℕ) (l : ℤ) : T.End (tgtN n L) :=
  T.Xab (if 0 < l then A else A⁻¹) (tgtN n L) (tgtN n (l.natAbs - 1)) n n

/-- The cabled word, first letter applied first. -/
noncomputable def cableK (A : K) (n L : ℕ) : List ℤ → T.End (tgtN n L)
  | [] => 1
  | l :: w => cableK A n L w * T.crossK A n L l

/-- **A cabled letter on a state** is the engine's `letterStep`. -/
theorem crossK_st (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n L : ℕ) (hΔ : ∀ k ≤ L * n, JW.Δ T.δ k ≠ 0) (l : ℤ) (hl1 : 1 ≤ l.natAbs) (hl2 : l.natAbs + 1 ≤ L)
    (V : List ℕ → K) :
    T.comp (T.crossK A n L l) (T.st n L V) = T.st n L (letterStep A n (paths n L) V l) := by
  obtain ⟨k, hk⟩ : ∃ k, l.natAbs = k + 1 := ⟨l.natAbs - 1, by omega⟩
  have hB : (if 0 < l then A else A⁻¹) = if decide (0 < l) = true then A else A⁻¹ := by simp
  unfold st crossK
  rw [T.comp_fsum, hB, hk, Nat.add_sub_cancel]
  set pos := decide (0 < l)
  -- the LHS summands
  have hL : ∀ p ∈ (paths n L).toFinset,
      T.comp (T.Xab (if pos = true then A else A⁻¹) (tgtN n L) (tgtN n k) n n) (V p • T.combT n (lab p) L 0) =
      ∑ y' ∈ (chY (lab p k) n (lab p (k + 2))).toFinset,
        (V p * blk A (lab p k) n (lab p (k + 2)) pos (lab p (k + 1)) y') •
          T.combT n (lab (p.set (k + 1) y')) L 0 := by
    intro p hp
    have hP := mem_paths'.1 hp
    have hj : k + 1 < p.length := by rw [hP.1]; omega
    have hmem := hP.mem_chY (j := k + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hmem
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
    have hb1 := hP.lab_le k (by omega)
    have hb1' := hP.lab_le' k (by omega)
    have hb2 := hP.lab_le (k + 2) (by omega)
    have hb2' := hP.lab_le' (k + 2) (by omega)
    have hbd : lab p k + n + n + lab p (k + 2) ≤ L * n := by
      have e1 : (k + (L - (k + 2)) + 2) * n = L * n := by congr 1; omega
      have e2 : (k + (L - (k + 2)) + 2) * n = k * n + (L - (k + 2)) * n + n + n := by ring
      omega
    rw [T.comp_smul_right, T.cross_combT D hδ0 A hA h4 hδA n (lab p) k (fun m hm => hΔ m (by omega)) pos i
      hi.symm L (by omega) 0 (fun h => by subst h; exact hP.2.2.2.symm), Finset.smul_sum]
    rw [← fin_sum_toFinset (chY (lab p k) n (lab p (k + 2))) (chY_nodup _ _ _)]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [smul_smul, genBlock_eq_blk, hi, update_lab hj]
  rw [Finset.sum_congr rfl hL, Finset.sum_sigma']
  -- the RHS summands
  have hR : ∀ p ∈ (paths n L).toFinset, letterStep A n (paths n L) V l p • T.combT n (lab p) L 0 =
      ∑ y ∈ (chY (lab p k) n (lab p (k + 2))).toFinset,
        (V (p.set (k + 1) y) * blk A (lab p k) n (lab p (k + 2)) pos y (lab p (k + 1))) •
          T.combT n (lab p) L 0 := by
    intro p hp
    have hP := mem_paths'.1 hp
    rw [← Finset.sum_smul]
    congr 1
    simp only [letterStep, hk, Nat.add_sub_cancel]
    rw [← List.sum_toFinset _ (chY_nodup _ _ _)]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [look_tab (paths_nodup n L)]
    rw [mem_paths]
    exact hP.set (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact List.mem_toFinset.1 hy)
  rw [Finset.sum_congr rfl hR, Finset.sum_sigma']
  have hinv : ∀ x ∈ (paths n L).toFinset.sigma (fun p => (chY (lab p k) n (lab p (k + 2))).toFinset),
      (⟨x.1.set (k + 1) x.2, lab x.1 (k + 1)⟩ : (_ : List ℕ) × ℕ) ∈
        (paths n L).toFinset.sigma (fun p => (chY (lab p k) n (lab p (k + 2))).toFinset) := by
    rintro ⟨p, y⟩ hx
    rw [Finset.mem_sigma] at hx
    have hP := mem_paths'.1 hx.1
    have hj : k + 1 < p.length := by rw [hP.1]; omega
    have hy := List.mem_toFinset.1 hx.2
    rw [Finset.mem_sigma, mem_paths', List.mem_toFinset]
    refine ⟨hP.set (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hy), ?_⟩
    simp only
    rw [lab_set hj, lab_set hj, if_neg (by omega), if_neg (by omega)]
    have hm := hP.mem_chY (j := k + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at hm
  refine Finset.sum_nbij' (fun x => ⟨x.1.set (k + 1) x.2, lab x.1 (k + 1)⟩)
    (fun x => ⟨x.1.set (k + 1) x.2, lab x.1 (k + 1)⟩) (fun x hx => hinv x hx) (fun x hx => hinv x hx)
    ?_ ?_ ?_
  · rintro ⟨p, y⟩ hx
    have hP := mem_paths'.1 (Finset.mem_sigma.1 hx).1
    have hj : k + 1 < p.length := by rw [hP.1]; omega
    simp only
    rw [lab_set hj, if_pos rfl, set_lab_self hj]
  · rintro ⟨p, y⟩ hx
    have hP := mem_paths'.1 (Finset.mem_sigma.1 hx).1
    have hj : k + 1 < p.length := by rw [hP.1]; omega
    simp only
    rw [lab_set hj, if_pos rfl, set_lab_self hj]
  · rintro ⟨p, y⟩ hx
    have hP := mem_paths'.1 (Finset.mem_sigma.1 hx).1
    have hj : k + 1 < p.length := by rw [hP.1]; omega
    simp only
    rw [set_lab_self hj, lab_set hj, lab_set hj, lab_set hj, if_pos rfl, if_neg (by omega), if_neg (by omega)]

/-- **The cabled word on a state** is the engine's fold of `letterStep`. -/
theorem cableK_st (D : Dagger T) (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n L : ℕ) (hΔ : ∀ k ≤ L * n, JW.Δ T.δ k ≠ 0) :
    ∀ (w : List ℤ), (∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ L) → ∀ V : List ℕ → K,
      T.comp (T.cableK A n L w) (T.st n L V) = T.st n L (w.foldl (letterStep A n (paths n L)) V)
  | [], _, V => by show T.comp (T.id _) _ = _; rw [T.id_comp]; rfl
  | l :: w, hw, V => by
    have hl := hw l List.mem_cons_self
    show T.comp (T.comp (T.cableK A n L w) (T.crossK A n L l)) _ = _
    rw [T.comp_assoc, T.crossK_st D hδ0 A hA h4 hδA n L hΔ l hl.1 hl.2,
      cableK_st D hδ0 A hA h4 hδA n L hΔ w (fun l' h => hw l' (List.mem_cons_of_mem _ h))]
    rfl

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.cross_combT
#print axioms JonesRec.TLC.TLCat.insP_combT
#print axioms JonesRec.TLC.TLCat.insP_st
#print axioms JonesRec.TLC.TLCat.crossK_st
#print axioms JonesRec.TLC.TLCat.cableK_st
