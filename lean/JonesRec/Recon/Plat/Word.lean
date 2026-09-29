import JonesRec.TL.KLPlat
import JonesRec.Recon.MStrand.Cut

/-!
# The plat as the trace of one cabled braid–Temperley–Lieb word

`TL/KLPlat.lean` defines the Kauffman–Lins bracket of a plat as a picture: the cabled cups of the bottom pairing,
the projectors on every cable, the cabled braid word, the projectors again, and the cabled caps of the top pairing,
closed up, `tr₀(caps ∘ (Pout · cableK w · Pout) ∘ cups)`.  This file rewrites it as the closure, on the `2b` cables,
of one word in cabled crossings and cabled cup–caps, so that the plat reaches the integrality machinery of the
Markov closures (`Recon/MStrand/Cut.lean`) unchanged.

* **The cabled cup–cap.**  `Ecab C q n = cupsG C q n ∘ capsG C q n` joins the blocks `[q, q + n)` and
  `[q + n, q + 2n)` of `C + 2n` strands.  The cabled zigzags (`capsG_cupsG_zig`, `capsG_cupsG_zag`, the second read
  in the opposite category) move a cabled cup or cap one cable to the right through it (`Ecab_cupsG`,
  `capsG_Ecab`); cabled cups at the left end pass cabled cups and caps to their right (`cupsG_cupsG_left`,
  `cupsG_capsG_left`), hence a cabled cup–cap (`cupsG_Ecab_left`).
* **Cups over caps is a word** (`cupsOfK_comp_capsOfK`).  On `tgtN n L` strands (`TL/Plat/Comb.lean`), `EK n K i`
  is the cabled cup–cap joining cables `i, i + 1` (from `0`) of `K + 2` cables and `cableEK` a word of them, first
  letter first.  For valid insertion plans `m :: bot`, `t :: top`: the cup after cable `m` is the one after cable
  `0` moved right by the letters `1, …, m` (`insCK_move`), the cap after cable `t` likewise (`insCapK_move`), the
  cup after cable `0` passes the word of `bot, top` two cables to the right (`insCK_zero_cableEK`), and meets the
  cap after cable `0` in the letter `0` (`insCK_insCapK_zero`).  So `cupsOfK bot ∘ capsOfK top` is the product of
  `ewordPlan0 bot top` (`Engine.Plat.ewordPlan0`, computable).  No loop is closed, so no power of `δ` appears.
* **In the algebra.**  `cup N i ∘ x ∘ cap N i ∈ A (tl (N + 2)) (N + 2)` for `x ∈ A (tl N) N` (`cup_A_cap_mem`), so
  `Ecab ∈ JW.A` (`Ecab_mem_A`).
* **Letters on `k + 1` cables** (`NS n k` strands, as `KLJonesM`).  `Letter.X l` is the cabled crossing `crossM`,
  `Letter.E j` the cabled cup–cap `EcabM n k j` joining cables `j, j + 1` (from `1`); `cableW A n k` is a word of
  them, first letter first (`cableW_map_X`: on crossings alone it is `cableM`).  For letters in range
  (`ValidW`) the word lies in `JW.A` (`cableW_mem_A`).
* **The plat word.**  `Eword P` is `ewordPlan0` of the cup plans of the pairings of `P`, shifted to letters from
  `1` (`[1, 3]` for a standard 4-plat, `[1, 3, 5, 2]` for `9_42`), and `platWord P = P.word ++ Eword P`: the braid,
  then the cup–caps.  Its letters are in range for every plat (`platWord_valid`).

**Headlines.**
* `platBracket_eq_tr` (TLCat axioms only): `platBracket A n P = tr (PoutM · cableM β · PoutM · cableW (Eword P))`
  on `NS n P.k` strands, for every plat `P`: `tr_comp` turns the picture into a closure on the cables, and the
  casts `tgtN n (2b) = NS n (2b − 1)` of `TL/KLPlat.lean` carry it to the cables of `KLJonesM`.
* `platBracket_eq_trW`: with `δ = −A² − A⁻²` and `Δ_j ≠ 0` for `j < n`, the second row of projectors is absorbed
  (the braid permutes the cable projectors, `cableM_mul_PoutM`) and
  `platBracket A n P = tr (PoutM · cableW (platWord P))`.

The Temperley–Lieb axioms, nested cups and caps (`cupsG`, `capsG`, `capsG_cupsG`, `cupsG_cupL`, `capsG_cupL`),
the opposite category (`opCat`) and the insertion plans (`cupsOfK`, `capsOfK`, `insCK_cupsG`, `insCapK_capsG`)
are the project's own.  The word was checked numerically against the plat state sum (random plats, `n = 1`) before
the proof.
-/

namespace JonesRec
namespace TLC

/-- A letter of a cabled braid–Temperley–Lieb word on `k + 1` cables: `X l` is the cabled crossing `σ_{|l|}^{±1}` of
cables `|l|, |l| + 1`, `E j` the cabled cup–cap joining cables `j, j + 1` (cables numbered from `1`). -/
inductive Letter
  | X (l : ℤ)
  | E (j : ℕ)
deriving DecidableEq, Repr

/-- The letters of a word are in range on `k + 1` cables: crossings `1 ≤ |l| ≤ k`, cup–caps `1 ≤ j ≤ k`. -/
def ValidW (k : ℕ) (w : List Letter) : Prop :=
  ∀ a ∈ w, match a with
    | .X l => 1 ≤ l.natAbs ∧ l.natAbs ≤ k
    | .E j => 1 ≤ j ∧ j ≤ k

namespace TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open JW Engine.Plat

/-! ### The cabled cup–cap on strands -/

/-- The `n`-cabled cup–cap on `C + 2n` strands joining the blocks `[q, q + n)` and `[q + n, q + 2n)`: `n` nested
caps, then `n` nested cups. -/
noncomputable def Ecab (C q n : ℕ) : T.End (C + 2 * n) := T.comp (T.cupsG C q n) (T.capsG C q n)

theorem opCat_capsG (C q : ℕ) : ∀ m, (T.opCat.capsG C q m : T.Hom C (C + 2 * m)) = T.cupsG C q m
  | 0 => rfl
  | m + 1 => by
    show T.comp (T.cup (C + 2 * m) (q + m)) (T.opCat.capsG C q m : T.Hom C (C + 2 * m)) = _
    rw [opCat_capsG C q m]; rfl

theorem opCat_eqH {n n' : ℕ} (h : n = n') : (T.opCat.eqH h : T.Hom n' n) = T.eqH h.symm := by
  subst h; rfl

theorem opCat_Ecab (C q n : ℕ) : (T.opCat.Ecab C q n : T.End (C + 2 * n)) = T.Ecab C q n := by
  show T.comp (T.opCat.capsG C q n : T.Hom C (C + 2 * n)) (T.opCat.cupsG C q n : T.Hom (C + 2 * n) C) = _
  rw [opCat_capsG, opCat_cupsG]; rfl

theorem cupsG_zero_add (C q n : ℕ) :
    T.cupsG C q (0 + n) = T.comp (T.eqH (by omega : C + 2 * n = C + 2 * (0 + n))) (T.cupsG C q n) :=
  T.cupsG_congr_m C q (Nat.zero_add n).symm

/-- **The cabled zigzag**: `n` nested caps on the right ends of `n` nested cups and the next `n` strands. -/
theorem capsG_cupsG_zig (C q n : ℕ) (h : q + n ≤ C) :
    T.comp (T.capsG C (q + n) n) (T.cupsG C q n) = T.id C := by
  have key := T.capsG_cupsG C q 0 n h
  rw [T.cupsG_zero_add, ← T.comp_assoc (T.eqH _) (T.eqH _), T.eqH_comp_eqH, T.eqH_self, T.id_comp] at key
  exact key

/-- **The other cabled zigzag** (the first in the opposite category). -/
theorem capsG_cupsG_zag (C q n : ℕ) (h : q + n ≤ C) :
    T.comp (T.capsG C q n) (T.cupsG C (q + n) n) = T.id C := by
  have key := T.opCat.capsG_cupsG_zig C q n h
  rw [opCat_comp, opCat_capsG, opCat_cupsG] at key
  exact key

/-- A cabled cup moves one cable to the right through a cabled cup–cap. -/
theorem Ecab_cupsG (C q n : ℕ) (h : q + n ≤ C) :
    T.comp (T.Ecab C (q + n) n) (T.cupsG C q n) = T.cupsG C (q + n) n := by
  rw [Ecab, T.comp_assoc, T.capsG_cupsG_zig C q n h, T.comp_id]

/-- A cabled cap moves one cable to the right through a cabled cup–cap. -/
theorem capsG_Ecab (C q n : ℕ) (h : q + n ≤ C) :
    T.comp (T.capsG C q n) (T.Ecab C (q + n) n) = T.capsG C (q + n) n := by
  rw [Ecab, ← T.comp_assoc, T.capsG_cupsG_zag C q n h, T.id_comp]

/-- `eqH` may be moved to the other side of an equation. -/
theorem eq_eqH_comp {a b c : ℕ} (h : b = c) {X : T.Hom a c} {Y : T.Hom a b} (H : X = T.comp (T.eqH h) Y) :
    Y = T.comp (T.eqH h.symm) X := by
  subst h; rw [T.eqH_self, T.id_comp] at H; rw [H, T.eqH_self, T.id_comp]

/-- Nested cups at `0` pass nested cups to their right. -/
theorem cupsG_cupsG_left (C q p : ℕ) (hq : q ≤ C) : ∀ m,
    T.comp (T.cupsG (C + 2 * p) 0 m) (T.cupsG C q p) =
      T.comp (T.eqH (by omega : C + 2 * m + 2 * p = C + 2 * p + 2 * m))
        (T.comp (T.cupsG (C + 2 * m) (q + 2 * m) p) (T.cupsG C 0 m))
  | 0 => by
    show T.comp (T.id _) (T.cupsG C q p) = T.comp (T.id _) (T.comp (T.cupsG C q p) (T.id C))
    rw [T.comp_id]
  | m + 1 => by
    rw [cupsG_succ, T.comp_assoc, cupsG_cupsG_left C q p hq m, ← T.comp_assoc (T.cup _ _), T.cup_eqH,
      T.comp_assoc]
    have key := T.eq_eqH_comp _ (T.cupsG_cupL (C + 2 * m) (q + 2 * m) p (0 + m) (by omega) (by omega))
    rw [← T.comp_assoc (T.cup _ _), key, T.comp_assoc, ← T.comp_assoc (T.eqH _) (T.eqH _), T.eqH_comp_eqH,
      T.comp_assoc, ← cupsG_succ]
    rfl

/-- Nested cups at `0` pass nested caps to their right. -/
theorem cupsG_capsG_left (C q p : ℕ) (hq : q ≤ C) : ∀ m,
    T.comp (T.cupsG C 0 m) (T.capsG C q p) =
      T.comp (T.capsG (C + 2 * m) (q + 2 * m) p)
        (T.comp (T.eqH (by omega : C + 2 * p + 2 * m = C + 2 * m + 2 * p)) (T.cupsG (C + 2 * p) 0 m))
  | 0 => by
    show T.comp (T.id C) (T.capsG C q p) = T.comp (T.capsG C q p) (T.comp (T.id _) (T.id _))
    rw [T.id_comp, T.id_comp, T.comp_id]
  | m + 1 => by
    rw [cupsG_succ, T.comp_assoc, cupsG_capsG_left C q p hq m, ← T.comp_assoc (T.cup _ _),
      ← T.capsG_cupL (C + 2 * m) (q + 2 * m) p (0 + m) (by omega) (by omega)]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc (T.cup _ _) (T.eqH _), T.cup_eqH, T.comp_assoc, ← T.comp_assoc (T.eqH _) (T.eqH _),
      T.eqH_comp_eqH, ← cupsG_succ]
    rfl

/-- **A cabled cup at the left end passes a cabled cup–cap**, which moves `2n` strands to the right. -/
theorem cupsG_Ecab_left (C q n : ℕ) (hq : q ≤ C) :
    T.comp (T.cupsG (C + 2 * n) 0 n) (T.Ecab C q n) = T.comp (T.Ecab (C + 2 * n) (q + 2 * n) n) (T.cupsG (C + 2 * n) 0 n) := by
  rw [Ecab, ← T.comp_assoc, T.cupsG_cupsG_left C q n hq n, T.eqH_self, T.id_comp, T.comp_assoc,
    T.cupsG_capsG_left C q n hq n, T.eqH_self, T.id_comp, Ecab, T.comp_assoc]

/-! ### On `C + n + n` strands (the cable layout of `tgtN`) -/

/-- `Ecab` on `C + n + n` strands. -/
noncomputable def EcabN (C q n : ℕ) : T.End (C + n + n) := T.conjH (by omega : C + 2 * n = C + n + n) (T.Ecab C q n)

/-- `n` nested cups at `q`, landing on `C + n + n` strands. -/
noncomputable def cupsNN (C q n : ℕ) : T.Hom C (C + n + n) :=
  T.comp (T.eqH (by omega : C + 2 * n = C + n + n)) (T.cupsG C q n)

/-- `n` nested caps at `q`, from `C + n + n` strands. -/
noncomputable def capsNN (C q n : ℕ) : T.Hom (C + n + n) C :=
  T.comp (T.capsG C q n) (T.eqH (by omega : C + n + n = C + 2 * n))

theorem EcabN_cupsNN (C q n : ℕ) (h : q + n ≤ C) :
    T.comp (T.EcabN C (q + n) n) (T.cupsNN C q n) = T.cupsNN C (q + n) n := by
  simp only [EcabN, conjH, cupsNN, T.comp_assoc]
  rw [T.eqH_cancel, T.Ecab_cupsG C q n h]

theorem capsNN_EcabN (C q n : ℕ) (h : q + n ≤ C) :
    T.comp (T.capsNN C q n) (T.EcabN C (q + n) n) = T.capsNN C (q + n) n := by
  simp only [EcabN, conjH, capsNN, T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH _), T.eqH_comp_eqH, T.eqH_self, T.id_comp, ← T.comp_assoc,
    T.capsG_Ecab C q n h]

theorem cupsNN_capsNN (C q n : ℕ) : T.comp (T.cupsNN C q n) (T.capsNN C q n) = T.EcabN C q n := by
  simp only [EcabN, conjH, cupsNN, capsNN, Ecab, T.comp_assoc]

theorem cupsNN_EcabN_left (C q n : ℕ) (hq : q ≤ C) :
    T.comp (T.cupsNN (C + n + n) 0 n) (T.EcabN C q n) =
      T.comp (T.EcabN (C + n + n) (q + n + n) n) (T.cupsNN (C + n + n) 0 n) := by
  have H : ∀ (D q' : ℕ) (hD : C + 2 * n = D) (hq' : q + 2 * n = q'),
      T.comp (T.cupsG D 0 n) (T.conjH hD (T.Ecab C q n)) = T.comp (T.Ecab D q' n) (T.cupsG D 0 n) := by
    intro D q' hD hq'
    subst hD hq'
    simp only [conjH, T.eqH_self, T.id_comp, T.comp_id]
    exact T.cupsG_Ecab_left C q n hq
  simp only [EcabN, cupsNN]
  rw [T.comp_assoc, H (C + n + n) (q + n + n) _ (by omega), conjH]
  simp only [T.comp_assoc]
  rw [T.eqH_cancel]

/-! ### Cables: the cabled cup–cap letters and their words -/

theorem insCK_eq_NN (n m K : ℕ) (h : m ≤ K) : T.insCK n m K = T.cupsNN (tgtN n K) (tgtN n m) n := by
  rw [T.insCK_cupsG n m K h]; rfl

theorem insCapK_eq_NN (n m K : ℕ) (h : m ≤ K) : T.insCapK n m K = T.capsNN (tgtN n K) (tgtN n m) n := by
  rw [T.insCapK_capsG n m K h]; rfl

/-- The cabled cup–cap joining cables `i, i + 1` (from `0`) of `K + 2` cables. -/
noncomputable def EK (n K i : ℕ) : T.End (tgtN n (K + 2)) := T.EcabN (tgtN n K) (tgtN n i) n

/-- The same on `L` cables (`1` when `L < 2`). -/
noncomputable def EKL (n : ℕ) : (L : ℕ) → ℕ → T.End (tgtN n L)
  | 0, _ => 1
  | 1, _ => 1
  | K + 2, i => T.EK n K i

/-- The word of cabled cup–caps on `L` cables, first letter applied first. -/
noncomputable def cableEK (n L : ℕ) : List ℕ → T.End (tgtN n L)
  | [] => 1
  | i :: ws => cableEK n L ws * T.EKL n L i

theorem cableEK_append (n L : ℕ) : ∀ u v : List ℕ, T.cableEK n L (u ++ v) = T.cableEK n L v * T.cableEK n L u
  | [], v => by rw [List.nil_append]; exact (mul_one _).symm
  | i :: u, v => by
    rw [List.cons_append, cableEK, cableEK, cableEK_append n L u v, mul_assoc]

theorem cableEK_single (n L i : ℕ) : T.cableEK n L [i] = T.EKL n L i := one_mul _

/-- A cabled cup after cable `m` is the one after cable `0` moved right by the letters `E₁, …, E_m`. -/
theorem insCK_move (n K : ℕ) : ∀ m, m ≤ K →
    T.insCK n m K = T.comp (T.cableEK n (K + 2) ((List.range m).map (· + 1))) (T.insCK n 0 K)
  | 0, _ => by
    show T.insCK n 0 K = T.comp (T.id _) (T.insCK n 0 K); rw [T.id_comp]
  | m + 1, h => by
    rw [List.range_succ, List.map_append, cableEK_append, List.map_singleton, cableEK_single, mul_def,
      T.comp_assoc, ← insCK_move n K m (by omega), T.insCK_eq_NN n m K (by omega),
      T.insCK_eq_NN n (m + 1) K h]
    exact (T.EcabN_cupsNN _ _ n (tgtN_mono n h)).symm

/-- A cabled cap after cable `t` is the one after cable `0` moved right by the letters `E_t, …, E₁`. -/
theorem insCapK_move (n K : ℕ) : ∀ t, t ≤ K →
    T.insCapK n t K = T.comp (T.insCapK n 0 K) (T.cableEK n (K + 2) ((List.range t).reverse.map (· + 1)))
  | 0, _ => by
    show T.insCapK n 0 K = T.comp (T.insCapK n 0 K) (T.id _); rw [T.comp_id]
  | t + 1, h => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      cableEK, mul_def, ← T.comp_assoc, ← insCapK_move n K t (by omega), T.insCapK_eq_NN n t K (by omega),
      T.insCapK_eq_NN n (t + 1) K h]
    exact (T.capsNN_EcabN _ _ n (tgtN_mono n h)).symm

/-- The cabled cup after cable `0` passes a letter, which moves two cables right. -/
theorem insCK_zero_EK (n K i : ℕ) (hi : i ≤ K) :
    T.comp (T.insCK n 0 (K + 2)) (T.EK n K i) = T.comp (T.EK n (K + 2) (i + 2)) (T.insCK n 0 (K + 2)) := by
  rw [T.insCK_eq_NN n 0 (K + 2) (by omega)]
  exact T.cupsNN_EcabN_left (tgtN n K) (tgtN n i) n (tgtN_mono n hi)

/-- The cabled cup after cable `0` passes a word of letters. -/
theorem insCK_zero_cableEK (n K : ℕ) : ∀ ws : List ℕ, (∀ i ∈ ws, i + 2 ≤ K) →
    T.comp (T.insCK n 0 K) (T.cableEK n K ws) = T.comp (T.cableEK n (K + 2) (ws.map (· + 2))) (T.insCK n 0 K)
  | [], _ => by
    show T.comp (T.insCK n 0 K) (T.id _) = T.comp (T.id _) (T.insCK n 0 K); rw [T.id_comp, T.comp_id]
  | i :: ws, h => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by have := h i List.mem_cons_self; omega⟩
    rw [List.map_cons, cableEK, cableEK, mul_def, mul_def, ← T.comp_assoc,
      insCK_zero_cableEK n (K' + 2) ws (fun j hj => h j (List.mem_cons_of_mem _ hj)), T.comp_assoc]
    show T.comp _ (T.comp (T.insCK n 0 (K' + 2)) (T.EK n K' i)) = T.comp (T.comp _ (T.EK n (K' + 2) (i + 2))) _
    rw [T.insCK_zero_EK n K' i (by have := h i List.mem_cons_self; omega), T.comp_assoc]

theorem insCK_insCapK_zero (n K : ℕ) : T.comp (T.insCK n 0 K) (T.insCapK n 0 K) = T.EK n K 0 := by
  rw [T.insCK_eq_NN n 0 K (Nat.zero_le _), T.insCapK_eq_NN n 0 K (Nat.zero_le _)]
  exact T.cupsNN_capsNN _ _ n

end TLCat
end TLC

namespace Engine.Plat

/-- **The cabled cup–cap word of two insertion plans**, cables from `0` (letter `i` joins cables `i, i + 1`), first
letter first.  For the cups of `m :: bot` and the caps of `t :: top` on `K + 2` cables: the letters `t, …, 1` move
the cap after cable `t` to cable `0`, the letter `0` is the cup–cap there, the word of `bot, top` on the other `K`
cables follows two cables to the right, and `1, …, m` move the cup to cable `m`. -/
def ewordPlan0 : List ℕ → List ℕ → List ℕ
  | m :: bot, t :: top =>
    (List.range t).reverse.map (· + 1) ++ [0] ++ (ewordPlan0 bot top).map (· + 2) ++ (List.range m).map (· + 1)
  | _, _ => []

theorem ewordPlan0_le : ∀ (bot top : List ℕ), PlanOK bot → PlanOK top → bot.length = top.length →
    ∀ i ∈ ewordPlan0 bot top, i + 2 ≤ 2 * bot.length
  | [], _, _, _, _, i, h => by simp [ewordPlan0] at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | m :: bot, t :: top, hb, ht, hl, i, h => by
    have hl' : bot.length = top.length := by simpa using hl
    have ih := ewordPlan0_le bot top hb.2 ht.2 hl'
    have hm := hb.1
    have htt := ht.1
    simp only [ewordPlan0, List.mem_append, List.mem_map, List.mem_reverse, List.mem_range,
      List.mem_singleton] at h
    simp only [List.length_cons]
    rcases h with ((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · omega
    · omega
    · have := ih a ha; omega
    · omega

end Engine.Plat

namespace TLC
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat K)
open JW Engine.Plat

/-- **Cups over caps is a word of cabled cup–caps.**  For valid insertion plans of equal length, the cabled cups of
`bot` over the cabled caps of `top` (on `2 · length` cables) is the product of the letters `ewordPlan0 bot top`. -/
theorem cupsOfK_comp_capsOfK (n : ℕ) : ∀ (bot top : List ℕ), PlanOK bot → PlanOK top → bot.length = top.length →
    T.comp (T.cupsOfK n bot (2 * bot.length)) (T.capsOfK n top (2 * bot.length)) =
      T.cableEK n (2 * bot.length) (ewordPlan0 bot top)
  | [], [], _, _, _ => by
    show T.comp (T.id 0) (T.id 0) = T.id 0; rw [T.comp_id]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | m :: bot, t :: top, hb, ht, hl => by
    have hl' : bot.length = top.length := by simpa using hl
    have ih := cupsOfK_comp_capsOfK n bot top hb.2 ht.2 hl'
    have hv := ewordPlan0_le bot top hb.2 ht.2 hl'
    show T.comp (T.comp (T.insCK n m (2 * bot.length)) (T.cupsOfK n bot (2 * bot.length)))
        (T.comp (T.capsOfK n top (2 * bot.length)) (T.insCapK n t (2 * bot.length))) =
      T.cableEK n (2 * bot.length + 2) (ewordPlan0 (m :: bot) (t :: top))
    rw [T.comp_assoc, ← T.comp_assoc (T.cupsOfK _ _ _), ih, T.insCK_move n _ m hb.1,
      T.insCapK_move n _ t (by have := ht.1; omega)]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc (T.insCK _ _ _) (T.cableEK _ _ _), T.insCK_zero_cableEK n _ _ hv]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc (T.insCK _ _ _) (T.insCapK _ _ _), T.insCK_insCapK_zero]
    simp only [ewordPlan0, cableEK_append, cableEK_single, mul_def]
    rfl

/-- The same, with the number of cables given. -/
theorem cupsOfK_comp_capsOfK' (n L : ℕ) (bot top : List ℕ) (hb : PlanOK bot) (ht : PlanOK top)
    (hl : bot.length = top.length) (hL : 2 * bot.length = L) :
    T.comp (T.cupsOfK n bot L) (T.capsOfK n top L) = T.cableEK n L (ewordPlan0 bot top) := by
  subst hL; exact T.cupsOfK_comp_capsOfK n bot top hb ht hl

/-! ### The cabled cup–cap lies in the Temperley–Lieb algebra -/

/-- **A cup and a cap round an element of the algebra**: `cup N i ∘ x ∘ cap N i ∈ A (tl (N + 2)) (N + 2)` for
`x ∈ A (tl N) N` and `i ≤ N`.  At `i = N` the cup passes `x` (`cup_end_gen`) and meets the cap in `e_{N+1}`; for
`i < N` the zigzags write the cup and cap at `i` as `e_{i+1}` times those at `i + 1`. -/
theorem cup_A_cap_mem (N : ℕ) : ∀ d i, i + d = N → ∀ {x : T.End N}, x ∈ JW.A (T.tl N) N →
    T.comp (T.cup N i) (T.comp x (T.cap N i)) ∈ JW.A (T.tl (N + 2)) (N + 2)
  | 0, i, hi, x, hx => by
    have hiN : i = N := by omega
    subst hiN
    rw [← T.comp_assoc, T.cup_end_gen (T.A_le_gen i hx), T.comp_assoc, ← T.e_eq i i le_rfl, ← mul_def]
    exact JW.A_mul_A _ (Recon.wr_mem_A T (Recon.wr_mem_A T hx)) (Recon.e_mem_A T _ _)
  | d + 1, i, hi, x, hx => by
    have hcup : T.cup N i = T.comp (T.e (N + 2) (i + 1)) (T.cup N (i + 1)) := by
      rw [T.e_eq N i (by omega), T.comp_assoc, T.zig' N i (by omega), T.comp_id]
    have hcap : T.cap N i = T.comp (T.cap N (i + 1)) (T.e (N + 2) (i + 1)) := by
      rw [T.e_eq N i (by omega), ← T.comp_assoc, T.zag' N i (by omega), T.id_comp]
    have ih := cup_A_cap_mem N d (i + 1) (by omega) hx
    rw [hcup, hcap]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc x, ← T.comp_assoc (T.cup _ _), ← mul_def, ← mul_def]
    exact JW.A_mul_A _ (Recon.e_mem_A T _ _) (JW.A_mul_A _ ih (Recon.e_mem_A T _ _))

/-- **`Ecab ∈ A`**: the cabled cup–cap is in the Temperley–Lieb algebra (`cup_A_cap_mem`, one arc at a time). -/
theorem Ecab_mem_A (C q : ℕ) (hq : q ≤ C) : ∀ m, T.Ecab C q m ∈ JW.A (T.tl (C + 2 * m)) (C + 2 * m)
  | 0 => by
    show T.comp (T.id C) (T.id C) ∈ JW.A (T.tl C) C
    rw [T.comp_id]; exact JW.one_mem_A _ _
  | m + 1 => by
    have h := T.cup_A_cap_mem (C + 2 * m) (C + 2 * m - (q + m)) (q + m) (by omega) (Ecab_mem_A C q hq m)
    have e : T.Ecab C q (m + 1) = T.comp (T.cup (C + 2 * m) (q + m)) (T.comp (T.Ecab C q m) (T.cap (C + 2 * m) (q + m))) := by
      simp only [Ecab, cupsG_succ, capsG_succ, T.comp_assoc]
    rw [e]; exact h

theorem conjH_mem_A {a b : ℕ} (h : a = b) {x : T.End a} (hx : x ∈ JW.A (T.tl a) a) : T.conjH h x ∈ JW.A (T.tl b) b := by
  subst h; simpa [conjH, T.eqH_self, T.id_comp, T.comp_id] using hx

theorem conjH_conjH {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : T.End a) :
    T.conjH h2 (T.conjH h1 x) = T.conjH (h1.trans h2) x := by
  subst h1 h2; simp [conjH, T.eqH_self, T.id_comp, T.comp_id]

theorem conjH_Ecab_congr (n : ℕ) {C C' q q' N : ℕ} (hC : C = C') (hq : q = q') (h : C + 2 * n = N)
    (h' : C' + 2 * n = N) : T.conjH h (T.Ecab C q n) = T.conjH h' (T.Ecab C' q' n) := by
  subst hC hq; rfl

/-! ### Letters on `k + 1` cables and the plat word -/

theorem NS_succ_eq (n k : ℕ) : n * k + 2 * n = NS n (k + 1) := by rw [NS_eq]; ring

/-- The cabled cup–cap joining cables `j, j + 1` (from `1`) of `k + 1` cables, on `NS n k` strands. -/
noncomputable def EcabM (n : ℕ) : (k : ℕ) → ℕ → T.End (NS n k)
  | 0, _ => 1
  | k + 1, j => T.conjH (NS_succ_eq n k) (T.Ecab (n * k) (n * (j - 1)) n)

/-- A letter on `k + 1` cables: the cabled crossing `crossM` or the cabled cup–cap `EcabM`. -/
noncomputable def letterM (A : K) (n k : ℕ) : Letter → T.End (NS n k)
  | .X l => T.crossM A n k l
  | .E j => T.EcabM n k j

/-- **The cabled braid–Temperley–Lieb word** on `k + 1` cables, first letter applied first (as `cableM`). -/
noncomputable def cableW (A : K) (n k : ℕ) : List Letter → T.End (NS n k)
  | [] => 1
  | a :: w => cableW A n k w * T.letterM A n k a

theorem cableW_append (A : K) (n k : ℕ) : ∀ u v : List Letter,
    T.cableW A n k (u ++ v) = T.cableW A n k v * T.cableW A n k u
  | [], v => by rw [List.nil_append]; exact (mul_one _).symm
  | a :: u, v => by rw [List.cons_append, cableW, cableW, cableW_append A n k u v, mul_assoc]

theorem cableW_map_X (A : K) (n k : ℕ) : ∀ w : List ℤ, T.cableW A n k (w.map Letter.X) = T.cableM A n k w
  | [] => rfl
  | l :: w => by rw [List.map_cons, cableW, cableW_map_X A n k w]; rfl

theorem EcabM_mem_A (n k j : ℕ) (hj : 1 ≤ j ∧ j ≤ k) : T.EcabM n k j ∈ JW.A (T.tl (NS n k)) (NS n k) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact T.conjH_mem_A _ (T.Ecab_mem_A _ _ (Nat.mul_le_mul_left n (by omega)) n)

/-- **The cabled word lies in the Temperley–Lieb algebra** (crossings: `Xab_mem_A`; cup–caps: `Ecab_mem_A`). -/
theorem cableW_mem_A (A : K) (n k : ℕ) : ∀ w, ValidW k w → T.cableW A n k w ∈ JW.A (T.tl (NS n k)) (NS n k)
  | [], _ => JW.one_mem_A _ _
  | a :: w, hv => by
    refine JW.A_mul_A _ (cableW_mem_A A n k w (fun b hb => hv b (List.mem_cons_of_mem _ hb))) ?_
    have ha := hv a List.mem_cons_self
    cases a with
    | X l => exact Recon.Xab_mem_A T _ _ _ _ _
    | E j => exact T.EcabM_mem_A n k j ha

/-! ### From cables of `tgtN` to cables of `NS` -/

theorem conjH_EK (n K i : ℕ) (h : tgtN n (K + 2) = NS n (K + 1)) : T.conjH h (T.EK n K i) = T.EcabM n (K + 1) (i + 1) := by
  have e := T.conjH_conjH (a := tgtN n K + 2 * n) (b := tgtN n K + n + n) (c := NS n (K + 1)) (by omega) h
    (T.Ecab (tgtN n K) (tgtN n i) n)
  exact e.trans (T.conjH_Ecab_congr n (by rw [tgtN_eq, mul_comm]) (by rw [tgtN_eq, mul_comm, Nat.add_sub_cancel]) _ _)

theorem conjH_cableEK (A : K) (n K : ℕ) (h : tgtN n (K + 2) = NS n (K + 1)) : ∀ ws : List ℕ,
    T.conjH h (T.cableEK n (K + 2) ws) = T.cableW A n (K + 1) (ws.map fun i => Letter.E (i + 1))
  | [] => T.conjH_one h
  | i :: ws => by
    rw [cableEK, conjH_mul, conjH_cableEK A n K h ws, List.map_cons, cableW]
    show _ * T.conjH h (T.EK n K i) = _
    rw [T.conjH_EK]; rfl

end TLCat
end TLC

namespace Engine.Plat

/-- **The cabled cup–cap word of a plat** (letters from `1`, first letter first): the word `ewordPlan0` of the cup
plans of its bottom and top pairings, shifted by one.  Examples: `[1, 3]` for the standard 4-plat and
`[1, 3, 5, 2]` for `9_42`'s `(1,4)(2,3)(5,6) | (1,2)(3,4)(5,6)`. -/
def Eword (P : Plat) : List ℕ := (ewordPlan0 (cupPlan (2 * P.b) P.bot) (cupPlan (2 * P.b) P.top)).map (· + 1)

/-- **The plat word**: the braid word, then the cabled cup–caps of the pairings. -/
def platWord (P : Plat) : List TLC.Letter := P.word.map TLC.Letter.X ++ (Eword P).map TLC.Letter.E

example : Eword ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩ =
    [1, 3, 5, 2] := by decide
example : Eword ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ = [1, 3] := by decide

theorem Eword_le (P : Plat) (hP : IsPlat P) : ∀ j ∈ Eword P, 1 ≤ j ∧ j ≤ P.k := by
  obtain ⟨-, -, hbot, htop⟩ := hP
  obtain ⟨-, hb1, hb2⟩ := cupPlan_spec hbot
  obtain ⟨-, ht1, ht2⟩ := cupPlan_spec htop
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
  have := ewordPlan0_le _ _ hb1 ht1 (by omega) i hi
  unfold k; omega

theorem platWord_valid (P : Plat) (hP : IsPlat P) : TLC.ValidW P.k (platWord P) := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    exact hP.2.1 l hl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    exact Eword_le P hP j hj

end Engine.Plat

namespace TLC
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat K)
open JW Engine.Plat

/-- **The plat as a trace** (TLCat axioms only): the plat bracket is the Markov-type closure on the `2b` cables of
`PoutM · cableM β · PoutM` followed by the cabled cup–caps of the pairings, by `tr_comp` and
`cupsOfK_comp_capsOfK`. -/
theorem platBracket_eq_tr (A : K) (n : ℕ) (P : Engine.Plat) (hP : IsPlat P) :
    T.platBracket A n P = T.tr (NS n P.k) (T.PoutM n P.k * T.cableM A n P.k P.word * T.PoutM n P.k *
      T.cableW A n P.k ((Eword P).map Letter.E)) := by
  obtain ⟨b, w, bot, top⟩ := P
  obtain ⟨hb, -, hbot, htop⟩ := hP
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by simp only at hb; omega⟩
  obtain ⟨-, hb1, hb2⟩ := cupPlan_spec hbot
  obtain ⟨-, ht1, ht2⟩ := cupPlan_spec htop
  have h : tgtN n (2 * (b + 1)) = NS n (2 * b + 1) := tgtN_NS n (2 * b + 1)
  simp only [platBracket, platBracketPlan, Eword, k] at hb1 hb2 ht1 ht2 ⊢
  rw [T.tr_comp, T.comp_assoc, T.cupsOfK_comp_capsOfK' n _ _ _ hb1 ht1 (by omega) hb2, ← mul_def,
    ← T.tr_eqH_conj h, ← conjH, conjH_mul, conjH_mul, conjH_mul, T.conjH_cableK A n _ (2 * b + 1) h,
    show T.conjH h (T.PoutC n (2 * (b + 1))) = T.PoutM n (2 * b + 1) from T.conjH_PoutC n (2 * b + 1) h,
    show T.conjH h (T.cableEK n (2 * (b + 1)) _) = _ from T.conjH_cableEK A n (2 * b) h _, List.map_map]
  rfl

/-- The cabled braid commutes with all the cable projectors (each is carried to another: `cable_mul_PcM`). -/
theorem cableM_mul_PoutM (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n k : ℕ) (w : List ℤ) (hv : Valid k w) :
    T.cableM A n k w * T.PoutM n k = T.PoutM n k * T.cableM A n k w := by
  have hL : ∀ L : List (Fin (k + 1)), T.cableM A n k w * (L.map (T.PcM n k)).prod =
      (L.map (fun i => T.PcM n k (wordPermM k w i))).prod * T.cableM A n k w := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
        Recon.cable_mul_PcM T A hA hδA n k w hv i, mul_assoc, ih, mul_assoc]
  rw [PoutM, prodPcM, hL]
  congr 1
  rw [show (fun i => T.PcM n k (wordPermM k w i)) = T.PcM n k ∘ (wordPermM k w) from rfl, ← List.map_map]
  exact ((Equiv.Perm.map_finRange_perm _).map _).prod_eq'
    (List.pairwise_map.2 (List.pairwise_of_forall fun a b => Recon.PcM_comm T n k _ _))

/-- **The plat as the trace of the plat word**: with `δ = −A² − A⁻²` and `Δ_j ≠ 0` for `j < n`, the second row of
projectors is absorbed and the plat bracket is `tr (PoutM · cableW (platWord P))`. -/
theorem platBracket_eq_trW (A : K) (hA : A ≠ 0) (hδA : HδB T A) (n : ℕ) (hΔ : ∀ j < n, Δ T.δ j ≠ 0) (P : Engine.Plat)
    (hP : IsPlat P) : T.platBracket A n P = T.tr (NS n P.k) (T.PoutM n P.k * T.cableW A n P.k (platWord P)) := by
  have hv : Valid P.k P.word := hP.2.1
  rw [T.platBracket_eq_tr A n P hP, platWord, cableW_append, cableW_map_X, mul_assoc (T.PoutM _ _ * _),
    T.tr_mul_swap, ← mul_assoc, mul_assoc _ (T.PoutM _ _) (T.cableM _ _ _ _),
    ← T.cableM_mul_PoutM A hA hδA n P.k P.word hv, ← mul_assoc, T.tr_mul_swap, ← mul_assoc, ← mul_assoc,
    T.PoutM_idem n P.k hΔ, mul_assoc]

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.cupsG_Ecab_left
#print axioms JonesRec.TLC.TLCat.cupsOfK_comp_capsOfK
#print axioms JonesRec.TLC.TLCat.Ecab_mem_A
#print axioms JonesRec.TLC.TLCat.cableW_mem_A
#print axioms JonesRec.Engine.Plat.platWord_valid
#print axioms JonesRec.TLC.TLCat.platBracket_eq_tr
#print axioms JonesRec.TLC.TLCat.platBracket_eq_trW
