import JonesRec.Recon.TL3States

/-!
# The cabled references of a 3-braid follow the automaton, with `n`-fold loops

`LeBand.lean` bounds `jonesPoly w n` through the loop totals `LA w n`, `LB w n` of the all-A and all-B reference
diagrams of the `n`-cabled, cut braid (`refCable`, `refCut`).  `TL3States.lean` computes the circle counts `sA`,
`sB` of the all-A/all-B states of the closed 3-braid with a five-state automaton on the Temperley–Lieb monoid on
three strands, and proves `LA w 1 = sA w − 1` (`cable_spec`, `LA_one`).  This file carries `cable_spec` to every
colour `n`:

* **`refCable_spec`.**  The reference `refCable dir n w` of the `n`-cabled braid is the `n`-cable `cabP n s` of the
  automaton's final state `s = (TL3.run dir w).1`, and the loops closed while stacking it are `n` times the
  automaton's count: `cableL dir n w = n * (TL3.run dir w).2`.  The `n`-cable of the identity is the identity on
  `3n` strands; that of `e i j` (a cup at gap `i` over a cap at gap `j`) is the nest of `n` cups at position `n i`
  over the nest of `n` caps at position `n j` (`cabL`).
* **`LA_eq_cab`, `LB_eq_cab`**: hence `LA w n = n · (loops of the automaton) + cutL n (cabP n s)`.
* **`ncl_cabP`, `cutL_add_ncl`, `LA_add_ncl`, `LB_add_ncl`.**  The closure of `cabP n s` has `n · cl s` circles, and
  the cut keeps `loops + circles`; so `LA w n + ncl (refCut true n w) = n · sA w` and
  `LB w n + ncl (refCut false n w) = n · sB w`.
* **`cutP_cabP`, `ncl_refCut`.**  The cut of the `n`-cable of every state is the identity on `n` strands, so the cut
  reference closes to `n` circles.
* **`LA_eq`, `LB_eq`: the cabling lemma** `LA w n = n · (sA w − 1)`, `LB w n = n · (sB w − 1)`, for every word and
  every colour `n`.

**The mathematics.**  For a letter whose sign is not `dir`, every elementary crossing of the cabled crossing has
reference `e`, and the reference is the grid `G` of `n × n` `e`'s that `XabR` stacks (`Xab_grid`, `sOver_row`; mirrors
`gridL`, `rowL`).  Diagrams are carried with a loop count and stacked by `TL3.mulL` (`x ⊚ y`, associative).
* A row `e_{j+b} ⋯ e_{j+1}` is one cup over one cap, no loop (`rowL_eq`, by the zigzag).
* **Nests.**  `capNest k a N M` is `a` nested caps on the bottom positions `[k, k + 2a)` and `cupNest c a M N` is
  `a` nested cups on the top positions `[c, c + 2a)` (`N = M + 2a`); both sizes are free parameters, so no transport
  along `Fin` equalities is needed.  The outermost arc peels off (`capNest_outer`, `cupNest_outer`), a cap nest
  commutes past a far cup (`capNest_cup`, `cap_cupNest`, `cupNest_cap`), and a nest closes no loop.
* **The grid** after `a` rows is `cupNest (k + n − a) a ⊚ capNest k a` (`gridL_eq`, by far commutation and
  peeling), so `G` is the cup nest over the cap nest: `G ∘ G = G` with `n` loops (`grid_sq`); a cap nest over a cup
  nest shifted by half a nest is the identity (`capNest_cupNest_zig`, `_zag`), which gives the TL₃ relations
  `G₁G₂G₁ = G₁`, `G₂G₁G₂ = G₂` with no loop (`grid_braid`), and more generally the product table of the cabled
  states with `n`-fold loops (`capNest_cupNest_fin`, `cabL_mul`).  Induction over the word gives `cableLP_eq`.
* **The explicit kernel** of `G`: nested caps at the bottom and nested cups on top, labelled by depth
  (`grid_ker`, via `cupNest_ker`, `capNest_dual` and the gluing certificate `glue_eq_ker`).  It is not needed for
  `refCable_spec`, which is pure nest algebra.
* **Circle counts.**  A partial closure keeps `loops + closure circles` (`pcL_count`, `pcL_add_ncl`, from `cyclic`
  and `tr_wr_e_count`), iterated through the cut (`cutL_add_ncl`); the closure of a cabled state is computed by
  `cyclic` from the cap-over-cup product (`ncl_cabP`; `ncl_grid` for the grid alone).
* **The cut.**  `ptrP` closes the last strand of a diagram (`pcP` is its square case).  A cap on the two added
  strands slides under a reachable diagram and a cup over one (`capP_wr2`, `wr2_cupP`, by induction over `Reach`
  with the far commutations), so reachable diagrams on the kept strands come out of the closing (`ptrP_nat`) and a
  through strand closes to nothing (`ptrP_wrP`).  Nests are reachable and extend by a through strand
  (`reach_capNest`, `wrP_capNest`, …).  Three families then close one strand at a time:
  - `nestP t a K N` (through strands, a cup nest over a cap nest at `t`, through strands): a through strand on the
    right closes away (`pcP_through`), and with nothing on the right the outer arcs become a through strand
    (`pcP_nest`, by the two zigzags in `ptrP_e`);
  - `slideP n p q K N` (the mixed state `e₀₁`): the closing cap joins the last through strand to the outer arc of the
    right cap nest, which moves to the middle nest (`pcP_slide`, `ptrP_mid`), until the state is a `nestP`;
  - `e₁₀` is the mirror image of `e₀₁`, and the cut commutes with the mirror (`dual_cutP`).

Mathlib supplies only `Setoid.ker`, `Function.Injective`, `Fin` and `Prod`; the partition calculus (`comp`,
`nloops`, `ncl`, `cyclic`, `glue_eq_ker`, `comp_cup_ker`, `zig_comp`, `zag_comp`, `loop_comp`, `cup_cap_comp`,
`cap_cup_comp`, `cap_cap_comp`, `cup_cup_comp`, `dual_comp`, `dual_wrP`, `wrP_comp`, `tr_wr_e_count`, `ncl_wrP`,
the reachable diagrams `Reach`) is the project's own (`TL/Match`), and `crossRef`,
`cableRef`, `refCable`, `refCut`, `pcP`, `pcL`, `cutP`, `cutL`, `LA`, `LB`, `TL3`, `sA`, `sB` are from
`LeBand.lean` and `TL3States.lean`.  Headlines: `refCable_spec`, `cableLP_eq`, `cabL_mul`, `LA_eq_cab`,
`LB_eq_cab`, `ncl_cabP`, `LA_add_ncl`, `LB_add_ncl`, `cutL_add_ncl`, **`cutP_cabP`, `ncl_refCut`, `LA_eq`, `LB_eq`**,
`ptrP_nat`, and for the grid `gridL_eq`, `grid_sq`, `grid_braid`, `grid_ker`, `ncl_grid`, `pcL_count`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.Match

namespace Cable
open TL3

@[inherit_doc] local infixr:70 " ⊚ " => TL3.mulL

/-! ### Stacking with loop bookkeeping: two more rules -/

theorem idl0_mulL {α : Type*} (n : ℕ) (y : LP α (Fin n)) : (idP n, 0) ⊚ y = y := by
  rw [idl_mulL, Nat.zero_add]

theorem mulL_idl0 {γ : Type*} (n : ℕ) (x : LP (Fin n) γ) : x ⊚ (idP n, 0) = x := by
  rw [mulL_idl, Nat.add_zero]

theorem cu_mulL_snd {α : Type*} (m i : ℕ) (hi : i ≤ m) (y : LP α (Fin m)) : (cu m i ⊚ y).2 = y.2 := by
  simp [mulL, cu, nloops_cup m i hi]

theorem mulL_ca_snd {γ : Type*} (m i : ℕ) (hi : i ≤ m) (x : LP (Fin m) γ) : (x ⊚ ca m i).2 = x.2 := by
  simp [mulL, ca, nloops_capB m i hi]

/-! ### Nests of caps and of cups -/

/-- The identity between two sizes (the identity diagram when they agree). -/
@[implicit_reducible] def idNM (N M : ℕ) : Part (Fin N) (Fin M) :=
  Setoid.ker (Sum.elim (fun j : Fin N => (j : ℕ)) (fun j : Fin M => (j : ℕ)))

theorem idNM_self (n : ℕ) : idNM n n = idP n := rfl

/-- `a` nested caps on the bottom positions `[k, k + 2a)`, innermost at the bottom. -/
noncomputable def capNest (k : ℕ) : (a N M : ℕ) → LP (Fin N) (Fin M)
  | 0, N, M => (idNM N M, 0)
  | a + 1, m + 2, M => capNest k a m M ⊚ ca m (k + a)
  | _ + 1, N, M => (idNM N M, 0)

/-- `a` nested cups on the top positions `[c, c + 2a)`, innermost on top. -/
noncomputable def cupNest (c : ℕ) : (a M N : ℕ) → LP (Fin M) (Fin N)
  | 0, M, N => (idNM M N, 0)
  | a + 1, M, m + 2 => cu m (c + a) ⊚ cupNest c a M m
  | _ + 1, M, N => (idNM M N, 0)

theorem capNest_succ (k a m M : ℕ) : capNest k (a + 1) (m + 2) M = capNest k a m M ⊚ ca m (k + a) := rfl
theorem cupNest_succ (c a M m : ℕ) : cupNest c (a + 1) M (m + 2) = cu m (c + a) ⊚ cupNest c a M m := rfl
theorem capNest_zero (k n : ℕ) : capNest k 0 n n = (idP n, 0) := rfl
theorem cupNest_zero (c n : ℕ) : cupNest c 0 n n = (idP n, 0) := rfl

/-- The outermost cap of a nest, on top. -/
theorem capNest_outer : ∀ a k m M, m + 2 = M + 2 * (a + 1) →
    capNest k (a + 1) (m + 2) M = ca M k ⊚ capNest (k + 1) a (m + 2) (M + 2)
  | 0, k, m, M, h => by
    obtain rfl : m = M := by omega
    rw [capNest_succ, capNest_zero, capNest_zero, idl_mulL, mulL_idl0]; rfl
  | a + 1, k, m, M, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [capNest_succ, capNest_outer a k m' M (by omega), mulL_assoc, capNest_succ (k + 1) a (m' + 2) (M + 2),
      show k + (a + 1) = k + 1 + a by omega]

/-- The outermost cup of a nest, at the bottom. -/
theorem cupNest_outer : ∀ a c m M, m + 2 = M + 2 * (a + 1) →
    cupNest c (a + 1) M (m + 2) = cupNest (c + 1) a (M + 2) (m + 2) ⊚ cu M c
  | 0, c, m, M, h => by
    obtain rfl : m = M := by omega
    rw [cupNest_succ, cupNest_zero, cupNest_zero, idl_mulL, mulL_idl0]; rfl
  | a + 1, c, m, M, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [cupNest_succ, cupNest_outer a c m' M (by omega), ← mulL_assoc, cupNest_succ (c + 1) a (M + 2) (m' + 2),
      show c + (a + 1) = c + 1 + a by omega]

/-- A cap nest commutes past a cup to its right. -/
theorem capNest_cup : ∀ a k j m M, m + 2 = M + 2 + 2 * a → k + 2 * a ≤ j → j ≤ m →
    capNest k a (m + 2) (M + 2) ⊚ cu m j = cu M (j - 2 * a) ⊚ capNest k a m M
  | 0, k, j, m, M, h, _, _ => by
    obtain rfl : m = M := by omega
    rw [capNest_zero, capNest_zero, idl_mulL, mulL_idl0]; simp
  | a + 1, k, j, m, M, h, hk, hj => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [capNest_outer a k (m' + 2) (M + 2) (by omega), mulL_assoc,
      capNest_cup a (k + 1) j (m' + 2) (M + 2) (by omega) (by omega) (by omega), ← mulL_assoc,
      show j - 2 * a = k + 2 + (j - 2 * a - k - 2) by omega, capcupL M k _ (by omega), mulL_assoc,
      ← capNest_outer a k m' M (by omega), show k + (j - 2 * a - k - 2) = j - 2 * (a + 1) by omega]

theorem cupNest_mulL_snd {α : Type*} [Finite α] : ∀ a c M N (X : LP α (Fin M)), N = M + 2 * a → c ≤ M →
    (cupNest c a M N ⊚ X).2 = X.2
  | 0, c, M, N, X, h, _ => by subst h; rw [cupNest_zero, idl_mulL]; simp
  | a + 1, c, M, N, X, h, hc => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [cupNest_succ, mulL_assoc, cu_mulL_snd m (c + a) (by omega), cupNest_mulL_snd a c M m X (by omega) hc]

theorem capNest_snd : ∀ a k N M, N = M + 2 * a → k ≤ M → (capNest k a N M).2 = 0
  | 0, k, N, M, h, _ => rfl
  | a + 1, k, N, M, h, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [capNest_succ, mulL_ca_snd m (k + a) (by omega), capNest_snd a k m M (by omega) hk]

/-- A cap nest on its cup nest: `a` loops. -/
theorem capNest_cupNest : ∀ a k N M, N = M + 2 * a → k ≤ M →
    capNest k a N M ⊚ cupNest k a M N = (idP M, a)
  | 0, k, N, M, h, _ => by subst h; rw [capNest_zero, cupNest_zero, idl_mulL]; rfl
  | a + 1, k, N, M, h, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [capNest_outer a k m M h, cupNest_outer a k m M h, mulL_assoc, ← mulL_assoc (capNest _ _ _ _),
      capNest_cupNest a (k + 1) (m + 2) (M + 2) (by omega) (by omega), idl_mulL]
    have := loopL M k hk
    simp only [mulL, cu, ca] at this ⊢
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by omega⟩

/-! ### The cabled all-`e` grid -/

/-- The `e`-diagram at position `l` (joins `l, l + 1`), no loop. -/
noncomputable def eLP (m l : ℕ) : LP (Fin (m + 2)) (Fin (m + 2)) := cu m l ⊚ ca m l

/-- A row `e_{k+b} ⋯ e_{k+1}` (mirror of `sOverR`). -/
noncomputable def rowL (m k : ℕ) : ℕ → LP (Fin (m + 2)) (Fin (m + 2))
  | 0 => (idP (m + 2), 0)
  | b + 1 => eLP m (k + b) ⊚ rowL m k b

/-- The grid of `a` rows of `b` (mirror of `XabR`). -/
noncomputable def gridL (m k b : ℕ) : ℕ → LP (Fin (m + 2)) (Fin (m + 2))
  | 0 => (idP (m + 2), 0)
  | a + 1 => gridL m k b a ⊚ rowL m (k + a) b

/-- A row is one cup over one cap, with no loop. -/
theorem rowL_eq (m : ℕ) : ∀ b k, k + b ≤ m → rowL m k (b + 1) = cu m (k + b) ⊚ ca m k
  | 0, k, _ => by rw [rowL, rowL, mulL_idl0]; rfl
  | b + 1, k, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [rowL, rowL_eq (m' + 1) b k (by omega), eLP, mulL_assoc, ← mulL_assoc (ca _ _),
      show k + (b + 1) = k + b + 1 by omega, zagL m' (k + b) (by omega), idl_mulL]
    rfl

/-- **The partial grid** is a cup nest over a cap nest. -/
theorem gridL_eq (m k n : ℕ) (hk : k + 2 * n ≤ m + 2) : ∀ a M, a ≤ n → m + 2 = M + 2 * a →
    gridL m k n a = cupNest (k + n - a) a M (m + 2) ⊚ capNest k a (m + 2) M
  | 0, M, _, h => by
    obtain rfl : M = m + 2 := by omega
    rw [gridL, cupNest_zero, capNest_zero, idl_mulL]; rfl
  | a + 1, M, ha, h => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [gridL, gridL_eq m k (n' + 1) hk a (M + 2) (by omega) (by omega),
      rowL_eq m n' (k + a) (by omega), mulL_assoc, ← mulL_assoc (capNest _ _ _ _),
      capNest_cup a k (k + a + n') m M (by omega) (by omega) (by omega), mulL_assoc, ← mulL_assoc (cupNest _ _ _ _),
      show k + (n' + 1) - a = k + (n' + 1) - (a + 1) + 1 by omega,
      show k + a + n' - 2 * a = k + (n' + 1) - (a + 1) by omega,
      ← cupNest_outer a _ m M (by omega), ← capNest_succ]

/-- **The cabled all-`e` grid** `G` (the all-`e` smoothing of the `n`-cable of one crossing, strands `[k, k + 2n)`)
is the nest of `n` cups over the nest of `n` caps; it closes no loop, and `G ∘ G = G` closes exactly `n` loops. -/
theorem grid_sq (m k n M : ℕ) (hM : m + 2 = M + 2 * n) (hk : k ≤ M) :
    (gridL m k n n).2 = 0 ∧ comp (gridL m k n n).1 (gridL m k n n).1 = (gridL m k n n).1 ∧
      nloops (gridL m k n n).1 (gridL m k n n).1 = n := by
  have hG := gridL_eq m k n (by omega) n M le_rfl hM
  rw [Nat.add_sub_cancel] at hG
  have h0 : (gridL m k n n).2 = 0 := by
    rw [hG, cupNest_mulL_snd n k M (m + 2) _ hM hk, capNest_snd n k (m + 2) M hM hk]
  have hsq : gridL m k n n ⊚ gridL m k n n = ((gridL m k n n).1, n) := by
    conv_lhs => rw [hG]
    rw [mulL_assoc, ← mulL_assoc (capNest _ _ _ _), capNest_cupNest n k (m + 2) M hM hk, idl_mulL]
    have e := cupNest_mulL_snd n k M (m + 2) ((capNest k n (m + 2) M).1, n + (capNest k n (m + 2) M).2) hM hk
    rw [hG]
    ext
    · rfl
    · rw [e, capNest_snd n k (m + 2) M hM hk]; rfl
  refine ⟨h0, ?_, ?_⟩
  · exact congrArg Prod.fst hsq
  · have := congrArg Prod.snd hsq
    simp only [mulL, h0] at this; omega


/-! ### Nested zigzags: the TL₃ relation `G₁ G₂ G₁ = G₁` -/

/-- A cap commutes past a cup nest to its right. -/
theorem cap_cupNest : ∀ a i c M m, m = M + 2 * a → i + 2 ≤ c → c ≤ M + 2 →
    ca m i ⊚ cupNest c a (M + 2) (m + 2) = cupNest (c - 2) a M m ⊚ ca M i
  | 0, i, c, M, m, h, _, _ => by
    subst h; rw [cupNest_zero, cupNest_zero, mulL_idl0, idl_mulL]; rfl
  | a + 1, i, c, M, m, h, hi, hc => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [cupNest_succ, ← mulL_assoc, show c + a = i + 2 + (c + a - i - 2) by omega, capcupL m' i _ (by omega),
      mulL_assoc, cap_cupNest a i c M m' (by omega) hi hc, ← mulL_assoc, cupNest_succ,
      show i + (c + a - i - 2) = c - 2 + a by omega]

/-- A cup nest to the right of a cap nest, half a nest over: the nested zigzag is the identity, no loop. -/
theorem capNest_cupNest_zig : ∀ a k N M, N = M + 2 * a → k + a ≤ M →
    capNest k a N M ⊚ cupNest (k + a) a M N = (idP M, 0)
  | 0, k, N, M, h, _ => by subst h; rw [capNest_zero, cupNest_zero, idl_mulL]; rfl
  | a + 1, k, N, M, h, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [capNest_succ, cupNest_outer a _ m _ h, mulL_assoc, ← mulL_assoc (ca _ _),
      show k + (a + 1) + 1 = k + a + 2 by omega,
      cap_cupNest a (k + a) (k + a + 2) (M' + 1) m (by omega) le_rfl (by omega), Nat.add_sub_cancel,
      mulL_assoc, ← mulL_assoc (capNest _ _ _ _), capNest_cupNest_zig a k m (M' + 1) (by omega) (by omega),
      show k + (a + 1) = k + a + 1 by omega, zigL M' (k + a) (by omega), idl0_mulL]

/-- A cap commutes past a cup nest to its left. -/
theorem cupNest_cap : ∀ a i c M m, m = M + 2 * a → c + 2 * a ≤ i → i ≤ m →
    ca m i ⊚ cupNest c a (M + 2) (m + 2) = cupNest c a M m ⊚ ca M (i - 2 * a)
  | 0, i, c, M, m, h, _, _ => by
    subst h; rw [cupNest_zero, cupNest_zero, mulL_idl0, idl_mulL]; simp
  | a + 1, i, c, M, m, h, hi, hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have hcc : ca (m' + 2) i ⊚ cu (m' + 2) (c + a) = cu m' (c + a) ⊚ ca m' (i - 2) := by
      obtain ⟨t, rfl⟩ : ∃ t, i = c + a + 2 + t := ⟨i - 2 - (c + a), by omega⟩
      have e := cap_cup_comp m' (c + a) t (by omega)
      have e2 := cap_cup_nloops m' (c + a) t (by omega)
      rw [show c + a + 2 + t - 2 = c + a + t by omega]
      simp only [mulL, cu, ca, e, e2, nloops_cup m' (c + a) (by omega)]
    rw [cupNest_succ, ← mulL_assoc, hcc, mulL_assoc,
      cupNest_cap a (i - 2) c M m' (by omega) (by omega) (by omega), ← mulL_assoc, cupNest_succ,
      show i - 2 - 2 * a = i - 2 * (a + 1) by omega]

/-- The mirror nested zigzag: a cap nest half a nest to the right of a cup nest. -/
theorem capNest_cupNest_zag : ∀ a k N M, N = M + 2 * a → k + a ≤ M →
    capNest (k + a) a N M ⊚ cupNest k a M N = (idP M, 0)
  | 0, k, N, M, h, _ => by subst h; rw [capNest_zero, cupNest_zero, idl_mulL]; rfl
  | a + 1, k, N, M, h, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [capNest_succ, cupNest_outer a _ m _ h, mulL_assoc, ← mulL_assoc (ca _ _),
      cupNest_cap a (k + (a + 1) + a) (k + 1) (M' + 1) m (by omega) (by omega) (by omega),
      mulL_assoc, ← mulL_assoc (capNest _ _ _ _),
      show k + (a + 1) = k + 1 + a by omega, capNest_cupNest_zag a (k + 1) m (M' + 1) (by omega) (by omega),
      show k + 1 + a + a - 2 * a = k + 1 by omega, zagL M' k (by omega), idl0_mulL]

/-- **The TL₃ relation for the cabled grids**: on `3n` strands, `G₁ ∘ G₂ ∘ G₁ = G₁` and `G₂ ∘ G₁ ∘ G₂ = G₂`,
no loop (with the loop counts of the grids themselves, which are `0`). -/
theorem grid_braid (m n : ℕ) (hm : m + 2 = n + 2 * n) :
    gridL m 0 n n ⊚ gridL m n n n ⊚ gridL m 0 n n = gridL m 0 n n ∧
      gridL m n n n ⊚ gridL m 0 n n ⊚ gridL m n n n = gridL m n n n := by
  have h1 := gridL_eq m 0 n (by omega) n n le_rfl hm
  have h2 := gridL_eq m n n (by omega) n n le_rfl hm
  rw [Nat.add_sub_cancel] at h1 h2
  have z1 := capNest_cupNest_zig n 0 (m + 2) n hm (by omega)
  have z2 := capNest_cupNest_zag n 0 (m + 2) n hm (by omega)
  rw [Nat.zero_add] at z1 z2
  rw [h1, h2]
  constructor
  · rw [mulL_assoc, mulL_assoc, ← mulL_assoc (capNest 0 _ _ _), z1, idl0_mulL, ← mulL_assoc (capNest n _ _ _), z2,
      idl0_mulL]
  · rw [mulL_assoc, mulL_assoc, ← mulL_assoc (capNest n _ _ _), z2, idl0_mulL, ← mulL_assoc (capNest 0 _ _ _), z1,
      idl0_mulL]


/-! ### The explicit kernel of the grid -/

/-- Labels of a nest on `[k, k + 2n)` at position `p`: a through strand is labelled by its position on the other
side (`inl`), an arc by its depth `q < n` (`inr`, outermost `0`). -/
def arcL (k n p : ℕ) : ℕ ⊕ ℕ :=
  if p < k then Sum.inl p else if p < k + 2 * n then Sum.inr (if p < k + n then p - k else k + 2 * n - 1 - p)
  else Sum.inl (p - 2 * n)

/-- The labelling of a cup nest (bottom points are through strands). -/
def cupLab (c a : ℕ) {M N : ℕ} : Fin M ⊕ Fin N → ℕ ⊕ ℕ
  | Sum.inl j => Sum.inl j
  | Sum.inr p => arcL c a p

theorem ker_comp_inj {V L L' : Type*} (φ : L → L') (hφ : Function.Injective φ) (f : V → L) :
    Setoid.ker (φ ∘ f) = Setoid.ker f := by
  ext u w
  show φ (f u) = φ (f w) ↔ f u = f w
  exact hφ.eq_iff

/-- The relabelling from the new nest to "old nest plus a fresh cup". -/
def nestφ (a : ℕ) : ℕ ⊕ ℕ → (ℕ ⊕ ℕ) ⊕ Unit :=
  Sum.elim (fun j => Sum.inl (Sum.inl j)) (fun q => if q = a then Sum.inr () else Sum.inl (Sum.inr q))

theorem nestφ_inj (a : ℕ) : Function.Injective (nestφ a) := by
  rintro (x | x) (y | y) h <;> simp only [nestφ, Sum.elim_inl, Sum.elim_inr] at h <;>
    first | (split_ifs at h <;> simp_all) | simp_all

/-- **The kernel of a cup nest.** -/
theorem cupNest_ker : ∀ a c M N, N = M + 2 * a → c ≤ M →
    (cupNest c a M N).1 = Setoid.ker (cupLab c a (M := M) (N := N))
  | 0, c, M, N, h, _ => by
    obtain rfl : N = M := by omega
    rw [cupNest_zero, idP, ← ker_comp_inj Sum.inl Sum.inl_injective]
    apply ker_congr
    rintro (j | ⟨p, hp⟩)
    · rfl
    · simp only [Function.comp_apply, idL, Sum.elim_inr, cupLab, arcL]
      split_ifs <;> first | rfl | omega
  | a + 1, c, M, N, h, hc => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    have hi : c + a ≤ m := by omega
    rw [cupNest_succ, show (cu m (c + a) ⊚ cupNest c a M m).1 = comp (cupP m (c + a)) (cupNest c a M m).1 from rfl,
      cupNest_ker a c M m (by omega) hc, comp_cup_ker m (c + a) hi, ← ker_comp_inj _ (nestφ_inj a)]
    apply ker_congr
    rintro (j | ⟨p, hp⟩)
    · rfl
    · by_cases h1 : p < c + a
      · rw [Function.comp_apply, cupπ_lt m (c + a) hi p hp h1]
        simp only [Function.comp_apply, Sum.map_inl, cupLab, arcL]
        split_ifs <;> simp only [nestφ, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> first | rfl | omega
      by_cases h2 : p < c + a + 2
      · rw [Function.comp_apply, cupπ_mid m (c + a) hi p hp ⟨by omega, h2⟩]
        simp only [Function.comp_apply, Sum.map_inr, cupLab, arcL]
        split_ifs <;> simp only [nestφ, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> first | rfl | omega
      · rw [Function.comp_apply, cupπ_ge m (c + a) hi p hp (by omega)]
        simp only [Function.comp_apply, Sum.map_inl, cupLab, arcL]
        split_ifs <;> simp only [nestφ, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;>
          first | rfl | omega | (simp only [Sum.inl.injEq, Sum.inr.injEq]; omega)

/-- A cap nest is the mirror image of the cup nest. -/
theorem capNest_dual : ∀ a k N M, N = M + 2 * a → (capNest k a N M).1 = dual (cupNest k a M N).1
  | 0, k, N, M, _ => by
    ext u w; rcases u with u | u <;> rcases w with w | w <;> exact Iff.rfl
  | a + 1, k, N, M, h => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [capNest_succ, cupNest_succ,
      show (capNest k a m M ⊚ ca m (k + a)).1 = comp (capNest k a m M).1 (capP m (k + a)) from rfl,
      show (cu m (k + a) ⊚ cupNest k a M m).1 = comp (cupP m (k + a)) (cupNest k a M m).1 from rfl,
      capNest_dual a k m M (by omega), ← dual_cupP, ← dual_comp]

/-- The grid labelling: through strands by their position on the middle level (`inl`), bottom arcs
`inr (false, q)`, top arcs `inr (true, q)` (`q` the depth, outermost `0`). -/
def gLab (k n : ℕ) {N : ℕ} : Fin N ⊕ Fin N → ℕ ⊕ (Bool × ℕ)
  | Sum.inl p => Sum.map id (fun q => (false, q)) (arcL k n p)
  | Sum.inr p => Sum.map id (fun q => (true, q)) (arcL k n p)

theorem arcL_lt (k n p : ℕ) (h : p < k) : arcL k n p = Sum.inl p := by simp [arcL, h]
theorem arcL_hi (k n p : ℕ) (h : k + 2 * n ≤ p) : arcL k n p = Sum.inl (p - 2 * n) := by
  simp only [arcL]; split_ifs <;> first | rfl | omega
theorem arcL_mid (k n p : ℕ) (h1 : k ≤ p) (h2 : p < k + 2 * n) :
    arcL k n (k + (if p < k + n then p - k else k + 2 * n - 1 - p)) = arcL k n p := by
  simp only [arcL]; split_ifs <;> first | rfl | (congr 1; omega)

/-- **The nest of cups over the nest of caps is the kernel of `gLab`, closing no loop.** -/
theorem comp_nest_ker (k n M N : ℕ) (hN : N = M + 2 * n) (hk : k ≤ M) (hN0 : 0 < N) :
    comp (Setoid.ker (cupLab k n (M := M) (N := N))) (Setoid.ker (cupLab k n ∘ Sum.swap)) =
      Setoid.ker (gLab k n (N := N)) := by
  let tag : Bool → ℕ ⊕ ℕ → ℕ ⊕ (Bool × ℕ) := fun b => Sum.map id (fun q => (b, q))
  let h : Fin N ⊕ Fin M ⊕ Fin N → ℕ ⊕ (Bool × ℕ) :=
    Sum.elim (fun p => tag false (arcL k n p)) (Sum.elim (fun j => Sum.inl (j : ℕ)) (fun p => tag true (arcL k n p)))
  let rep : ℕ ⊕ (Bool × ℕ) → Fin N ⊕ Fin M ⊕ Fin N := fun l =>
    match l with
    | Sum.inl j => if hj : j < M then Sum.inr (Sum.inl ⟨j, hj⟩) else Sum.inl ⟨0, hN0⟩
    | Sum.inr (b, q) =>
        if hq : k + q < N then (if b then Sum.inr (Sum.inr ⟨k + q, hq⟩) else Sum.inl ⟨k + q, hq⟩)
        else Sum.inl ⟨0, hN0⟩
  set G := glue (Setoid.ker (cupLab k n (M := M) (N := N))) (Setoid.ker (cupLab k n ∘ Sum.swap))
  have hg : G = Setoid.ker h := by
    refine glue_eq_ker _ _ h (tag false) (tag true) ?_ ?_ rep ?_
    · funext v; rcases v with p | j <;> rfl
    · funext v; rcases v with j | p <;> rfl
    · rintro (⟨p, hp⟩ | ⟨j, hj⟩ | ⟨p, hp⟩)
      · by_cases h1 : p < k
        · have e : h (Sum.inl ⟨p, hp⟩) = Sum.inl p := by simp [h, tag, arcL_lt k n p h1]
          rw [e]; show G _ (if hj : p < M then _ else _); rw [dif_pos (by omega)]
          exact step_y (u := (Sum.inl ⟨p, hp⟩ : Fin N ⊕ Fin M)) (w := Sum.inr ⟨p, by omega⟩)
            (show arcL k n p = Sum.inl p from arcL_lt k n p h1)
        by_cases h2 : p < k + 2 * n
        · obtain ⟨q, hq, hqn⟩ : ∃ q, (if p < k + n then p - k else k + 2 * n - 1 - p) = q ∧ q < n :=
            ⟨_, rfl, by split_ifs <;> omega⟩
          have e : h (Sum.inl ⟨p, hp⟩) = Sum.inr (false, q) := by
            simp only [h, tag, Sum.elim_inl, arcL, h1, h2, if_false, if_true, Sum.map_inr, hq]
          have ha : arcL k n p = arcL k n (k + q) := by rw [← hq, arcL_mid k n p (by omega) h2]
          rw [e]; show G _ (if hq' : k + q < N then (if false = true then _ else _) else _)
          rw [dif_pos (by omega), if_neg Bool.false_ne_true]
          exact step_y (u := (Sum.inl ⟨p, hp⟩ : Fin N ⊕ Fin M)) (w := Sum.inl ⟨k + q, by omega⟩) ha
        · have e : h (Sum.inl ⟨p, hp⟩) = Sum.inl (p - 2 * n) := by
            simp [h, tag, arcL_hi k n p (by omega)]
          rw [e]; show G _ (if hj : p - 2 * n < M then _ else _); rw [dif_pos (by omega)]
          exact step_y (u := (Sum.inl ⟨p, hp⟩ : Fin N ⊕ Fin M)) (w := Sum.inr ⟨p - 2 * n, by omega⟩)
            (show arcL k n p = Sum.inl (p - 2 * n) from arcL_hi k n p (by omega))
      · show G _ (if hj' : j < M then _ else _); rw [dif_pos hj]
      · by_cases h1 : p < k
        · have e : h (Sum.inr (Sum.inr ⟨p, hp⟩)) = Sum.inl p := by simp [h, tag, arcL_lt k n p h1]
          rw [e]; show G _ (if hj : p < M then _ else _); rw [dif_pos (by omega)]
          exact step_x (u := (Sum.inr ⟨p, hp⟩ : Fin M ⊕ Fin N)) (w := Sum.inl ⟨p, by omega⟩)
            (show arcL k n p = Sum.inl p from arcL_lt k n p h1)
        by_cases h2 : p < k + 2 * n
        · obtain ⟨q, hq, hqn⟩ : ∃ q, (if p < k + n then p - k else k + 2 * n - 1 - p) = q ∧ q < n :=
            ⟨_, rfl, by split_ifs <;> omega⟩
          have e : h (Sum.inr (Sum.inr ⟨p, hp⟩)) = Sum.inr (true, q) := by
            simp only [h, tag, Sum.elim_inr, arcL, h1, h2, if_false, if_true, Sum.map_inr, hq]
          have ha : arcL k n p = arcL k n (k + q) := by rw [← hq, arcL_mid k n p (by omega) h2]
          rw [e]; show G _ (if hq' : k + q < N then (if true = true then _ else _) else _)
          rw [dif_pos (by omega), if_pos rfl]
          exact step_x (u := (Sum.inr ⟨p, hp⟩ : Fin M ⊕ Fin N)) (w := Sum.inr ⟨k + q, by omega⟩) ha
        · have e : h (Sum.inr (Sum.inr ⟨p, hp⟩)) = Sum.inl (p - 2 * n) := by
            simp [h, tag, arcL_hi k n p (by omega)]
          rw [e]; show G _ (if hj : p - 2 * n < M then _ else _); rw [dif_pos (by omega)]
          exact step_x (u := (Sum.inr ⟨p, hp⟩ : Fin M ⊕ Fin N)) (w := Sum.inl ⟨p - 2 * n, by omega⟩)
            (show arcL k n p = Sum.inl (p - 2 * n) from arcL_hi k n p (by omega))
  rw [comp_eq_ker _ _ h hg]
  apply ker_congr
  rintro (p | p) <;> rfl

/-- **The kernel of the cabled all-`e` grid** on `[k, k + 2n)`: nested caps at the bottom, nested cups on top,
through strands elsewhere. -/
theorem grid_ker (m k n M : ℕ) (hM : m + 2 = M + 2 * n) (hk : k ≤ M) :
    (gridL m k n n).1 = Setoid.ker (gLab k n (N := m + 2)) := by
  have hG := gridL_eq m k n (by omega) n M le_rfl hM
  rw [Nat.add_sub_cancel] at hG
  rw [hG, show (cupNest k n M (m + 2) ⊚ capNest k n (m + 2) M).1 =
      comp (cupNest k n M (m + 2)).1 (capNest k n (m + 2) M).1 from rfl,
    capNest_dual n k (m + 2) M hM, cupNest_ker n k M (m + 2) hM hk]
  exact comp_nest_ker k n M (m + 2) hM hk (by omega)


/-! ### Closure counts: the partial closure keeps loops + circles, and the grid closes to `M + n` circles -/

/-- The partial closure of the last strand, with loop bookkeeping (mirror of `pcR`). -/
noncomputable def pcLP {m : ℕ} (z : LP (Fin (m + 1)) (Fin (m + 1))) : LP (Fin m) (Fin m) :=
  ca m m ⊚ ((wrP z.1, z.2) ⊚ cu m m)

/-- **A partial closure keeps `loops + closure circles`.** -/
theorem pcL_count {m : ℕ} (z : LP (Fin (m + 1)) (Fin (m + 1))) :
    (pcLP z).2 + ncl (pcLP z).1 = z.2 + ncl z.1 := by
  have hc := cyclic (capP m m) (comp (wrP z.1) (cupP m m))
  have ha := nloops_assoc (wrP z.1) (cupP m m) (capP m m)
  have ht := tr_wr_e_count m z.1
  rw [nloops_cup m m le_rfl] at ha
  rw [comp_assoc'] at hc
  simp only [pcLP, mulL, cu, ca]
  omega

theorem ncl_idP : ∀ M : ℕ, ncl (idP M) = M
  | 0 => ncl_idP_zero
  | M + 1 => by rw [← wrP_idP, ncl_wrP, ncl_idP M]

/-- **The closure of the grid has `M + n` circles** (`2n` on `3n` strands). -/
theorem ncl_grid (m k n M : ℕ) (hM : m + 2 = M + 2 * n) (hk : k ≤ M) :
    ncl (gridL m k n n).1 = M + n := by
  have hG := gridL_eq m k n (by omega) n M le_rfl hM
  rw [Nat.add_sub_cancel] at hG
  have h0 := (grid_sq m k n M hM hk).1
  have hcc := capNest_cupNest n k (m + 2) M hM hk
  have hc := cyclic (cupNest k n M (m + 2)).1 (capNest k n (m + 2) M).1
  have e1 : (gridL m k n n).1 = comp (cupNest k n M (m + 2)).1 (capNest k n (m + 2) M).1 := by rw [hG]; rfl
  have e2 : nloops (cupNest k n M (m + 2)).1 (capNest k n (m + 2) M).1 = 0 := by
    have : (gridL m k n n).2 = _ := congrArg Prod.snd hG
    simp only [mulL] at this; omega
  have e3 : comp (capNest k n (m + 2) M).1 (cupNest k n M (m + 2)).1 = idP M := congrArg Prod.fst hcc
  have e4 : nloops (capNest k n (m + 2) M).1 (cupNest k n M (m + 2)).1 = n := by
    have := congrArg Prod.snd hcc
    simp only [mulL] at this
    rw [capNest_snd n k (m + 2) M hM hk] at this
    have h5 : (cupNest k n M (m + 2)).2 = 0 := by
      have := cupNest_mulL_snd n k M (m + 2) ((idP M, 0) : LP (Fin M) (Fin M)) hM hk
      rw [mulL_idl0] at this; exact this
    omega
  rw [e1]; rw [e2, e3, e4, ncl_idP] at hc; omega

/-! ### Closure counts through the cut -/

/-- The partial closure with loop bookkeeping is `pcP`, adding the loops `pcL` closes. -/
theorem pcLP_eq {m : ℕ} (z : LP (Fin (m + 1)) (Fin (m + 1))) : pcLP z = (pcP z.1, z.2 + pcL z.1) := by
  simp only [pcLP, mulL, ca, cu, pcP, pcL, Prod.mk.injEq, true_and]
  omega

/-- Closing the last strand: the loops closed plus the circles of the closure of the result are the circles of
the closure. -/
theorem pcL_add_ncl {m : ℕ} (A : Part (Fin (m + 1)) (Fin (m + 1))) : pcL A + ncl (pcP A) = ncl A := by
  have h := pcL_count ((A, 0) : LP (Fin (m + 1)) (Fin (m + 1)))
  rw [pcLP_eq] at h
  simp only [Nat.zero_add] at h
  exact h

theorem pcIterL_add_ncl {m : ℕ} :
    ∀ (k : ℕ) (A : Part (Fin (m + k)) (Fin (m + k))), pcIterL k A + ncl (pcIterP k A) = ncl A
  | 0, A => by simp [pcIterL, pcIterP]
  | k + 1, A => by
    have h1 := pcIterL_add_ncl k (pcP A)
    have h2 := pcL_add_ncl (m := m + k) A
    simp only [pcIterL, pcIterP]
    omega

/-- **The cut keeps circles.**  The loops the cut closes plus the circles of the closure of the cut reference are
the circles of the closure. -/
theorem cutL_add_ncl (n : ℕ) (A : Part (Fin (n + n + n)) (Fin (n + n + n))) :
    cutL n A + ncl (cutP n A) = ncl A := by
  have h1 := pcIterL_add_ncl (m := n + n) n A
  have h2 := pcIterL_add_ncl (m := n) n (pcIterP (m := n + n) n A)
  simp only [cutL, cutP]
  omega


/-! ### The references of a mismatched letter are the grid -/

/-- The reference of `sOverR` for a letter whose sign is not `dir` is a row of `e`'s, with its loops. -/
theorem sOver_row {dir pos : Bool} (hp : pos ≠ dir) (m k : ℕ) : ∀ c, k + c ≤ m + 1 →
    ((sOverRef dir pos (m + 2) k c, sOverL dir pos (m + 2) k c) : LP (Fin (m + 2)) (Fin (m + 2))) = rowL m k c
  | 0, _ => rfl
  | c + 1, h => by
    have hx : xRef dir pos (m + 2) (k + c + 1) = (eLP m (k + c)).1 := by
      simp only [xRef, if_neg hp, eRef, if_pos (show k + c ≤ m by omega)]; rfl
    have hl : (eLP m (k + c)).2 = 0 := by
      simp [eLP, mulL, cu, ca, nloops_cup m (k + c) (by omega)]
    rw [rowL, ← sOver_row hp m k c (by omega)]
    simp only [sOverRef, sOverL, mulL, hx, hl, Prod.mk.injEq, true_and]
    omega

/-- The reference of `XabR` for a letter whose sign is not `dir` is the grid, with its loops. -/
theorem Xab_grid {dir pos : Bool} (hp : pos ≠ dir) (m k c : ℕ) : ∀ a, k + a + c ≤ m + 2 →
    ((XabRef dir pos (m + 2) k c a, XabL dir pos (m + 2) k c a) : LP (Fin (m + 2)) (Fin (m + 2))) = gridL m k c a
  | 0, _ => rfl
  | a + 1, h => by
    rw [gridL, ← Xab_grid hp m k c a (by omega), ← sOver_row hp m (k + a) c (by omega)]
    rfl

/-- The reference of the cabled crossing of a letter whose sign is not `dir`: the nest of `n` cups over the nest of
`n` caps at the letter's position, closing no loop. -/
theorem crossLP_ne {dir : Bool} (n : ℕ) {l : ℤ} (h : decide (0 < l) ≠ dir) :
    ((crossRef dir n l, crossL dir n l) : LP (Fin (n + n + n)) (Fin (n + n + n))) =
      cupNest (if l.natAbs = 2 then n else 0) n n (n + n + n) ⊚
        capNest (if l.natAbs = 2 then n else 0) n (n + n + n) n := by
  have key : ∀ N (k : ℕ), N = n + n + n → k ≤ n →
      ((XabRef dir (decide (0 < l)) N k n n, XabL dir (decide (0 < l)) N k n n) : LP (Fin N) (Fin N)) =
        cupNest k n n N ⊚ capNest k n N n := by
    intro N k hN hk
    rcases N with _ | _ | m
    · obtain rfl : n = 0 := by omega
      rw [cupNest_zero, capNest_zero, idl_mulL]; rfl
    · omega
    · rw [Xab_grid h m k n n (by omega), gridL_eq m k n (by omega) n n le_rfl (by omega), Nat.add_sub_cancel]
  exact key _ _ rfl (by split_ifs <;> omega)

/-! ### The cabled states of the automaton -/

/-- The `n`-cable of a state of the automaton, with no loop: the identity on `3n` strands, or the nest of `n` cups
at position `n i` over the nest of `n` caps at position `n j` (for `e i j`). -/
noncomputable def cabL (n : ℕ) : TL3 → LP (Fin (n + n + n)) (Fin (n + n + n))
  | TL3.one => (idP _, 0)
  | TL3.e i j => cupNest (n * i) n n (n + n + n) ⊚ capNest (n * j) n (n + n + n) n

theorem mul_fin_le (n : ℕ) (i : Fin 2) : n * (i : ℕ) ≤ n := by
  have := i.isLt
  calc n * (i : ℕ) ≤ n * 1 := Nat.mul_le_mul_left n (by omega)
    _ = n := Nat.mul_one n

theorem cabL_snd (n : ℕ) (s : TL3) : (cabL n s).2 = 0 := by
  cases s with
  | one => rfl
  | e i j =>
    rw [cabL, cupNest_mulL_snd n _ n _ _ (by omega) (mul_fin_le n i),
      capNest_snd n _ _ n (by omega) (mul_fin_le n j)]

/-- A cap nest over a cup nest, at positions `n j` and `n k` on `3n` strands: `n` loops when `j = k`, a nested
zigzag otherwise. -/
theorem capNest_cupNest_fin (n : ℕ) (j k : Fin 2) :
    capNest (n * j) n (n + n + n) n ⊚ cupNest (n * k) n n (n + n + n) = (idP n, if j = k then n else 0) := by
  have hN : n + n + n = n + 2 * n := by omega
  have hj := j.isLt
  have hk := k.isLt
  rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega) with h1 | h1 <;>
    rcases (show (k : ℕ) = 0 ∨ (k : ℕ) = 1 by omega) with h2 | h2
  · rw [h1, h2, if_pos (Fin.ext (h1.trans h2.symm)), Nat.mul_zero]
    exact capNest_cupNest n 0 _ n hN (Nat.zero_le _)
  · rw [h1, h2, if_neg (fun h => by rw [h] at h1; omega), Nat.mul_zero, Nat.mul_one]
    have z := capNest_cupNest_zig n 0 _ n hN (by omega)
    rwa [Nat.zero_add] at z
  · rw [h1, h2, if_neg (fun h => by rw [h] at h1; omega), Nat.mul_zero, Nat.mul_one]
    have z := capNest_cupNest_zag n 0 _ n hN (by omega)
    rwa [Nat.zero_add] at z
  · rw [h1, h2, if_pos (Fin.ext (h1.trans h2.symm)), Nat.mul_one]
    exact capNest_cupNest n n _ n hN le_rfl

/-- **The product table with `n`-fold loops.**  Stacking the `n`-cables of two states gives the `n`-cable of their
product, and closes `n` times the loops the table records. -/
theorem cabL_mul (n : ℕ) (x y : TL3) :
    cabL n x ⊚ cabL n y = ((cabL n (TL3.mul x y).1).1, n * (TL3.mul x y).2) := by
  cases x with
  | one =>
    rw [cabL, idl_mulL, cabL_snd]
    simp [TL3.mul]
  | e i j =>
    cases y with
    | one =>
      rw [show cabL n TL3.one = (idP _, 0) from rfl, mulL_idl, cabL_snd]
      simp [TL3.mul]
    | e k l =>
      simp only [cabL]
      rw [mulL_assoc, ← mulL_assoc (capNest _ _ _ _), capNest_cupNest_fin, idl_mulL]
      refine Prod.ext rfl ?_
      rw [cupNest_mulL_snd n _ n _ _ (by omega) (mul_fin_le n i), capNest_snd n _ _ n (by omega) (mul_fin_le n l)]
      simp only [TL3.mul]
      split_ifs <;> simp

/-- Adding loops to the upper factor of a stacking adds them to the result. -/
theorem mulL_shift {α β γ : Type*} (x : LP β γ) (y : LP α β) (a : ℕ) :
    (x.1, x.2 + a) ⊚ y = ((x ⊚ y).1, (x ⊚ y).2 + a) := by
  simp only [mulL, Prod.mk.injEq, true_and]; omega

/-! ### Closing the last strand of a reachable picture -/

/-- Closing the last strand of a diagram with possibly different ends (`pcP` is the square case). -/
@[implicit_reducible] noncomputable def ptrP {a b : ℕ} (Z : Part (Fin (a + 1)) (Fin (b + 1))) :
    Part (Fin a) (Fin b) :=
  comp (capP b b) (comp (wrP Z) (cupP a a))

theorem pcP_eq_ptrP {m : ℕ} (A : Part (Fin (m + 1)) (Fin (m + 1))) : pcP A = ptrP A := rfl

/-- A cap on the two added strands slides under a reachable diagram. -/
theorem capP_wr2 {a b : ℕ} {x : Part (Fin a) (Fin b)} (hx : Reach a b x) :
    comp (capP b b) (wrP (wrP x)) = comp x (capP a a) := by
  induction hx with
  | id => rw [wrP_idP, wrP_idP, comp_idP, idP_comp]
  | @cup m i hi p _ ih =>
    rw [← wrP_comp, ← wrP_comp, wrP_cupP _ i hi, wrP_cupP _ i (by omega), ← comp_assoc']
    have h := cap_cup_comp m i (m - i) (by omega)
    rw [show i + 2 + (m - i) = m + 2 by omega, show i + (m - i) = m by omega] at h
    rw [h, comp_assoc', ih, comp_assoc']
  | @cap m i hi p _ ih =>
    rw [← wrP_comp, ← wrP_comp, wrP_capP _ i hi, wrP_capP _ i (by omega), ← comp_assoc']
    have h := cap_cap_comp m i (m - i) (by omega)
    rw [show i + 2 + (m - i) = m + 2 by omega, show i + (m - i) = m by omega] at h
    rw [← h, comp_assoc', ih, comp_assoc']

/-- A cup on the two added strands slides over a reachable diagram. -/
theorem wr2_cupP {a b : ℕ} {y : Part (Fin a) (Fin b)} (hy : Reach a b y) :
    comp (wrP (wrP y)) (cupP a a) = comp (cupP b b) y := by
  induction hy with
  | id => rw [wrP_idP, wrP_idP, comp_idP, idP_comp]
  | @cup m i hi p _ ih =>
    rw [← wrP_comp, ← wrP_comp, wrP_cupP _ i hi, wrP_cupP _ i (by omega), comp_assoc', ih, ← comp_assoc']
    have h := cup_cup_comp m i (m - i) (by omega)
    rw [show i + 2 + (m - i) = m + 2 by omega, show i + (m - i) = m by omega] at h
    rw [← h, comp_assoc']
  | @cap m i hi p _ ih =>
    rw [← wrP_comp, ← wrP_comp, wrP_capP _ i hi, wrP_capP _ i (by omega), comp_assoc', ih, ← comp_assoc']
    have h := cup_cap_comp m i (m - i) (by omega)
    rw [show i + 2 + (m - i) = m + 2 by omega, show i + (m - i) = m by omega] at h
    rw [h, comp_assoc']

/-- **Naturality of the closing**: reachable diagrams on the kept strands come out of it. -/
theorem ptrP_nat {a a' b b' : ℕ} {x : Part (Fin b') (Fin b)} {y : Part (Fin a) (Fin a')}
    (hx : Reach b' b x) (hy : Reach a a' y) (Z : Part (Fin (a' + 1)) (Fin (b' + 1))) :
    ptrP (comp (wrP x) (comp Z (wrP y))) = comp x (comp (ptrP Z) y) := by
  simp only [ptrP, ← wrP_comp, comp_assoc']
  rw [← comp_assoc' (capP b b), capP_wr2 hx, wr2_cupP hy]
  simp only [comp_assoc']

/-- Closing a through strand. -/
theorem ptrP_wrP {a b : ℕ} {x : Part (Fin a) (Fin b)} (hx : Reach a b x) : ptrP (wrP x) = x := by
  rw [ptrP, wr2_cupP hx, ← comp_assoc', loop_comp b b le_rfl, idP_comp]


/-! ### Nests are reachable and extend by a through strand -/

theorem reach_capNest : ∀ a k N M, N = M + 2 * a → k ≤ M → Reach N M (capNest k a N M).1
  | 0, k, N, M, h, _ => by
    obtain rfl : N = M := by omega
    exact Reach.id _
  | a + 1, k, N, M, h, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [capNest_succ]
    exact (reach_capNest a k m M (by omega) hk).comp' (admissible_reach.cap m (k + a) (by omega))

theorem reach_cupNest : ∀ a c M N, N = M + 2 * a → c ≤ M → Reach M N (cupNest c a M N).1
  | 0, c, M, N, h, _ => by
    obtain rfl : N = M := by omega
    exact Reach.id _
  | a + 1, c, M, N, h, hc => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [cupNest_succ]
    exact Reach.cup (c + a) (by omega) (reach_cupNest a c M m (by omega) hc)

theorem wrP_capNest : ∀ a k N M, N = M + 2 * a → k ≤ M →
    wrP (capNest k a N M).1 = (capNest k a (N + 1) (M + 1)).1
  | 0, k, N, M, h, _ => by
    obtain rfl : N = M := by omega
    exact wrP_idP _
  | a + 1, k, N, M, h, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    show wrP (comp (capNest k a m M).1 (capP m (k + a))) = (capNest k (a + 1) (m + 1 + 2) (M + 1)).1
    rw [capNest_succ, ← wrP_comp, wrP_capNest a k m M (by omega) hk, wrP_capP m (k + a) (by omega)]
    rfl

theorem wrP_cupNest : ∀ a c M N, N = M + 2 * a → c ≤ M →
    wrP (cupNest c a M N).1 = (cupNest c a (M + 1) (N + 1)).1
  | 0, c, M, N, h, _ => by
    obtain rfl : N = M := by omega
    exact wrP_idP _
  | a + 1, c, M, N, h, hc => by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    show wrP (comp (cupP m (c + a)) (cupNest c a M m).1) = (cupNest c (a + 1) (M + 1) (m + 1 + 2)).1
    rw [cupNest_succ, ← wrP_comp, wrP_cupNest a c M m (by omega) hc, wrP_cupP m (c + a) (by omega)]
    rfl


/-! ### A pair of nests: closing a through strand, closing the outer arcs -/

/-- Through strands on `[0, t)`, the nest of `a` cups over the nest of `a` caps on `[t, t + 2a)`, and through
strands to the right (`K` middle strands, `N = K + 2a`). -/
@[implicit_reducible] noncomputable def nestP (t a K N : ℕ) : Part (Fin N) (Fin N) :=
  comp (cupNest t a K N).1 (capNest t a N K).1

theorem nestP_zero (t N : ℕ) : nestP t 0 N N = idP N := idP_comp N (idP N)

theorem reach_nestP (t a K N : ℕ) (hN : N = K + 2 * a) (ht : t ≤ K) : Reach N N (nestP t a K N) :=
  (reach_cupNest a t K N hN ht).comp' (reach_capNest a t N K hN ht)

theorem pcP_idP (m : ℕ) : pcP (idP (m + 1)) = idP m := by
  rw [← wrP_idP, pcP_eq_ptrP, ptrP_wrP (Reach.id m)]

theorem pcIterP_idP : ∀ k M : ℕ, pcIterP (m := M) k (idP (M + k)) = idP M
  | 0, M => rfl
  | k + 1, M => by
    show pcIterP k (pcP (idP (M + k + 1))) = idP M
    rw [pcP_idP, pcIterP_idP k M]

/-- Closing a through strand on the right of a pair of nests. -/
theorem pcP_through (t a K N : ℕ) (hN : N = K + 2 * a) (ht : t ≤ K) :
    pcP (m := N) (nestP t a (K + 1) (N + 1)) = nestP t a K N := by
  rw [nestP, ← wrP_cupNest a t K N hN ht, ← wrP_capNest a t N K hN ht, wrP_comp, pcP_eq_ptrP]
  exact ptrP_wrP (reach_nestP t a K N hN ht)

theorem pcIterP_through : ∀ k t a K M : ℕ, M = K + 2 * a → t ≤ K →
    pcIterP (m := M) k (nestP t a (K + k) (M + k)) = nestP t a K M
  | 0, t, a, K, M, _, _ => rfl
  | k + 1, t, a, K, M, hM, ht => by
    show pcIterP k (pcP (nestP t a (K + k + 1) (M + k + 1))) = _
    rw [pcP_through t a (K + k) (M + k) (by omega) (by omega)]
    exact pcIterP_through k t a K M hM ht

/-- Closing the last strand of a cup over a cap is the identity (the two zigzags). -/
theorem ptrP_e (t : ℕ) : ptrP (a := t + 1) (b := t + 1) (comp (cupP t t) (capP t t)) = idP (t + 1) := by
  rw [ptrP, ← wrP_comp, wrP_cupP t t le_rfl, wrP_capP t t le_rfl]
  simp only [comp_assoc']
  rw [← comp_assoc' (capP (t + 1) (t + 1)), zag_comp t t le_rfl, zig_comp t t le_rfl, idP_comp]

/-- Closing the last strand of a pair of nests with nothing on its right: its outer arcs become a through
strand. -/
theorem pcP_nest (t b N : ℕ) (hN : N = t + 2 * b + 1) :
    pcP (m := N) (nestP t (b + 1) t (N + 1)) = nestP (t + 1) b (t + 1) N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have e1 : (capNest t (b + 1) (m + 2) t).1 = comp (capP t t) (wrP (capNest (t + 1) b (m + 1) (t + 1)).1) := by
    rw [capNest_outer b t m t (by omega), wrP_capNest b (t + 1) (m + 1) (t + 1) (by omega) le_rfl]; rfl
  have e2 : (cupNest t (b + 1) t (m + 2)).1 = comp (wrP (cupNest (t + 1) b (t + 1) (m + 1)).1) (cupP t t) := by
    rw [cupNest_outer b t m t (by omega), wrP_cupNest b (t + 1) (t + 1) (m + 1) (by omega) le_rfl]; rfl
  show pcP (comp (cupNest t (b + 1) t (m + 2)).1 (capNest t (b + 1) (m + 2) t).1) = _
  rw [e1, e2, comp_assoc', ← comp_assoc' (cupP t t), pcP_eq_ptrP,
    ptrP_nat (reach_cupNest b (t + 1) (t + 1) (m + 1) (by omega) le_rfl)
      (reach_capNest b (t + 1) (m + 1) (t + 1) (by omega) le_rfl), ptrP_e, idP_comp]
  rfl

theorem pcIterP_nest : ∀ k t a M : ℕ, M = t + k + 2 * a →
    pcIterP (m := M) k (nestP t (a + k) t (M + k)) = nestP (t + k) a (t + k) M
  | 0, t, a, M, _ => rfl
  | k + 1, t, a, M, hM => by
    show pcIterP k (pcP (nestP t (a + k + 1) t (M + k + 1))) = _
    rw [pcP_nest t (a + k) (M + k) (by omega), pcIterP_nest k (t + 1) a M (by omega),
      show t + 1 + k = t + (k + 1) by omega]


/-! ### The mixed state: the cap nest slides to the middle -/

/-- The cup nest of `n` arcs on `[0, 2n)` with `p` middle strands, over: through strands on `[0, p)`, a nest of `q`
caps on `[p, K)` (`K = p + 2q`) and a nest of `p` caps on `[K, N)` (`N = K + 2p`). -/
@[implicit_reducible] noncomputable def slideP (n p q K N : ℕ) : Part (Fin N) (Fin N) :=
  comp (cupNest 0 n p N).1 (comp (capNest p q K p).1 (capNest K p N K).1)

/-- Closing the last strand of the middle part: the cap joins the last through strand to the nest's outer arc. -/
theorem ptrP_mid (p q K : ℕ) (hK : K = p + 2 * q) :
    ptrP (a := K + 2) (b := p) (comp (capNest (p + 1) q (K + 1) (p + 1)).1 (capP (K + 1) (K + 1))) =
      (capNest p (q + 1) (K + 2) p).1 := by
  rw [ptrP, ← wrP_comp, wrP_capP (K + 1) (K + 1) le_rfl, wrP_capNest q (p + 1) (K + 1) (p + 1) (by omega) le_rfl,
    comp_assoc']
  have hz : comp (capP (K + 1 + 1) (K + 1)) (cupP (K + 2) (K + 2)) = idP (K + 2) := zig_comp (K + 1) (K + 1) le_rfl
  rw [hz, comp_idP, capNest_outer q p K p (by omega)]
  rfl

theorem pcP_slide (n p q K N : ℕ) (hK : K = p + 2 * q) (hN : N = K + 2 * p + 2) (hn : n = p + q + 1) :
    pcP (m := N) (slideP n (p + 1) q (K + 1) (N + 1)) = slideP n p (q + 1) (K + 2) N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have eU : (cupNest 0 n (p + 1) (m + 1 + 1)).1 = wrP (cupNest 0 n p (m + 1)).1 :=
    (wrP_cupNest n 0 p (m + 1) (by omega) (Nat.zero_le _)).symm
  have eR : (capNest (K + 1) (p + 1) (m + 2) (K + 1)).1 =
      comp (capP (K + 1) (K + 1)) (wrP (capNest (K + 2) p (m + 1) (K + 2)).1) := by
    rw [capNest_outer p (K + 1) m (K + 1) (by omega), wrP_capNest p (K + 2) (m + 1) (K + 2) (by omega) le_rfl]; rfl
  show pcP (comp (cupNest 0 n (p + 1) (m + 1 + 1)).1
    (comp (capNest (p + 1) q (K + 1) (p + 1)).1 (capNest (K + 1) (p + 1) (m + 2) (K + 1)).1)) = _
  rw [eU, eR, ← comp_assoc' (capNest (p + 1) q (K + 1) (p + 1)).1 (capP (K + 1) (K + 1)), pcP_eq_ptrP,
    ptrP_nat (reach_cupNest n 0 p (m + 1) (by omega) (Nat.zero_le _))
      (reach_capNest p (K + 2) (m + 1) (K + 2) (by omega) le_rfl), ptrP_mid p q K hK]
  rfl

theorem pcIterP_slide (n : ℕ) : ∀ k p q K M K₂ : ℕ, K = p + 2 * q → M = K + 2 * p + 2 * k → n = p + q + k →
    K₂ = K + 2 * k → pcIterP (m := M) k (slideP n (p + k) q (K + k) (M + k)) = slideP n p (q + k) K₂ M
  | 0, p, q, K, M, K₂, _, _, _, h2 => by obtain rfl : K₂ = K := by omega
                                         rfl
  | k + 1, p, q, K, M, K₂, hK, hM, hn, h2 => by
    show pcIterP k (pcP (slideP n (p + k + 1) q (K + k + 1) (M + k + 1))) = _
    rw [pcP_slide n (p + k) q (K + k) (M + k) (by omega) (by omega) (by omega), show K + k + 2 = K + 2 + k by omega,
      pcIterP_slide n k p (q + 1) (K + 2) M K₂ (by omega) (by omega) (by omega) (by omega),
      show q + 1 + k = q + (k + 1) by omega]

/-! ### Mirror images -/

theorem dual_pcP {m : ℕ} (A : Part (Fin (m + 1)) (Fin (m + 1))) : dual (pcP A) = pcP (dual A) := by
  rw [pcP, dual_comp, dual_comp, dual_cupP, dual_capP, dual_wrP, comp_assoc']
  rfl

theorem dual_pcIterP {m : ℕ} : ∀ (k : ℕ) (A : Part (Fin (m + k)) (Fin (m + k))),
    dual (pcIterP k A) = pcIterP k (dual A)
  | 0, A => rfl
  | k + 1, A => by
    show dual (pcIterP k (pcP A)) = pcIterP k (pcP (dual A))
    rw [dual_pcIterP k, dual_pcP]

theorem dual_cutP (n : ℕ) (A : Part (Fin (n + n + n)) (Fin (n + n + n))) : dual (cutP n A) = cutP n (dual A) := by
  rw [cutP, cutP, dual_pcIterP, dual_pcIterP]


/-! ### The cut of each cabled state -/

theorem cutP_nestP_00 (n : ℕ) : cutP n (nestP 0 n n (n + n + n)) = idP n := by
  have h1 := pcIterP_through n 0 n 0 (n + n) (by omega) le_rfl
  have h2 := pcIterP_nest n 0 0 n (by omega)
  simp only [Nat.zero_add] at h1 h2
  rw [cutP, h1, h2, nestP_zero]

theorem cutP_nestP_11 (n : ℕ) : cutP n (nestP n n n (n + n + n)) = idP n := by
  have h1 := pcIterP_nest n n 0 (n + n) (by omega)
  simp only [Nat.zero_add] at h1
  rw [cutP, h1, nestP_zero, pcIterP_idP]

theorem cutP_01 (n : ℕ) :
    cutP n (comp (cupNest 0 n n (n + n + n)).1 (capNest n n (n + n + n) n).1) = idP n := by
  have e : comp (cupNest 0 n n (n + n + n)).1 (capNest n n (n + n + n) n).1 = slideP n n 0 n (n + n + n) := by
    rw [slideP, show (capNest n 0 n n).1 = idP n from rfl, idP_comp]
  have e' : slideP n 0 n (n + n) (n + n) = nestP 0 n 0 (n + n) := by
    rw [slideP, show (capNest (n + n) 0 (n + n) (n + n)).1 = idP (n + n) from rfl, comp_idP]; rfl
  have h1 := pcIterP_slide n n 0 0 0 (n + n) (n + n) (by omega) (by omega) (by omega) (by omega)
  have h2 := pcIterP_nest n 0 0 n (by omega)
  simp only [Nat.zero_add] at h1 h2
  rw [e, cutP, h1, e', h2, nestP_zero]

theorem cutP_10 (n : ℕ) :
    cutP n (comp (cupNest n n n (n + n + n)).1 (capNest 0 n (n + n + n) n).1) = idP n := by
  have hN : n + n + n = n + 2 * n := by omega
  have e : comp (cupNest n n n (n + n + n)).1 (capNest 0 n (n + n + n) n).1 =
      dual (comp (cupNest 0 n n (n + n + n)).1 (capNest n n (n + n + n) n).1) := by
    rw [dual_comp, capNest_dual n n (n + n + n) n hN, dual_dual, capNest_dual n 0 (n + n + n) n hN]
  rw [e, ← dual_cutP, cutP_01, dual_idP]

end Cable

open Cable TL3

@[inherit_doc] local infixr:70 " ⊚ " => TL3.mulL

/-- The `n`-cable of a state of the automaton, as a diagram on `3n` strands. -/
@[implicit_reducible] noncomputable def cabP (n : ℕ) (s : TL3) : Part (Fin (n + n + n)) (Fin (n + n + n)) :=
  (cabL n s).1

/-- **The reference of one cabled letter** is the `n`-cable of the letter's smoothing, and closes no loop. -/
theorem crossLP_eq (dir : Bool) (n : ℕ) (l : ℤ) :
    ((crossRef dir n l, crossL dir n l) : LP (Fin (n + n + n)) (Fin (n + n + n))) = cabL n (letter dir l) := by
  by_cases h : decide (0 < l) = dir
  · rw [crossRef_self n h, crossL_self n h, letter, if_pos h]; rfl
  · rw [crossLP_ne n h, letter, if_neg h, cabL, gap]
    by_cases hl : l.natAbs = 2
    · simp only [hl, if_true, Fin.val_one, Nat.mul_one]
    · simp only [hl, if_false, Fin.val_zero, Nat.mul_zero]

/-- **The stacked references at colour `n`.**  The all-A (`dir = true`) or all-B (`dir = false`) reference of the
`n`-cabled braid is the `n`-cable of the automaton's state, and the loops closed while stacking it are `n` times the
automaton's count.  At `n = 1` this is `cable_spec`. -/
theorem cableLP_eq (dir : Bool) (n : ℕ) :
    ∀ w : List ℤ, ((cableRef dir n w, cableL dir n w) : LP (Fin (n + n + n)) (Fin (n + n + n))) =
      (cabP n (run dir w).1, n * (run dir w).2)
  | [] => by simp [cableRef, cableL, run_nil, cabP, cabL]
  | l :: w => by
    have ih := cableLP_eq dir n w
    have e1 : ((cableRef dir n (l :: w), cableL dir n (l :: w)) : LP (Fin (n + n + n)) (Fin (n + n + n))) =
        (cableRef dir n w, cableL dir n w) ⊚ (crossRef dir n l, crossL dir n l) := by
      simp only [cableRef, cableL, mulL]
    have e2 : ((cabP n (run dir w).1, n * (run dir w).2) : LP (Fin (n + n + n)) (Fin (n + n + n))) =
        ((cabL n (run dir w).1).1, (cabL n (run dir w).1).2 + n * (run dir w).2) := by
      rw [cabL_snd, Nat.zero_add]; rfl
    rw [e1, ih, crossLP_eq, e2, mulL_shift, cabL_mul, run_cons, step]
    simp only [cabP, Prod.mk.injEq, true_and]
    ring

/-- **The cabling of the references** (`refCable` of `LeBand.lean`): the reference of the `n`-cabled braid is the
`n`-cable of the automaton's state, and it closes `n` times the loops of the automaton. -/
theorem refCable_spec (dir : Bool) (n : ℕ) (w : List ℤ) :
    refCable dir n w = cabP n (run dir w).1 ∧ cableL dir n w = n * (run dir w).2 := by
  have h := cableLP_eq dir n w
  simp only [Prod.mk.injEq] at h
  exact h

/-- `LA` through the automaton: `n` times the automaton's loops, plus the loops the cut closes on the `n`-cable of
its final state. -/
theorem LA_eq_cab (w : List ℤ) (n : ℕ) : LA w n = n * (run true w).2 + cutL n (cabP n (run true w).1) := by
  obtain ⟨h1, h2⟩ := refCable_spec true n w
  rw [LA_eq_loops, h1, h2]

/-- `LB` through the automaton. -/
theorem LB_eq_cab (w : List ℤ) (n : ℕ) : LB w n = n * (run false w).2 + cutL n (cabP n (run false w).1) := by
  obtain ⟨h1, h2⟩ := refCable_spec false n w
  rw [LB_eq_loops, h1, h2]

/-- The closure of the `n`-cable of a state has `n` times as many circles as the closure of the state. -/
theorem ncl_cabP (n : ℕ) (s : TL3) : ncl (cabP n s) = n * TL3.cl s := by
  cases s with
  | one => simp only [cabP, cabL, TL3.cl, Cable.ncl_idP]; ring
  | e i j =>
    have hN : n + n + n = n + 2 * n := by omega
    have h0 := cabL_snd n (TL3.e i j)
    have hcc := capNest_cupNest_fin n j i
    have hc := cyclic (cupNest (n * i) n n (n + n + n)).1 (capNest (n * j) n (n + n + n) n).1
    have hcu : (cupNest (n * i) n n (n + n + n)).2 = 0 := by
      have := cupNest_mulL_snd n (n * i) n (n + n + n) ((idP n, 0) : LP (Fin n) (Fin n)) hN (mul_fin_le n i)
      rw [mulL_idl0] at this; exact this
    have hca := capNest_snd n (n * j) (n + n + n) n hN (mul_fin_le n j)
    simp only [cabL, mulL, Prod.mk.injEq] at h0 hcc
    rw [hcc.1, Cable.ncl_idP] at hc
    simp only [cabP, cabL, mulL, TL3.cl]
    by_cases hij : i = j
    · rw [if_pos hij.symm] at hcc; rw [if_pos hij]; omega
    · rw [if_neg (Ne.symm hij)] at hcc; rw [if_neg hij]; omega

/-- **`LA` against the circles of the all-A state.**  The loop total `LA w n` and the circles of the closure of the
cut all-A reference add up to `n · sA w`. -/
theorem LA_add_ncl (w : List ℤ) (n : ℕ) : LA w n + ncl (refCut true n w) = n * sA w := by
  have h := Cable.cutL_add_ncl n (cabP n (run true w).1)
  rw [ncl_cabP] at h
  rw [LA_eq_cab, refCut, (refCable_spec true n w).1, sA, stateCircles]
  rw [Nat.mul_add]; omega

/-- **`LB` against the circles of the all-B state.** -/
theorem LB_add_ncl (w : List ℤ) (n : ℕ) : LB w n + ncl (refCut false n w) = n * sB w := by
  have h := Cable.cutL_add_ncl n (cabP n (run false w).1)
  rw [ncl_cabP] at h
  rw [LB_eq_cab, refCut, (refCable_spec false n w).1, sB, stateCircles]
  rw [Nat.mul_add]; omega

/-- **The cut of a cabled state is the identity.**  Closing the last `2n` of the `3n` strands of the `n`-cable of
any state of the automaton leaves the identity on `n` strands. -/
theorem cutP_cabP (n : ℕ) (s : TL3) : cutP n (cabP n s) = idP n := by
  cases s with
  | one =>
    show pcIterP (m := n) n (pcIterP (m := n + n) n (idP (n + n + n))) = idP n
    rw [pcIterP_idP, pcIterP_idP]
  | e i j =>
    show cutP n (comp (cupNest (n * i) n n (n + n + n)).1 (capNest (n * j) n (n + n + n) n).1) = idP n
    have hi := i.isLt
    have hj := j.isLt
    rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h1 | h1 <;>
      rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega) with h2 | h2 <;>
      simp only [h1, h2, Nat.mul_zero, Nat.mul_one]
    · exact cutP_nestP_00 n
    · exact cutP_01 n
    · exact cutP_10 n
    · exact cutP_nestP_11 n

/-- The cut reference of the cabled braid closes to `n` circles. -/
theorem ncl_refCut (dir : Bool) (n : ℕ) (w : List ℤ) : ncl (refCut dir n w) = n := by
  rw [refCut, (refCable_spec dir n w).1, cutP_cabP, Cable.ncl_idP]

/-- **The cabling lemma, all-A side**: `LA w n = n · (sA w − 1)`. -/
theorem LA_eq (w : List ℤ) (n : ℕ) : LA w n = n * (sA w - 1) := by
  have h := LA_add_ncl w n
  rw [ncl_refCut] at h
  rw [Nat.mul_sub_one]; omega

/-- **The cabling lemma, all-B side**: `LB w n = n · (sB w − 1)`. -/
theorem LB_eq (w : List ℤ) (n : ℕ) : LB w n = n * (sB w - 1) := by
  have h := LB_add_ncl w n
  rw [ncl_refCut] at h
  rw [Nat.mul_sub_one]; omega

end JonesRec.Recon

#print axioms JonesRec.Recon.refCable_spec
#print axioms JonesRec.Recon.cableLP_eq
#print axioms JonesRec.Recon.crossLP_eq
#print axioms JonesRec.Recon.Cable.cabL_mul
#print axioms JonesRec.Recon.LA_eq_cab
#print axioms JonesRec.Recon.LB_eq_cab
#print axioms JonesRec.Recon.ncl_cabP
#print axioms JonesRec.Recon.LA_add_ncl
#print axioms JonesRec.Recon.LB_add_ncl
#print axioms JonesRec.Recon.Cable.cutL_add_ncl
#print axioms JonesRec.Recon.Cable.gridL_eq
#print axioms JonesRec.Recon.Cable.grid_sq
#print axioms JonesRec.Recon.Cable.grid_braid
#print axioms JonesRec.Recon.Cable.grid_ker
#print axioms JonesRec.Recon.Cable.pcL_count
#print axioms JonesRec.Recon.Cable.ncl_grid
#print axioms JonesRec.Recon.LA_eq
#print axioms JonesRec.Recon.LB_eq
#print axioms JonesRec.Recon.cutP_cabP
#print axioms JonesRec.Recon.ncl_refCut
#print axioms JonesRec.Recon.Cable.ptrP_nat
