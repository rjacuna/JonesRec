import JonesRec.Recon.Le.BandM
import JonesRec.Recon.Le.StatesP
import JonesRec.Recon.Plat.Integrality

/-!
# Le's band with its centre for a plat

`BandM.lean` proves Le's degree bound with its centre for the polynomial `jonesPolyM k w n` of a Markov closure.
This file proves it for `jonesPolyP P n`, the polynomial of a plat `P` on `2b` strands with any non-crossing cup
and cap pairings (`Recon/Plat/Integrality.lean`).  There `jonesPolyP` is the framing `μ_n^{−wr}`, with
`wr = platWrithe P`, times the cut of the cabled word `cableWR (platWord P)` on the `2b` cables, where
`platWord P = P.word ++ Eword P` is the braid followed by the cabled cup–caps `E j` of the pairings
(`Recon/Plat/Word.lean`).  So the proof is `BandM.lean`'s with one more kind of letter.

**Layer (L-a): the band up to two loop totals** (`jonesPolyP_supportedIn_LA`).  For every plat (`IsPlat P`) and
every colour `n`, every exponent of `jonesPolyP P n` lies in
`[−|w| n² − 2·LBP P n − wr (n² + 2n), |w| n² + 2·LAP P n − wr (n² + 2n)]`, with `w = P.word` (the crossings only).
The cabled cup–cap is `Good` with offset `0` (`good_EcabMR`): the nested cups and caps are stacks of the generators
`cup`, `cap`, with the nests `cupNest`, `capNest` of `LeCable.lean` as references (`good_cupsGR`, `good_capsGR`), the
cast `conjHR` keeps `Good` (`Good.conjHR`), and the cup nest over the cap nest is the reference of a cabled crossing
smoothed to `e`, which closes no loop (`Xab_nest`, from `Xab_grid` and `gridL_eq`).  With `good_crossRM` for the
crossings, the cabled word is `Good` with offset `n²` per crossing plus twice the loops of its reference
`cableRefW` (`good_cableWR`), and `good_cutRM` of `BandM.lean` closes the last `2b − 1` cables.  `LAP P n` (`LBP`) is
the number of loops closed while stacking the all-A (all-B) reference and cutting it.

**Layer (L-b): the loop totals** (`LAP_eq`, `LBP_eq`).  `LAP P n = n (platSA P − 1)` and
`LBP P n = n (platSB P − 1)`, with the circle counts `platSA`, `platSB` of `StatesP.lean`.  No correction for the
cup–caps.  Four steps:
* **The cable** (`cableRefW_cab`, `LW_add`).  The reference of a cup–cap letter is the `n`-cable of `e_j`
  (`XabRef_cab`), so, as in `BandM.lean`, the level-`n` reference is the `n`-cable of the level-`1` reference
  `cableRef1W`, and the loop total plus `n` is `n` times the loops and closure circles of the level-`1` reference.
* **Level one is the automaton** (`isPairing_runW`, `stateCirclesW_eq`).  `ArcM.runW` stacks the smoothed word, a
  cup–cap `E j` being the cap–cup pair `capBelow` at the ends of strands `j − 1`, `j`; so `stateCirclesW` counts the
  loops and closure circles of the level-`1` reference (`LW_eq`).
* **The block** (`platBlock`, `eBlockOK_Eword`).  At level one the cup–cap word `ewordPlan0 bot top` is the cups of
  the plan `bot` over the caps of the plan `top`, with no loop (`EwLP_ewordPlan0`, the partition mirror of
  `cupsOfK_comp_capsOfK`: a cup moves right through `e` by a zigzag, `cu_move`, `ca_move`, and passes `e` on its
  right by far commutation, `cu_zero_EwLP`).  The cups of a plan join the strands `c` and `planPartner plan c`
  (`cupsLK_rel`, `capsLK_rel`), and the cup plan of a non-crossing pairing pairs as the pairing
  (`partner_eq_planPartner` of `Recon/Plat/Merge.lean`).  So the arc system of `Eword P` pairs its bottom ends as
  the caps `P.top` and its top ends as the cups `P.bot`, and closes no loop.
* **The trace closure is the plat closure** (`trace_closure_eq_plat`, `stateCirclesW_platWord`).  Stacking the
  smoothed braid below such a block and closing all strands one at a time counts the circles of the smoothed plat
  closure: the braid keeps the bottom ends related to the plat state and leaves the top ends alone (`runT_rel`);
  closing strand `i` joins the cup pair whose larger end is `i` (`close_rel`, through the relabelling `psi`); and
  the count does not depend on the order or the orientation of the pairs joined (`closeP_perm`, `closeP_key`, from
  the commutation of joins of disjoint pairs, `join_comm_fst`, `join_comm_snd`).

**The window** (`jonesPolyP_supportedIn_le`).  `leHiP P n = |w| n² + 2n (platSA P − 1) − wr (n² + 2n)` and
`leLoP P n = −|w| n² − 2n (platSB P − 1) − wr (n² + 2n)` are computable, and `jonesPolyP P n` is supported in
`[leLoP P n, leHiP P n]` for every plat.  On a nested plat they are the Markov window: `leHiP (Plat.ofBraid (k + 1)
w) n = leHiM k w n`, `leLoP (Plat.ofBraid (k + 1) w) n = leLoM k w n` (`leHiP_ofBraid`, `leLoP_ofBraid`, from
`platSA_ofBraid`, `platSB_ofBraid`, `platWrithe_ofBraid`).  The window was compared with the stored plat runs by a
script outside the library before the proof: every stored coefficient lies in it.

Nothing here needs `P` to be a knot.  The decidable check `EBlockOK P E` (the `e`-word `E` realises the block of `P`)
holds for `E = Eword P` on every plat (`eBlockOK_Eword`).

Mathlib supplies `List.Perm`, `Setoid.le_comap_map`, `Set.ncard` and `grind` (the pairing arithmetic of
`join_comm_fst`, `join_comm_snd`).  From this project: `Good`, `UpTo`, `DownTo`, `xRef`, `eRef`, `XabRef`, `XabL`
(`LeBand.lean`); `cupNest`, `capNest`, `Xab_grid`, `gridL_eq`, `cu`, `ca`, `mulL`, `zigL`, `zagL`, `capcupR`
(`LeCable.lean`, `TL3States.lean`); `cup_cup_comp`, `comp_cup` (`TL/Match`); `cab`, `XabRef_cab`
(`CableFunctor.lean`); `good_crossRM`, `good_cutRM`, `cutLM_add_ncl`, `ncl_cutPM_cab`, `ArcM.IsPairing`,
`isPairing_eRef`, `closeN_eq_ncl`, `comp_capB_iff`, `leHiM`, `leLoM` (`BandM.lean`); `platSA`, `platSB`, `ArcP`,
`partner_of_mem`, `pairFlat_perm_of_isNCPairing` (`StatesP.lean`); `ewordPlan0`, `Eword`, `platWord`, `Letter`,
`ValidW` (`Recon/Plat/Word.lean`); `planPartner`, `partner_eq_planPartner` (`Recon/Plat/Merge.lean`); `cableWR`,
`cupsGR`, `capsGR`, `EcabMR`, `frameZP`, `jonesPolyP` (`Recon/Plat/Integrality.lean`); `cupPlan`, `partner`,
`platWrithe` (`Engine/Plat/Data.lean`).  Headlines: `jonesPolyP_supportedIn_LA`, `LAP_eq`, `LBP_eq`,
`jonesPolyP_supportedIn_le`, `leHiP_ofBraid`, `leLoP_ofBraid`; also `good_cableWR`, `platBlock`, `eBlockOK_Eword`,
`trace_closure_eq_plat`, `stateCirclesW_platWord`.
-/

namespace JonesRec.Recon.Le
open JonesRec.TLC JonesRec.TLC.Match JonesRec.Recon LaurentPolynomial TL3 Cable
open Function hiding comp

@[inherit_doc] local infixr:70 " ⊚ " => TL3.mulL

/-! ### The cabled cup–cap is `Good` -/

/-- The nested cups `cupsGR` are `Good`, with the cup nest `cupNest` of `LeCable.lean` as reference. -/
theorem good_cupsGR (dir : Bool) (C q : ℕ) (hq : q ≤ C) : ∀ m,
    Good dir (cupsGR δZ C q m) (2 * ((cupNest q m C (C + 2 * m)).2 : ℤ)) (cupNest q m C (C + 2 * m)).1
  | 0 => (Good.one C).congr (by show (0 : ℤ) = 2 * ((0 : ℕ) : ℤ); simp) rfl
  | m + 1 => by
    have e : cupNest q (m + 1) C (C + 2 * (m + 1)) = cu (C + 2 * m) (q + m) ⊚ cupNest q m C (C + 2 * m) := rfl
    rw [e]
    exact ((Good.cup (C + 2 * m) (q + m) (by omega)).stack (good_cupsGR dir C q hq m)).congr
      (by simp only [mulL, cu]; push_cast; ring) rfl

/-- The nested caps `capsGR` are `Good`, with the cap nest `capNest` of `LeCable.lean` as reference. -/
theorem good_capsGR (dir : Bool) (C q : ℕ) (hq : q ≤ C) : ∀ m,
    Good dir (capsGR δZ C q m) (2 * ((capNest q m (C + 2 * m) C).2 : ℤ)) (capNest q m (C + 2 * m) C).1
  | 0 => (Good.one C).congr (by show (0 : ℤ) = 2 * ((0 : ℕ) : ℤ); simp) rfl
  | m + 1 => by
    have e : capNest q (m + 1) (C + 2 * (m + 1)) C = capNest q m (C + 2 * m) C ⊚ ca (C + 2 * m) (q + m) := rfl
    rw [e]
    exact ((good_capsGR dir C q hq m).stack (Good.cap (C + 2 * m) (q + m) (by omega))).congr
      (by simp only [mulL, ca]; push_cast; ring) rfl

/-- The cabled cup–cap is the nest of `n` cups over the nest of `n` caps, which is the reference of a cabled
crossing whose smoothing is `e` (`Xab_grid`, `gridL_eq`). -/
theorem Xab_nest {dir pos : Bool} (hp : pos ≠ dir) (C q n : ℕ) (hq : q ≤ C) : ∀ M', M' = C + 2 * n →
    ((XabRef dir pos M' q n n, XabL dir pos M' q n n) : LP (Fin M') (Fin M')) =
      cupNest q n C M' ⊚ capNest q n M' C := by
  intro M' hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : M' = C := by omega
    show ((idP M', 0) : LP (Fin M') (Fin M')) = cupNest q 0 M' M' ⊚ capNest q 0 M' M'
    rw [cupNest_zero, capNest_zero, idl_mulL]
    rfl
  · obtain ⟨M, rfl⟩ : ∃ M, M' = M + 2 := ⟨M' - 2, by omega⟩
    rw [Xab_grid hp M q n n (by omega), gridL_eq M q n (by omega) n C le_rfl (by omega), Nat.add_sub_cancel]

theorem XabRef_cast {dir pos : Bool} {N N' : ℕ} (h : N = N') (k c a : ℕ) :
    XabRef dir pos N' k c a = relab (finCongr h.symm) (finCongr h.symm) (XabRef dir pos N k c a) := by
  subst h; rw [relab_finCongr_rfl]

/-- Conjugating by a cast keeps `Good`, with the relabelled reference. -/
theorem Good.conjHR {dir : Bool} {a b : ℕ} (h : a = b) {X : NCDiag a a →₀ ℤ[T;T⁻¹]} {c : ℤ}
    {A : Part (Fin a) (Fin a)} (hX : Good dir X c A) :
    Good dir (JonesRec.Recon.conjHR δZ h X) c (relab (finCongr h.symm) (finCongr h.symm) A) := by
  subst h
  rw [relab_finCongr_rfl]
  have e : JonesRec.Recon.conjHR δZ rfl X =
      JonesRec.Recon.compR δZ (oneR a) (JonesRec.Recon.compR δZ X (oneR a)) := rfl
  rw [e]
  exact ((Good.one a).stack (hX.stack (Good.one a))).congr
    (by simp [comp_idP, nloops_idP_right, nloops_idP_left]) (by rw [comp_idP, idP_comp])

/-- **The cabled cup–cap `E_j` on `k + 1` cables is `Good`**, with offset `0` and, as reference, the reference
of a cabled crossing of the cables `j, j + 1` smoothed to `e`. -/
theorem good_EcabMR (dir : Bool) (n k j : ℕ) (hj : 1 ≤ j ∧ j ≤ k) :
    Good dir (EcabMR δZ n k j) 0 (XabRef dir (!dir) (NS n k) (n * (j - 1)) n n) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hq : n * (j - 1) ≤ n * k := Nat.mul_le_mul_left n (by omega)
  have hx := Xab_nest (dir := dir) (pos := !dir) (by cases dir <;> decide) (n * k) (n * (j - 1)) n hq _ rfl
  have h0 : XabL dir (!dir) (n * k + 2 * n) (n * (j - 1)) n n = 0 := by
    have := congrArg Prod.snd hx
    simp only at this
    rw [this, cupNest_mulL_snd n _ (n * k) _ _ rfl hq, capNest_snd n _ _ (n * k) rfl hq]
  have hE : Good dir (EcabR δZ (n * k) (n * (j - 1)) n) 0 (XabRef dir (!dir) (n * k + 2 * n) (n * (j - 1)) n n) := by
    have := (good_cupsGR dir (n * k) (n * (j - 1)) hq n).stack (good_capsGR dir (n * k) (n * (j - 1)) hq n)
    have e1 := congrArg Prod.fst hx
    simp only at e1
    rw [e1]
    refine this.congr ?_ rfl
    have h2 := congrArg Prod.snd hx
    simp only [mulL] at h2
    rw [h0] at h2
    have : ((cupNest (n * (j - 1)) n (n * k) (n * k + 2 * n)).2 : ℤ) +
        ((capNest (n * (j - 1)) n (n * k + 2 * n) (n * k)).2 : ℤ) +
        (nloops (cupNest (n * (j - 1)) n (n * k) (n * k + 2 * n)).1
          (capNest (n * (j - 1)) n (n * k + 2 * n) (n * k)).1 : ℤ) = 0 := by exact_mod_cast h2.symm
    linarith
  rw [XabRef_cast (TLCat.NS_succ_eq n k)]
  exact Good.conjHR _ hE

/-! ### The references of the cabled plat word -/

/-- The reference of a letter of the cabled plat word on `N` strands: for a crossing, the reference `crossRefM` of
the cabled crossing; for a cup–cap `E j`, the reference of a cabled crossing of the cables `j, j + 1` smoothed to
`e` (the cup nest over the cap nest). -/
@[implicit_reducible] noncomputable def letterRef (dir : Bool) (N n : ℕ) : Letter → Part (Fin N) (Fin N)
  | .X l => crossRefM dir N n l
  | .E j => XabRef dir (!dir) N (n * (j - 1)) n n

/-- The loops closed inside the reference of a letter (none for a cup–cap). -/
noncomputable def letterL (dir : Bool) (N n : ℕ) : Letter → ℕ
  | .X l => crossLM dir N n l
  | .E _ => 0

/-- `1` for a crossing, `0` for a cup–cap. -/
def isXw : Letter → ℕ
  | .X _ => 1
  | .E _ => 0

/-- The number of crossings of a word. -/
def nX (w : List Letter) : ℕ := (w.map isXw).sum

theorem nX_cons (a : Letter) (w : List Letter) : nX (a :: w) = isXw a + nX w := by simp [nX]

/-- The plat word has `|P.word|` crossings. -/
theorem nX_platWord (P : Engine.Plat) : nX (Engine.Plat.platWord P) = P.word.length := by
  simp [nX, Engine.Plat.platWord, List.map_append, List.map_map, Function.comp_def, isXw]

theorem good_letterRM (dir : Bool) (n k : ℕ) (a : Letter)
    (ha : match a with
      | .X l => 1 ≤ l.natAbs ∧ l.natAbs ≤ k
      | .E j => 1 ≤ j ∧ j ≤ k) :
    Good dir (letterRM δZ unitT n k a) ((isXw a : ℤ) * n ^ 2 + 2 * (letterL dir (NS n k) n a : ℤ))
      (letterRef dir (NS n k) n a) := by
  cases a with
  | X l => exact (good_crossRM dir n k l ha).congr (by simp [isXw, letterL]; ring) rfl
  | E j => exact (good_EcabMR dir n k j ha).congr (by simp [isXw, letterL]) rfl

/-- The reference of the cabled plat word: the references of its letters, stacked (first letter at the bottom). -/
@[implicit_reducible] noncomputable def cableRefW (dir : Bool) (N n : ℕ) : List Letter → Part (Fin N) (Fin N)
  | [] => idP N
  | a :: w => comp (cableRefW dir N n w) (letterRef dir N n a)

/-- The loops closed while stacking the reference of the cabled plat word. -/
noncomputable def cableLW (dir : Bool) (N n : ℕ) : List Letter → ℕ
  | [] => 0
  | a :: w => cableLW dir N n w + letterL dir N n a + nloops (cableRefW dir N n w) (letterRef dir N n a)

/-- **The cabled braid–Temperley–Lieb word on `k + 1` cables** is `Good`, with offset `n²` per crossing plus twice
the loops of its reference. -/
theorem good_cableWR (dir : Bool) (n k : ℕ) : ∀ w : List Letter, ValidW k w →
    Good dir (cableWR δZ unitT n k w) ((nX w : ℤ) * n ^ 2 + 2 * (cableLW dir (NS n k) n w : ℤ))
      (cableRefW dir (NS n k) n w)
  | [], _ => (Good.one _).congr (by simp [cableLW, nX]) rfl
  | a :: w, hv => ((good_cableWR dir n k w (fun b hb => hv b (List.mem_cons_of_mem _ hb))).stack
      (good_letterRM dir n k a (hv a List.mem_cons_self))).congr
      (by rw [cableLW, nX_cons]; push_cast; ring) rfl

/-- The loop total of the reference of the cut cabled plat word on `2b` cables: all-A (`dir = true`) or all-B. -/
noncomputable def LPlat (dir : Bool) (P : Engine.Plat) (n : ℕ) : ℕ :=
  cableLW dir (NS n P.k) n (Engine.Plat.platWord P) + cutLM n P.k (cableRefW dir (NS n P.k) n (Engine.Plat.platWord P))

/-- The loop total of the all-A reference of the cut cabled plat word. -/
noncomputable def LAP (P : Engine.Plat) (n : ℕ) : ℕ := LPlat true P n

/-- The loop total of the all-B reference of the cut cabled plat word. -/
noncomputable def LBP (P : Engine.Plat) (n : ℕ) : ℕ := LPlat false P n

/-- The plat framing is a signed monomial: `frameZP n P = ±A^{−(n² + 2n)·platWrithe P}`. -/
theorem frameZP_supportedIn (n : ℕ) (P : Engine.Plat) : ∃ ε : ℤ,
    (↑(frameZP n P) : ℤ[T;T⁻¹]) = C ε * T (-(Engine.Plat.platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) ∧
    UpTo (C ε * T (-(Engine.Plat.platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) : ℤ[T;T⁻¹])
      (-(Engine.Plat.platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) ∧
    DownTo (C ε * T (-(Engine.Plat.platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) : ℤ[T;T⁻¹])
      (-(Engine.Plat.platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
  have hsplit : frameZP n P = ((-1) ^ n) ^ (-Engine.Plat.platWrithe P) *
      unitT ^ (-(Engine.Plat.platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
    rw [frameZP, mul_zpow, ← zpow_natCast unitT, ← zpow_mul, mul_comm (((n ^ 2 + 2 * n : ℕ) : ℤ))]
  have hε : ∃ ε : ℤ, (↑(frameZP n P) : ℤ[T;T⁻¹]) =
      C ε * T (-(Engine.Plat.platWrithe P) * ((n ^ 2 + 2 * n : ℕ) : ℤ)) := by
    rw [hsplit, Units.val_mul, val_unitT_zpow, ← zpow_natCast (-1 : (LaurentPolynomial ℤ)ˣ), ← zpow_mul]
    rcases Int.even_or_odd ((n : ℤ) * -Engine.Plat.platWrithe P) with h | h
    · exact ⟨1, by rw [h.neg_one_zpow, Units.val_one, map_one]⟩
    · exact ⟨-1, by rw [h.neg_one_zpow, Units.val_neg, Units.val_one, map_neg, map_one]⟩
  obtain ⟨ε, hε⟩ := hε
  refine ⟨ε, hε, fun e he => ?_, fun e he => ?_⟩
  · rw [Finset.mem_singleton.mp (support_C_mul_T ε _ he)]
  · rw [Finset.mem_singleton.mp (support_C_mul_T ε _ he)]

/-- **Upper end of Le's band, plats.** -/
theorem jonesPolyP_upTo_LA (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (n : ℕ) :
    UpTo (jonesPolyP P n) ((P.word.length : ℤ) * n ^ 2 + 2 * (LAP P n : ℤ) -
      Engine.Plat.platWrithe P * (n ^ 2 + 2 * n)) := by
  obtain ⟨ε, hε, hf, -⟩ := frameZP_supportedIn n P
  rw [jonesPolyP, hε]
  have hc := (good_cutRM n P.k (good_cableWR true n P.k _ (Engine.Plat.platWord_valid P hP))).hiBd.upTo
    (did admissible_nc n)
  intro e he
  have := (hf.mul hc) e he
  rw [nX_platWord] at this
  rw [LAP, LPlat]; push_cast at this ⊢; linarith

/-- **Lower end of Le's band, plats.** -/
theorem jonesPolyP_downTo_LB (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (n : ℕ) :
    DownTo (jonesPolyP P n) (-((P.word.length : ℤ) * n ^ 2) - 2 * (LBP P n : ℤ) -
      Engine.Plat.platWrithe P * (n ^ 2 + 2 * n)) := by
  obtain ⟨ε, hε, -, hf⟩ := frameZP_supportedIn n P
  rw [jonesPolyP, hε]
  have hc := (good_cutRM n P.k (good_cableWR false n P.k _ (Engine.Plat.platWord_valid P hP))).loBd.downTo
    (did admissible_nc n)
  intro e he
  have := (hf.mul hc) e he
  rw [nX_platWord] at this
  rw [LBP, LPlat]; push_cast at this ⊢; linarith

/-- **Le's band with its position, plats, layer (L-a).**  For every plat on `2b` strands, `jonesPolyP P n` is
supported in `[−|w|n² − 2·LBP P n − wr·(n²+2n), |w|n² + 2·LAP P n − wr·(n²+2n)]`, `w = P.word` (its crossings only),
`wr = platWrithe P`. -/
theorem jonesPolyP_supportedIn_LA (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (n : ℕ) :
    SupportedIn (jonesPolyP P n)
      (-((P.word.length : ℤ) * n ^ 2) - 2 * (LBP P n : ℤ) - Engine.Plat.platWrithe P * (n ^ 2 + 2 * n))
      ((P.word.length : ℤ) * n ^ 2 + 2 * (LAP P n : ℤ) - Engine.Plat.platWrithe P * (n ^ 2 + 2 * n)) := fun e he =>
  Finset.mem_Icc.mpr ⟨jonesPolyP_downTo_LB P hP n e he, jonesPolyP_upTo_LA P hP n e he⟩

/-! ### The level-`n` reference is the `n`-cable of the level-`1` reference -/

/-- The level-`1` reference of a letter: the smoothing `xRef` of a crossing, `e_j` for a cup–cap. -/
@[implicit_reducible] noncomputable def letterRef1 (dir : Bool) (N : ℕ) : Letter → Part (Fin N) (Fin N)
  | .X l => xRef dir (decide (0 < l)) N l.natAbs
  | .E j => xRef dir (!dir) N j

/-- The level-`1` reference of a word: the references of its letters, stacked (first letter at the bottom). -/
@[implicit_reducible] noncomputable def cableRef1W (dir : Bool) (N : ℕ) : List Letter → Part (Fin N) (Fin N)
  | [] => idP N
  | a :: w => comp (cableRef1W dir N w) (letterRef1 dir N a)

/-- The loops closed while stacking the level-`1` reference of a word. -/
noncomputable def cableL1W (dir : Bool) (N : ℕ) : List Letter → ℕ
  | [] => 0
  | a :: w => cableL1W dir N w + nloops (cableRef1W dir N w) (letterRef1 dir N a)

/-- The letters of a word are in range on `N` strands. -/
def InRange (N : ℕ) (a : Letter) : Prop :=
  match a with
  | .X l => 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ N
  | .E j => 1 ≤ j ∧ j + 1 ≤ N

theorem letterRef_cab (dir : Bool) (n N : ℕ) (a : Letter) (ha : InRange N a) :
    letterRef dir (n * N) n a = cab n (letterRef1 dir N a) ∧ letterL dir (n * N) n a = 0 := by
  cases a with
  | X l =>
    obtain ⟨x1, x2⟩ := XabRef_cab dir (decide (0 < l)) n N l.natAbs ha.1 ha.2
    exact ⟨x1, x2⟩
  | E j =>
    obtain ⟨x1, -⟩ := XabRef_cab dir (!dir) n N j ha.1 ha.2
    exact ⟨x1, rfl⟩

/-- **The cabling of the reference of the plat word**: on `n N` strands the reference of the `n`-cabled word is the
`n`-cable of the level-`1` reference, and it closes `n` times its loops. -/
theorem cableRefW_cab (dir : Bool) (n N : ℕ) : ∀ w : List Letter, (∀ a ∈ w, InRange N a) →
    cableRefW dir (n * N) n w = cab n (cableRef1W dir N w) ∧ cableLW dir (n * N) n w = n * cableL1W dir N w
  | [], _ => ⟨(cab_idP n N).symm, by simp [cableLW, cableL1W]⟩
  | a :: w, hv => by
    obtain ⟨h1, h2⟩ := cableRefW_cab dir n N w (fun b hb => hv b (List.mem_cons_of_mem _ hb))
    obtain ⟨x1, x2⟩ := letterRef_cab dir n N a (hv a List.mem_cons_self)
    refine ⟨?_, ?_⟩
    · rw [cableRefW, cableRef1W, h1, x1, cab_comp]
    · rw [cableLW, cableL1W, h1, h2, x2, x1, nloops_cab]; ring

/-- The reference and its loops at two equal strand counts. -/
theorem cableRefW_cast (dir : Bool) (n : ℕ) (w : List Letter) {N N' : ℕ} (h : N = N') :
    cableRefW dir N n w = relab (finCongr h) (finCongr h) (cableRefW dir N' n w) ∧
      cableLW dir N n w = cableLW dir N' n w := by
  subst h; exact ⟨(relab_finCongr_rfl _ _).symm, rfl⟩

theorem inRange_of_validW {k : ℕ} {w : List Letter} (hv : ValidW k w) : ∀ a ∈ w, InRange (k + 1) a := by
  intro a ha
  have := hv a ha
  cases a with
  | X l => exact ⟨this.1, by have := this.2; omega⟩
  | E j => exact ⟨this.1, by have := this.2; omega⟩

/-- **The loop total, cabled**: the loop total of the cut reference plus `n` is `n` times the loops and closure
circles of the level-`1` reference. -/
theorem LW_add (dir : Bool) (k : ℕ) (w : List Letter) (hv : ValidW k w) (n : ℕ) :
    cableLW dir (NS n k) n w + cutLM n k (cableRefW dir (NS n k) n w) + n =
      n * (cableL1W dir (k + 1) w + ncl (cableRef1W dir (k + 1) w)) := by
  obtain ⟨c1, c2⟩ := cableRefW_cab dir n (k + 1) w (inRange_of_validW hv)
  obtain ⟨e1, e2⟩ := cableRefW_cast dir n w (NS_eq n k)
  have hcut := cutLM_add_ncl n k (cableRefW dir (NS n k) n w)
  have hn : ncl (cutPM n k (cableRefW dir (NS n k) n w)) = n := by
    rw [e1, c1]; exact ncl_cutPM_cab n k _ (NS_eq n k)
  have hA : ncl (cableRefW dir (NS n k) n w) = n * ncl (cableRef1W dir (k + 1) w) := by
    rw [e1, ncl_relab_cast, c1, ncl_cab]
  rw [e2, c2, mul_add]
  omega

/-! ### Level one: the arc systems of the plat word -/

namespace ArcM

/-- One letter of the smoothed plat word on `k + 1` strands, stacked below: `ArcM.step` for a crossing, and the
cap–cup pair `e_j` for a cup–cap `E j` in range. -/
def stepW (k : ℕ) (allA : Bool) : Letter → (ℕ → ℕ) × ℕ → (ℕ → ℕ) × ℕ
  | .X l, s => step k allA l s
  | .E j, s => if 1 ≤ j ∧ j ≤ k then capBelow (2 * (j - 1)) (2 * j) s else s

theorem stepW_X (k : ℕ) (allA : Bool) (l : ℤ) (s : (ℕ → ℕ) × ℕ) : stepW k allA (.X l) s = step k allA l s := rfl

theorem stepW_E (k : ℕ) (allA : Bool) (j : ℕ) (s : (ℕ → ℕ) × ℕ) :
    stepW k allA (.E j) s = if 1 ≤ j ∧ j ≤ k then capBelow (2 * (j - 1)) (2 * j) s else s := rfl

/-- The smoothed plat word stacked below the identity, first letter at the bottom. -/
def runW (k : ℕ) (allA : Bool) (w : List Letter) : (ℕ → ℕ) × ℕ := w.foldr (stepW k allA) (init, 0)

theorem inv_runW (k : ℕ) (allA : Bool) (w : List Letter) : Inv (· < 2 * (k + 1)) (runW k allA w).1 := by
  induction w with
  | nil => exact inv_init (k + 1)
  | cons a w ih =>
    change Inv _ (stepW k allA a (runW k allA w)).1
    cases a with
    | X l =>
      rw [stepW_X]
      unfold step
      split_ifs with hl
      · exact inv_capBelow ih (by omega) (by omega) (by omega)
      · exact ih
    | E j =>
      rw [stepW_E]
      split_ifs with hj
      · exact inv_capBelow ih (by omega) (by omega) (by omega)
      · exact ih

theorem xRef_not (dir : Bool) (N j : ℕ) : xRef dir (!dir) N j = eRef N j := by
  cases dir <;> rfl

/-- **The automaton computes the level-`1` reference of the plat word and its loops.** -/
theorem isPairing_runW (k : ℕ) (dir : Bool) : ∀ w : List Letter, ValidW k w →
    IsPairing (runW k dir w).1 (cableRef1W dir (k + 1) w) ∧ (runW k dir w).2 = cableL1W dir (k + 1) w
  | [], _ => ⟨isPairing_init _, rfl⟩
  | a :: w, hv => by
    obtain ⟨ih1, ih2⟩ := isPairing_runW k dir w (fun b hb => hv b (List.mem_cons_of_mem _ hb))
    have ha := hv a List.mem_cons_self
    have hinv := inv_runW k dir w
    change IsPairing (stepW k dir a (runW k dir w)).1 (comp (cableRef1W dir (k + 1) w) (letterRef1 dir (k + 1) a)) ∧
      (stepW k dir a (runW k dir w)).2 =
        cableL1W dir (k + 1) w + nloops (cableRef1W dir (k + 1) w) (letterRef1 dir (k + 1) a)
    cases a with
    | X l =>
      obtain ⟨hl1, hl2⟩ := ha
      rw [stepW_X]
      unfold step
      by_cases hd : decide (0 < l) = dir
      · rw [if_neg (by tauto)]
        simp only [letterRef1, xRef, hd, if_true, comp_idP, nloops_idP_right, add_zero]
        exact ⟨ih1, ih2⟩
      · rw [if_pos ⟨hl1, hl2, hd⟩]
        simp only [letterRef1, xRef, hd, if_false]
        obtain ⟨r1, r2⟩ := isPairing_eRef (N := k + 1) hl1 (by omega) hinv ih1 (runW k dir w).2
        exact ⟨r1, by rw [capBelow, ih2, r2]⟩
    | E j =>
      obtain ⟨hj1, hj2⟩ := ha
      rw [stepW_E, if_pos ⟨hj1, hj2⟩]
      simp only [letterRef1, xRef_not]
      obtain ⟨r1, r2⟩ := isPairing_eRef (N := k + 1) hj1 (by omega) hinv ih1 (runW k dir w).2
      exact ⟨r1, by rw [capBelow, ih2, r2]⟩

end ArcM

open ArcM

/-- The circles of the all-A (`allA = true`) or all-B state of the Markov closure of a plat word on `k + 1`
strands. -/
def stateCirclesW (k : ℕ) (allA : Bool) (w : List Letter) : ℕ :=
  (runW k allA w).2 + closeN (k + 1) 0 (runW k allA w).1

/-- **The circles of the state are the loops and closure circles of the level-`1` reference.** -/
theorem stateCirclesW_eq (k : ℕ) (dir : Bool) (w : List Letter) (hv : ValidW k w) :
    stateCirclesW k dir w = cableL1W dir (k + 1) w + ncl (cableRef1W dir (k + 1) w) := by
  obtain ⟨h1, h2⟩ := isPairing_runW k dir w hv
  unfold stateCirclesW
  rw [h2, closeN_eq_ncl (inv_runW k dir w) h1]

/-- The loop total of a plat word is `n` times the circles of its state, less one. -/
theorem LW_eq (dir : Bool) (k : ℕ) (w : List Letter) (hv : ValidW k w) (n : ℕ) :
    cableLW dir (NS n k) n w + cutLM n k (cableRefW dir (NS n k) n w) = n * (stateCirclesW k dir w - 1) := by
  have h := LW_add dir k w hv n
  rw [← stateCirclesW_eq k dir w hv] at h
  rw [Nat.mul_sub_one]
  omega

/-! ### The cup–cap block of a plat at level one -/

section Block
open Engine.Plat

/-- The level-`1` reference of a word of cup–caps on `N` strands, with its loops (letter `i` joins the strands `i`,
`i + 1`, from `0`; first letter at the bottom). -/
noncomputable def EwLP (N : ℕ) : List ℕ → TL3.LP (Fin N) (Fin N)
  | [] => (idP N, 0)
  | i :: ws => EwLP N ws ⊚ (eRef N (i + 1), 0)

theorem EwLP_append (N : ℕ) : ∀ u v : List ℕ, EwLP N (u ++ v) = EwLP N v ⊚ EwLP N u
  | [], v => (mulL_idl0 N _).symm
  | i :: u, v => by rw [List.cons_append, EwLP, EwLP, EwLP_append N u v, mulL_assoc]

theorem EwLP_single (N i : ℕ) : EwLP N [i] = (eRef N (i + 1), 0) := by
  rw [EwLP, EwLP, idl0_mulL]

/-- The cup–cap letters of a word, read as letters of the plat word. -/
theorem EwLP_letters (dir : Bool) (N : ℕ) : ∀ ws : List ℕ,
    cableRef1W dir N (ws.map fun i => Letter.E (i + 1)) = (EwLP N ws).1 ∧
      cableL1W dir N (ws.map fun i => Letter.E (i + 1)) = (EwLP N ws).2
  | [] => ⟨rfl, rfl⟩
  | i :: ws => by
    obtain ⟨h1, h2⟩ := EwLP_letters dir N ws
    simp only [List.map_cons, cableRef1W, cableL1W, letterRef1, ArcM.xRef_not, EwLP, mulL, h1, h2, add_zero]
    exact ⟨trivial, trivial⟩

/-- `e` as a cup over a cap. -/
theorem eLP_eq (M i : ℕ) (hi : i ≤ M) :
    ((eRef (M + 2) (i + 1), 0) : TL3.LP (Fin (M + 2)) (Fin (M + 2))) = cu M i ⊚ ca M i := by
  rw [cu_mulL M i hi]
  simp only [eRef, if_pos hi, ca]
  rfl

/-- A cup after strand `m` is the cup after strand `0` moved right by the letters `1, …, m`. -/
theorem cu_move (K : ℕ) : ∀ m, m ≤ K → cu K m = EwLP (K + 2) ((List.range m).map (· + 1)) ⊚ cu K 0
  | 0, _ => by rw [List.range_zero, List.map_nil, EwLP, idl0_mulL]
  | m + 1, h => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [List.range_succ, List.map_append, EwLP_append, List.map_singleton, EwLP_single, mulL_assoc,
      ← cu_move (K' + 1) m (by omega), eLP_eq (K' + 1) (m + 1) h, mulL_assoc, zagL K' m (by omega), mulL_idl0]

/-- A cap after strand `t` is the cap after strand `0` moved right by the letters `t, …, 1`. -/
theorem ca_move (K : ℕ) : ∀ t, t ≤ K → ca K t = ca K 0 ⊚ EwLP (K + 2) ((List.range t).reverse.map (· + 1))
  | 0, _ => by rw [List.range_zero, List.reverse_nil, List.map_nil, EwLP, mulL_idl0]
  | t + 1, h => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, EwLP,
      ← mulL_assoc, ← ca_move (K' + 1) t (by omega), eLP_eq (K' + 1) (t + 1) h, ← mulL_assoc,
      zigL K' t (by omega), idl0_mulL]

/-- The cup after strand `0` passes a letter, which moves two strands right. -/
theorem cu_zero_e (M i : ℕ) (hi : i ≤ M) :
    cu (M + 2) 0 ⊚ ((eRef (M + 2) (i + 1), 0) : TL3.LP (Fin (M + 2)) (Fin (M + 2))) =
      (eRef (M + 2 + 2) (i + 2 + 1), 0) ⊚ cu (M + 2) 0 := by
  have hcc : cu (M + 2) 0 ⊚ cu M i = cu (M + 2) (i + 2) ⊚ cu M 0 := by
    rw [cu_mulL (M + 2) 0 (by omega), cu_mulL (M + 2) (i + 2) (by omega)]
    have := cup_cup_comp M 0 i (by omega)
    rw [show 0 + 2 + i = i + 2 by omega, show 0 + i = i by omega] at this
    simp only [cu, this]
  have hcr := capcupR M 0 i (by omega)
  rw [show 0 + 2 + i = i + 2 by omega, show 0 + i = i by omega] at hcr
  rw [eLP_eq M i hi, eLP_eq (M + 2) (i + 2) (by omega), ← mulL_assoc, hcc, mulL_assoc, ← hcr, ← mulL_assoc]

/-- The cup after strand `0` passes a word of letters. -/
theorem cu_zero_EwLP (K : ℕ) : ∀ ws : List ℕ, (∀ i ∈ ws, i + 2 ≤ K) →
    cu K 0 ⊚ EwLP K ws = EwLP (K + 2) (ws.map (· + 2)) ⊚ cu K 0
  | [], _ => by rw [List.map_nil, EwLP, EwLP, mulL_idl0, idl0_mulL]
  | i :: ws, h => by
    obtain ⟨M, rfl⟩ : ∃ M, K = M + 2 := ⟨K - 2, by have := h i List.mem_cons_self; omega⟩
    have hi : i ≤ M := by have := h i List.mem_cons_self; omega
    rw [List.map_cons, EwLP, EwLP, ← mulL_assoc,
      cu_zero_EwLP (M + 2) ws (fun j hj => h j (List.mem_cons_of_mem _ hj)), mulL_assoc, cu_zero_e M i hi,
      ← mulL_assoc]

/-- The cups of an insertion plan on `K` strands (the head inserted last), with their loops. -/
noncomputable def cupsLK : List ℕ → (K : ℕ) → TL3.LP (Fin 0) (Fin K)
  | m :: plan, K + 2 => cu K m ⊚ cupsLK plan K
  | _, K => (idNM 0 K, 0)

/-- The caps of an insertion plan on `K` strands (the head inserted last), with their loops. -/
noncomputable def capsLK : List ℕ → (K : ℕ) → TL3.LP (Fin K) (Fin 0)
  | t :: top, K + 2 => capsLK top K ⊚ ca K t
  | _, K => (idNM K 0, 0)

/-- **Cups over caps is a word of `e`'s, at level one** (the partition mirror of `cupsOfK_comp_capsOfK`): for valid
insertion plans of equal length, the reference of `ewordPlan0 bot top` with its loops is the cups of `bot` over the
caps of `top`. -/
theorem EwLP_ewordPlan0 : ∀ (bot top : List ℕ), PlanOK bot → PlanOK top → bot.length = top.length →
    EwLP (2 * bot.length) (ewordPlan0 bot top) = cupsLK bot (2 * bot.length) ⊚ capsLK top (2 * bot.length)
  | [], [], _, _, _ => by
    show EwLP 0 [] = ((idNM 0 0, 0) : TL3.LP (Fin 0) (Fin 0)) ⊚ (idNM 0 0, 0)
    rw [EwLP, idNM_self, idl_mulL]
    rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | m :: bot, t :: top, hb, ht, hl => by
    have hl' : bot.length = top.length := by simpa using hl
    have ih := EwLP_ewordPlan0 bot top hb.2 ht.2 hl'
    have hv := ewordPlan0_le bot top hb.2 ht.2 hl'
    have htt : t ≤ 2 * bot.length := by have := ht.1; rw [hl']; exact this
    show EwLP (2 * bot.length + 2) (ewordPlan0 (m :: bot) (t :: top)) =
      (cu (2 * bot.length) m ⊚ cupsLK bot (2 * bot.length)) ⊚ (capsLK top (2 * bot.length) ⊚ ca (2 * bot.length) t)
    rw [ewordPlan0, EwLP_append, EwLP_append, EwLP_append, cu_move _ m hb.1, ca_move _ t htt, EwLP_single]
    simp only [mulL_assoc]
    congr 1
    rw [← mulL_assoc (cupsLK bot _), ← ih, ← mulL_assoc (cu _ 0), cu_zero_EwLP _ _ hv, mulL_assoc,
      ← mulL_assoc (cu _ 0), ← eLP_eq _ 0 (Nat.zero_le _)]

/-! #### The pairing of the block -/

theorem planPartner_lt_ne (plan : List ℕ) (hp : PlanOK plan) (c : ℕ) (hc : c < 2 * plan.length) :
    planPartner plan c < 2 * plan.length ∧ planPartner plan c ≠ c :=
  ⟨planPartner_lt plan hp c hc, (planPartner_invol plan hp c hc).2⟩

theorem cupπ_off (K m : ℕ) (hm : m ≤ K) (c : ℕ) (hc : c < K + 2) (h : ¬ (m ≤ c ∧ c < m + 2)) (hc' : c' < K)
    (e : (if c < m then c else c - 2) = c') :
    cupπ (α := Fin 0) K m hm (Sum.inr ⟨c, hc⟩) = Sum.inl (Sum.inr ⟨c', hc'⟩) := by
  simp only [cupπ, dif_neg h, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq]
  exact e

/-- The cups of a plan join the top ends `c` and `planPartner plan c`. -/
theorem cupsLK_rel : ∀ plan : List ℕ, PlanOK plan → ∀ K, K = 2 * plan.length → ∀ c d (hc : c < K) (hd : d < K),
    planPartner plan c = d → (cupsLK plan K).1 (Sum.inr ⟨c, hc⟩) (Sum.inr ⟨d, hd⟩)
  | [], _, K, hK, c, _, hc, _, _ => by simp at hK; omega
  | m :: plan, hp, K, hK, c, d, hc, hd, hcd => by
    subst hK
    have hm : m ≤ 2 * plan.length := hp.1
    have hc2 : c < 2 * plan.length + 2 := by have := hc; simp only [List.length_cons] at this; omega
    have hd2 : d < 2 * plan.length + 2 := by have := hd; simp only [List.length_cons] at this; omega
    show comp (cupP (2 * plan.length) m) (cupsLK plan (2 * plan.length)).1 (Sum.inr ⟨c, hc⟩) (Sum.inr ⟨d, hd⟩)
    rw [comp_cup _ m hm, Setoid.comap_rel]
    simp only [planPartner] at hcd
    by_cases h : m ≤ c ∧ c < m + 2
    · have hd' : m ≤ d ∧ d < m + 2 := by split_ifs at hcd <;> omega
      rw [cupπ_mid _ m hm c hc h, cupπ_mid _ m hm d hd hd']
    · rw [if_neg (by omega), if_neg (by omega)] at hcd
      have hc'l : (if c < m then c else c - 2) < 2 * plan.length := by split_ifs <;> omega
      obtain ⟨hr, -⟩ := planPartner_lt_ne plan hp.2 _ hc'l
      have hd' : ¬ (m ≤ d ∧ d < m + 2) := by split_ifs at hcd <;> omega
      rw [cupπ_off _ m hm c hc h hc'l rfl, cupπ_off _ m hm d hd hd' hr (by split_ifs at hcd ⊢ <;> omega),
        addPt_inl_inl]
      exact cupsLK_rel plan hp.2 _ rfl _ _ hc'l hr rfl

/-- The caps of a plan join the bottom ends `c` and `planPartner plan c`. -/
theorem capsLK_rel : ∀ plan : List ℕ, PlanOK plan → ∀ K, K = 2 * plan.length → ∀ c d (hc : c < K) (hd : d < K),
    planPartner plan c = d → (capsLK plan K).1 (Sum.inl ⟨c, hc⟩) (Sum.inl ⟨d, hd⟩)
  | [], _, K, hK, c, _, hc, _, _ => by simp at hK; omega
  | m :: plan, hp, K, hK, c, d, hc, hd, hcd => by
    subst hK
    have hm : m ≤ 2 * plan.length := hp.1
    have hc2 : c < 2 * plan.length + 2 := by have := hc; simp only [List.length_cons] at this; omega
    have hd2 : d < 2 * plan.length + 2 := by have := hd; simp only [List.length_cons] at this; omega
    show comp (capsLK plan (2 * plan.length)).1 (capP (2 * plan.length) m) (Sum.inl ⟨c, hc⟩) (Sum.inl ⟨d, hd⟩)
    rw [ArcM.comp_capB_iff _ m hm]
    simp only [Sum.swap_inl]
    simp only [planPartner] at hcd
    by_cases h : m ≤ c ∧ c < m + 2
    · have hd' : m ≤ d ∧ d < m + 2 := by split_ifs at hcd <;> omega
      rw [cupπ_mid _ m hm c hc h, cupπ_mid _ m hm d hd hd']
    · rw [if_neg (by omega), if_neg (by omega)] at hcd
      have hc'l : (if c < m then c else c - 2) < 2 * plan.length := by split_ifs <;> omega
      obtain ⟨hr, -⟩ := planPartner_lt_ne plan hp.2 _ hc'l
      have hd' : ¬ (m ≤ d ∧ d < m + 2) := by split_ifs at hcd <;> omega
      rw [cupπ_off _ m hm c hc h hc'l rfl, cupπ_off _ m hm d hd hd' hr (by split_ifs at hcd ⊢ <;> omega),
        addPt_inl_inl]
      exact (ArcM.dual_apply _ _ _).2 (capsLK_rel plan hp.2 _ rfl _ _ hc'l hr rfl)

theorem cupsLK_snd : ∀ plan : List ℕ, PlanOK plan → ∀ K, K = 2 * plan.length → (cupsLK plan K).2 = 0
  | [], _, K, hK => by subst hK; rfl
  | m :: plan, hp, K, hK => by
    subst hK
    show (cu (2 * plan.length) m ⊚ cupsLK plan (2 * plan.length)).2 = 0
    rw [cu_mulL_snd _ m hp.1]
    exact cupsLK_snd plan hp.2 _ rfl

theorem capsLK_snd : ∀ plan : List ℕ, PlanOK plan → ∀ K, K = 2 * plan.length → (capsLK plan K).2 = 0
  | [], _, K, hK => by subst hK; rfl
  | m :: plan, hp, K, hK => by
    subst hK
    show (capsLK plan (2 * plan.length) ⊚ ca (2 * plan.length) m).2 = 0
    rw [mulL_ca_snd _ m hp.1]
    exact capsLK_snd plan hp.2 _ rfl

/-- Stacking keeps what the lower diagram joins at the bottom. -/
theorem comp_rel_inl {α β γ : Type*} (x : Part β γ) (y : Part α β) {a b : α} (h : y (Sum.inl a) (Sum.inl b)) :
    comp x y (Sum.inl a) (Sum.inl b) :=
  (le_sup_left : y.map e01 ≤ glue x y) (Setoid.le_comap_map h)

/-- Stacking keeps what the upper diagram joins at the top. -/
theorem comp_rel_inr {α β γ : Type*} (x : Part β γ) (y : Part α β) {c d : γ} (h : x (Sum.inr c) (Sum.inr d)) :
    comp x y (Sum.inr c) (Sum.inr d) :=
  (le_sup_right : x.map e12 ≤ glue x y) (Setoid.le_comap_map h)

/-- Stacking through no strands closes no loop. -/
theorem nloops_fin0 {α γ : Type*} (x : Part (Fin 0) γ) (y : Part α (Fin 0)) : nloops x y = 0 := by
  have : Set.range (e02 : α ⊕ γ → α ⊕ Fin 0 ⊕ γ) = Set.univ := by
    rw [Set.range_eq_univ]
    rintro (a | b | c)
    · exact ⟨Sum.inl a, rfl⟩
    · exact b.elim0
    · exact ⟨Sum.inr c, rfl⟩
  rw [nloops, this, innerSet_univ, Set.ncard_empty]

/-- **The block at level one.**  The arc system of the word `ewordPlan0 bot top` pairs its bottom ends as the cups
of `top` and its top ends as the cups of `bot`, and closes no loop. -/
theorem block_spec (bot top : List ℕ) (hb : PlanOK bot) (ht : PlanOK top) (hl : bot.length = top.length)
    (N : ℕ) (hN : N = 2 * bot.length) (p : ℕ → ℕ) (hp : ArcM.IsPairing p (EwLP N (ewordPlan0 bot top)).1) :
    (EwLP N (ewordPlan0 bot top)).2 = 0 ∧
      ∀ c, c < N → p (2 * c) = 2 * planPartner top c ∧ p (2 * c + 1) = 2 * planPartner bot c + 1 := by
  subst hN
  rw [EwLP_ewordPlan0 bot top hb ht hl] at hp ⊢
  refine ⟨?_, fun c hc => ⟨?_, ?_⟩⟩
  · simp only [mulL, cupsLK_snd bot hb _ rfl, capsLK_snd top ht (2 * bot.length) (by rw [hl]), nloops_fin0, add_zero]
  · obtain ⟨hr, hne⟩ := planPartner_lt_ne top ht c (by rw [← hl]; exact hc)
    have hrel := comp_rel_inl (cupsLK bot (2 * bot.length)).1 (capsLK top (2 * bot.length)).1
      (capsLK_rel top ht _ (by rw [hl]) c _ hc (by rw [hl]; exact hr) rfl)
    exact ((hp _ _).1 hrel).resolve_left (by simp only [ArcM.pt, Sum.elim_inl]; omega)
  · obtain ⟨hr, hne⟩ := planPartner_lt_ne bot hb c hc
    have hrel := comp_rel_inr (cupsLK bot (2 * bot.length)).1 (capsLK top (2 * bot.length)).1
      (cupsLK_rel bot hb _ rfl c _ hc hr rfl)
    exact ((hp _ _).1 hrel).resolve_left (by simp only [ArcM.pt, Sum.elim_inr]; omega)

end Block

namespace ArcP
open JonesRec.Engine

/-! #### The trace closure of the plat word is the plat closure -/

/-- The merged pairing. -/
def mrg (a b : ℕ) (p : ℕ → ℕ) (z : ℕ) : ℕ := if z = p a then p b else if z = p b then p a else p z

theorem join_of_eq {a b : ℕ} {p : ℕ → ℕ} (h : p a = b) : join a b p = (p, 1) := by simp [join, h]
theorem join_of_ne {a b : ℕ} {p : ℕ → ℕ} (h : p a ≠ b) : join a b p = (mrg a b p, 0) := by
  simp only [join, h, if_false]; rfl

set_option maxHeartbeats 2000000 in
/-- Joins of disjoint pairs commute: the pairing. -/
theorem join_comm_fst {S : ℕ → Prop} {q : ℕ → ℕ} (hq : Inv S q) {a b c d : ℕ} (ha : S a) (hb : S b) (hc : S c)
    (hd : S d) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) (z : ℕ) (hz : S z)
    (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c) (zd : z ≠ d) :
    (join c d (join a b q).1).1 z = (join a b (join c d q).1).1 z := by
  obtain ⟨qa1, qa2, qa3⟩ := hq a ha
  obtain ⟨qb1, qb2, qb3⟩ := hq b hb
  obtain ⟨qc1, qc2, qc3⟩ := hq c hc
  obtain ⟨qd1, qd2, qd3⟩ := hq d hd
  obtain ⟨qz1, qz2, qz3⟩ := hq z hz
  by_cases e1 : q a = b <;> by_cases e2 : q c = d
  · simp [join_of_eq e1, join_of_eq e2]
  · have : mrg c d q a = b := by unfold mrg; grind
    simp [join_of_eq e1, join_of_ne e2, join_of_eq this]
  · have : mrg a b q c = d := by unfold mrg; grind
    simp [join_of_ne e1, join_of_eq e2, join_of_eq this]
  · simp only [join_of_ne e1, join_of_ne e2]
    by_cases e3 : mrg a b q c = d <;> by_cases e4 : mrg c d q a = b
    · simp only [join_of_eq e3, join_of_eq e4]; unfold mrg at *; grind (splits := 40)
    · simp only [join_of_eq e3, join_of_ne e4]; unfold mrg at *; grind (splits := 40)
    · simp only [join_of_ne e3, join_of_eq e4]; unfold mrg at *; grind (splits := 40)
    · simp only [join_of_ne e3, join_of_ne e4]; unfold mrg at *; grind (splits := 40)

set_option maxHeartbeats 2000000 in
/-- Joins of disjoint pairs commute: the circles closed. -/
theorem join_comm_snd {S : ℕ → Prop} {q : ℕ → ℕ} (hq : Inv S q) {a b c d : ℕ} (ha : S a) (hb : S b) (hc : S c)
    (hd : S d) (_h1 : a ≠ b) (_h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    (join a b q).2 + (join c d (join a b q).1).2 = (join c d q).2 + (join a b (join c d q).1).2 := by
  obtain ⟨qa1, qa2, qa3⟩ := hq a ha
  obtain ⟨qb1, qb2, qb3⟩ := hq b hb
  obtain ⟨qc1, qc2, qc3⟩ := hq c hc
  obtain ⟨qd1, qd2, qd3⟩ := hq d hd
  by_cases e1 : q a = b <;> by_cases e2 : q c = d
  · simp [join_of_eq e1, join_of_eq e2]
  · have : mrg c d q a = b := by unfold mrg; grind
    simp [join_of_eq e1, join_of_ne e2, join_of_eq this]
  · have : mrg a b q c = d := by unfold mrg; grind
    simp [join_of_ne e1, join_of_eq e2, join_of_eq this]
  · simp only [join_of_ne e1, join_of_ne e2]
    by_cases e3 : mrg a b q c = d <;> by_cases e4 : mrg c d q a = b
    · simp only [join_of_eq e3, join_of_eq e4]
    · simp only [join_of_eq e3, join_of_ne e4]; unfold mrg at *; grind (splits := 40)
    · simp only [join_of_ne e3, join_of_eq e4]; unfold mrg at *; grind (splits := 40)
    · simp only [join_of_ne e3, join_of_ne e4]

theorem closeP_congr : ∀ (ps : List (ℕ × ℕ)) (q q' : ℕ → ℕ), (∀ z ∈ pairFlat ps, q z = q' z) →
    closeP ps q = closeP ps q'
  | [], _, _, _ => rfl
  | x :: ps, q, q', h => by
    have ha : q x.1 = q' x.1 := h _ (by simp [pairFlat_cons])
    have hb : q x.2 = q' x.2 := h _ (by simp [pairFlat_cons])
    simp only [closeP]
    rw [join_snd, join_snd, ha]
    congr 1
    refine closeP_congr ps _ _ fun z hz => ?_
    have hz' : q z = q' z := h z (by rw [pairFlat_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    rw [join_fst, join_fst, ha, hb, hz']

/-- Joining the pairs of a perfect pairing of the live ends: the circle count does not depend on the order. -/
theorem closeP_perm {ps ps' : List (ℕ × ℕ)} (h : ps.Perm ps') : ∀ q : ℕ → ℕ, (pairFlat ps).Nodup →
    Inv (· ∈ pairFlat ps) q → closeP ps q = closeP ps' q := by
  induction h with
  | nil => intros; rfl
  | cons x h ih =>
    intro q hnd hq
    rename_i l1 l2
    rw [pairFlat_cons] at hnd
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hnd
    obtain ⟨n3, n4⟩ := List.nodup_cons.1 n2
    have hj := inv_join hq (a := x.1) (b := x.2) (by simp [pairFlat_cons]) (by simp [pairFlat_cons])
      (fun e => n1 (by rw [e]; exact List.mem_cons_self))
    simp only [closeP]
    rw [ih _ n4 (hj.congr fun z => by
      rw [pairFlat_cons]
      constructor
      · intro hz
        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz), fun e => n1 (List.mem_cons_of_mem _ (e ▸ hz)),
          fun e => n3 (e ▸ hz)⟩
      · rintro ⟨hz, e1, e2⟩
        simpa [e1, e2] using hz)]
  | swap x y l =>
    intro q hnd hq
    have hnd' := hnd
    simp only [pairFlat_cons, List.nodup_cons, List.mem_cons, not_or] at hnd'
    have m : ∀ z, z = x.1 ∨ z = x.2 ∨ z = y.1 ∨ z = y.2 ∨ z ∈ pairFlat l → z ∈ pairFlat (y :: x :: l) := by
      intro z hz; simp only [pairFlat_cons, List.mem_cons]; tauto
    have j1 := join_comm_snd hq (a := y.1) (b := y.2) (c := x.1) (d := x.2) (m _ (by tauto))
      (m _ (by tauto)) (m _ (by tauto)) (m _ (by tauto)) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      (by tauto)
    simp only [closeP]
    rw [closeP_congr l _ (join y.1 y.2 (join x.1 x.2 q).1).1 fun z hz =>
      join_comm_fst hq (m _ (by tauto)) (m _ (by tauto)) (m _ (by tauto)) (m _ (by tauto)) (by tauto) (by tauto)
        (by tauto) (by tauto) (by tauto) (by tauto) z (m _ (by tauto)) (fun e => by subst e; tauto)
        (fun e => by subst e; tauto) (fun e => by subst e; tauto) (fun e => by subst e; tauto)]
    omega
  | trans h1 h2 ih1 ih2 =>
    intro q hnd hq
    rw [ih1 q hnd hq, ih2 q ((pairFlat_perm h1).nodup_iff.1 hnd)
      (hq.congr fun z => ((pairFlat_perm h1).mem_iff).symm)]

theorem inv_cons {x : ℕ × ℕ} {l : List (ℕ × ℕ)} {q : ℕ → ℕ} (hnd : (pairFlat (x :: l)).Nodup)
    (hq : Inv (· ∈ pairFlat (x :: l)) q) : Inv (· ∈ pairFlat l) (join x.1 x.2 q).1 := by
  rw [pairFlat_cons] at hnd
  obtain ⟨n1, n2⟩ := List.nodup_cons.1 hnd
  obtain ⟨n3, n4⟩ := List.nodup_cons.1 n2
  refine (inv_join hq (a := x.1) (b := x.2) (by simp [pairFlat_cons]) (by simp [pairFlat_cons])
    (fun e => n1 (by rw [e]; exact List.mem_cons_self))).congr fun z => ?_
  rw [pairFlat_cons]
  constructor
  · intro hz
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz), fun e => n1 (List.mem_cons_of_mem _ (e ▸ hz)),
      fun e => n3 (e ▸ hz)⟩
  · rintro ⟨hz, e1, e2⟩
    simpa [e1, e2] using hz

theorem nodup_cons' {x : ℕ × ℕ} {l : List (ℕ × ℕ)} (hnd : (pairFlat (x :: l)).Nodup) : (pairFlat l).Nodup := by
  rw [pairFlat_cons] at hnd; exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2

/-- The orientation of the pairs does not matter. -/
theorem closeP_key : ∀ (ps : List (ℕ × ℕ)) (q : ℕ → ℕ), (pairFlat ps).Nodup → Inv (· ∈ pairFlat ps) q →
    closeP ps q = closeP (ps.map key) q
  | [], _, _, _ => rfl
  | x :: ps, q, hnd, hq => by
    have hj : join x.1 x.2 q = join (key x).1 (key x).2 q := by
      rcases le_total x.1 x.2 with h | h
      · simp [key, min_eq_left h, max_eq_right h]
      · simp only [key, min_eq_right h, max_eq_left h]
        have h1 : x.1 ∈ pairFlat (x :: ps) := by simp [pairFlat_cons]
        have h2 : x.2 ∈ pairFlat (x :: ps) := by simp [pairFlat_cons]
        have hne := ne_of_nodup hnd (List.mem_cons_self (a := x) (l := ps))
        obtain ⟨a1, a2, a3⟩ := hq _ h1
        obtain ⟨b1, b2, b3⟩ := hq _ h2
        refine join_swap (fun e => hne ?_) ⟨fun e => ?_, fun e => ?_⟩
        · rw [← a3, e, b3]
        · rw [← e, a3]
        · rw [← e, b3]
    simp only [closeP, List.map_cons]
    rw [← hj, closeP_key ps _ (nodup_cons' hnd) (inv_cons hnd hq)]

/-! #### Closing a trace closure strand by strand is joining the cup pairs by their larger end -/

section Close
variable (N : ℕ) (π : ℕ → ℕ)

/-- Position `z` is live after closing the strands of positions `1, …, i`: its cup pair has an end above `i`. -/
def live (i z : ℕ) : Prop := 1 ≤ z ∧ z ≤ N ∧ (i < z ∨ i < π z)

/-- The end carrying position `z` after closing positions `1, …, i`: the top end of its partner once `z` is
closed, its own bottom end before. -/
def psi (i z : ℕ) : ℕ := if z ≤ i then 2 * (π z - 1) + 1 else 2 * (z - 1)

/-- The cup pairs `(π c, c)`, `π c < c`, with larger end `c` in `i + 1, …, i + r`, by increasing `c`. -/
def srt (i r : ℕ) : List (ℕ × ℕ) :=
  (List.range' (i + 1) r).filterMap fun c => if π c < c then some (π c, c) else none

variable {N π}

theorem srt_succ (i r : ℕ) : srt π i (r + 1) =
    if π (i + 1) < i + 1 then (π (i + 1), i + 1) :: srt π (i + 1) r else srt π (i + 1) r := by
  simp only [srt, List.range'_succ, List.filterMap_cons]
  split_ifs <;> rfl

variable (hπ : Inv (fun z => 1 ≤ z ∧ z ≤ N) π)
include hπ

theorem psi_inj {i x y : ℕ} (hx : live N π i x) (hy : live N π i y) (h : psi π i x = psi π i y) : x = y := by
  obtain ⟨x1, x2, x3⟩ := hπ x ⟨hx.1, hx.2.1⟩
  obtain ⟨y1, y2, y3⟩ := hπ y ⟨hy.1, hy.2.1⟩
  unfold psi at h
  split_ifs at h with h1 h2 h2
  · have : π x = π y := by omega
    rw [← x3, this, y3]
  · omega
  · omega
  · omega

theorem psi_ne_top {i y z : ℕ} (hy : live N π i y) (hz : 1 ≤ z ∧ z ≤ N) (_hzi : i < z) (hpz : i < π z) :
    psi π i y ≠ 2 * (z - 1) + 1 := by
  obtain ⟨y1, y2, y3⟩ := hπ y ⟨hy.1, hy.2.1⟩
  obtain ⟨z1, z2, z3⟩ := hπ z hz
  unfold psi
  split_ifs with h
  · intro e
    have : π y = z := by omega
    rw [← this, y3] at hpz; omega
  · omega

theorem close_rel : ∀ (r i : ℕ) (q p : ℕ → ℕ), i + r = N → Inv (live N π i) q →
    (∀ z, live N π i z → psi π i (q z) = p (psi π i z)) →
    (∀ z, 1 ≤ z → z ≤ N → i < z → i < π z → p (2 * (z - 1) + 1) = 2 * (π z - 1) + 1) →
    closeP (srt π i r) q = closeN r i p
  | 0, _, _, _, _, _, _, _ => by simp [srt, closeP, closeN]
  | r + 1, i, q, p, hN, hq, hR, hT => by
    have hj : 1 ≤ i + 1 ∧ i + 1 ≤ N := by omega
    obtain ⟨j1, j2, j3⟩ := hπ (i + 1) hj
    have hlj : live N π i (i + 1) := ⟨by omega, by omega, Or.inl (by omega)⟩
    have hlπ : live N π i (π (i + 1)) := ⟨j1.1, j1.2, Or.inr (by rw [j3]; omega)⟩
    have hinj : ∀ x y, live N π i x → live N π i y → psi π i x = psi π i y → x = y :=
      fun x y hx hy h => psi_inj hπ hx hy h
    rw [srt_succ]
    change _ = (join (2 * i + 1) (2 * i) p).2 + closeN r (i + 1) (join (2 * i + 1) (2 * i) p).1
    split_ifs with hlt
    · -- `i + 1` closes its cup pair
      have pa : psi π i (π (i + 1)) = 2 * i + 1 := by unfold psi; rw [if_pos (by omega), j3]; omega
      have pb : psi π i (i + 1) = 2 * i := by unfold psi; rw [if_neg (by omega)]; omega
      obtain ⟨c1, c2⟩ := join_rel hinj hq hR hlπ hlj
      rw [pa, pb] at c1 c2
      simp only [closeP]
      rw [c1]
      congr 1
      have hlive : ∀ z, live N π (i + 1) z ↔ live N π i z ∧ z ≠ π (i + 1) ∧ z ≠ i + 1 := fun z => by
        unfold live
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, h2, by omega⟩, fun e => ?_, fun e => ?_⟩
          · subst e; rw [j3] at h3; omega
          · subst e; omega
        · rintro ⟨⟨h1, h2, h3⟩, e1, e2⟩
          refine ⟨h1, h2, ?_⟩
          rcases h3 with h3 | h3
          · left; omega
          · right
            by_contra hc
            have : π z = i + 1 := by omega
            obtain ⟨-, -, z3⟩ := hπ z ⟨h1, h2⟩
            exact e1 (by rw [← this, z3])
      have hq' := (inv_join hq hlπ hlj (by omega)).congr hlive
      refine close_rel r (i + 1) _ _ (by omega) hq' (fun z hz => ?_) (fun z h1 h2 h3 h4 => ?_)
      · obtain ⟨hz1, hz2, hz3⟩ := (hlive z).1 hz
        have hqz := (hlive _).1 (hq' z hz).1
        have e1 : psi π (i + 1) z = psi π i z := by
          unfold psi; split_ifs <;> first | rfl | omega
        have e2 : psi π (i + 1) ((join (π (i + 1)) (i + 1) q).1 z) = psi π i ((join (π (i + 1)) (i + 1) q).1 z) := by
          unfold psi; split_ifs <;> first | rfl | omega
        rw [e1, e2, c2 z hz1]
      · rw [join_fst]
        have n1 : 2 * (z - 1) + 1 ≠ p (2 * i + 1) := by
          rw [← pa, ← hR _ hlπ]; exact (psi_ne_top hπ (hq _ hlπ).1 ⟨h1, h2⟩ (by omega) (by omega)).symm
        have n2 : 2 * (z - 1) + 1 ≠ p (2 * i) := by
          rw [← pb, ← hR _ hlj]; exact (psi_ne_top hπ (hq _ hlj).1 ⟨h1, h2⟩ (by omega) (by omega)).symm
        rw [if_neg n1, if_neg n2]
        split_ifs <;> exact hT z h1 h2 (by omega) (by omega)
    · -- `i + 1` opens its cup pair
      have hgt : i + 1 < π (i + 1) := by omega
      have t1 : p (2 * i + 1) = 2 * (π (i + 1) - 1) + 1 := by
        have := hT (i + 1) hj.1 hj.2 (by omega) (by omega); simpa using this
      have hc0 : (join (2 * i + 1) (2 * i) p).2 = 0 := by rw [join_snd, if_neg (by omega)]
      rw [hc0, Nat.zero_add]
      have hlive : ∀ z, live N π (i + 1) z ↔ live N π i z := fun z => by
        unfold live
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          by_cases hz : z = i + 1
          · subst hz; right; exact hgt
          by_cases hz' : π z = i + 1
          · obtain ⟨-, -, z3⟩ := hπ z ⟨h1, h2⟩
            left; rw [← z3, hz']; exact hgt
          · omega
      have hq' := hq.congr hlive
      have hjf : ∀ x, (join (2 * i + 1) (2 * i) p).1 x =
          if x = p (2 * i + 1) then p (2 * i) else if x = p (2 * i) then p (2 * i + 1) else p x := fun x => by
        rw [join_fst, if_neg (by omega)]
      have pb : psi π i (i + 1) = 2 * i := by unfold psi; rw [if_neg (by omega)]; omega
      have hpb : p (2 * i) = psi π i (q (i + 1)) := by rw [← pb, hR _ hlj]
      have ntop : ∀ y, live N π i y → psi π i y ≠ p (2 * i + 1) := fun y hy => by
        rw [t1]; exact psi_ne_top hπ hy j1 (by omega) (by rw [j3]; omega)
      have ps1 : ∀ x, 1 ≤ x → x ≠ i + 1 → psi π (i + 1) x = psi π i x := fun x hx hne => by
        unfold psi; split_ifs <;> first | rfl | omega
      refine close_rel r (i + 1) q _ (by omega) hq' (fun z hz => ?_) (fun z h1 h2 h3 h4 => ?_)
      · have hz' := (hlive z).1 hz
        have hqz := (hq z hz').1
        obtain ⟨-, qj2, qj3⟩ := hq _ hlj
        by_cases hzj : z = i + 1
        · subst hzj
          have e1 : psi π (i + 1) (i + 1) = p (2 * i + 1) := by
            unfold psi; rw [if_pos le_rfl, t1]
          rw [e1, hjf, if_pos rfl, hpb, ps1 _ hqz.1 qj2]
        · rw [ps1 z hz'.1 hzj, hjf, if_neg (ntop z hz')]
          by_cases hzq : z = q (i + 1)
          · subst hzq
            rw [if_pos hpb.symm, qj3, show psi π (i + 1) (i + 1) = 2 * (π (i + 1) - 1) + 1 by
              unfold psi; rw [if_pos le_rfl], t1]
          · have : psi π i z ≠ p (2 * i) := by
              rw [hpb]; exact fun e => hzq (psi_inj hπ hz' (hq _ hlj).1 e)
            rw [if_neg this, ← hR z hz']
            refine ps1 _ hqz.1 fun e => hzq ?_
            rw [← e, (hq z hz').2.2]
      · rw [hjf]
        have n1 : 2 * (z - 1) + 1 ≠ p (2 * i + 1) := by
          rw [t1]; intro e
          have : z = π (i + 1) := by omega
          subst this; rw [j3] at h4; omega
        have n2 : 2 * (z - 1) + 1 ≠ p (2 * i) := by
          rw [hpb]; exact (psi_ne_top hπ (hq _ hlj).1 ⟨h1, h2⟩ (by omega) (by omega)).symm
        rw [if_neg n1, if_neg n2]
        exact hT z h1 h2 (by omega) (by omega)

end Close

theorem srt_perm {N : ℕ} {ps : List (ℕ × ℕ)} (h : (pairFlat ps).Perm (List.range' 1 N)) :
    (ps.map key).Perm (srt (Plat.partner ps) 0 N) := by
  have hnd := h.nodup_iff.2 List.nodup_range'
  refine (List.perm_ext_iff_of_nodup (nodup_map_key hnd) ?_).2 fun x => ?_
  · refine List.Nodup.filterMap (fun a a' b ha ha' => ?_) List.nodup_range'
    split_ifs at ha ha' <;> simp_all [Prod.ext_iff]
  · simp only [srt, List.mem_map, List.mem_filterMap, Nat.zero_add]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨e1, e2⟩ := partner_of_mem hnd hy
      have hne := ne_of_nodup hnd hy
      have m1 : y.1 ∈ List.range' 1 N := h.subset (mem_pairFlat.2 ⟨y, hy, Or.inl rfl⟩)
      have m2 : y.2 ∈ List.range' 1 N := h.subset (mem_pairFlat.2 ⟨y, hy, Or.inr rfl⟩)
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨y.2, m2, by rw [e2, if_pos hl]; simp [key, min_eq_left hl.le, max_eq_right hl.le]⟩
      · exact ⟨y.1, m1, by rw [e1, if_pos hl]; simp [key, min_eq_right hl.le, max_eq_left hl.le]⟩
    · rintro ⟨c, hc, hx⟩
      split_ifs at hx with hl
      cases hx
      obtain ⟨y, hy, hcy⟩ := mem_pairFlat.1 (h.symm.subset hc)
      obtain ⟨e1, e2⟩ := partner_of_mem hnd hy
      refine ⟨y, hy, ?_⟩
      rcases hcy with rfl | rfl
      · rw [e1] at hl ⊢; simp [key, min_eq_right hl.le, max_eq_left hl.le]
      · rw [e2] at hl ⊢; simp [key, min_eq_left hl.le, max_eq_right hl.le]

theorem stepM_eq (k : ℕ) (allA : Bool) (l : ℤ) (s : (ℕ → ℕ) × ℕ) : ArcM.step k allA l s =
    if 1 ≤ l.natAbs ∧ l.natAbs ≤ k ∧ decide (0 < l) ≠ allA then capBelow (2 * (l.natAbs - 1)) (2 * l.natAbs) s
    else s := rfl

theorem stepP_eq (L : ℕ) (allA : Bool) (l : ℤ) (s : (ℕ → ℕ) × ℕ) : step L allA l s =
    if 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ L ∧ decide (0 < l) ≠ allA then capBelow l.natAbs (l.natAbs + 1) s else s := rfl

/-- The trace side of the word: stacking the smoothed word below an `ArcM` state on `N` strands whose bottom ends
are paired as `pt` and whose top ends as `pb` keeps the bottom ends related to the plat state by `z ↦ 2 (z − 1)`
and the top ends untouched. -/
theorem runT_rel (N : ℕ) (allA : Bool) (pt pb : ℕ → ℕ) (ht : Inv (fun z => 1 ≤ z ∧ z ≤ N) pt) (p0 : ℕ → ℕ)
    (c0 : ℕ) (hb0 : ∀ z, 1 ≤ z → z ≤ N → p0 (2 * (z - 1)) = 2 * (pt z - 1))
    (ht0 : ∀ z, 1 ≤ z → z ≤ N → p0 (2 * (z - 1) + 1) = 2 * (pb z - 1) + 1) : ∀ w : List ℤ,
    (∀ z, 1 ≤ z → z ≤ N →
      2 * ((run N allA w pt).1 z - 1) = (w.foldr (ArcM.step (N - 1) allA) (p0, c0)).1 (2 * (z - 1))) ∧
    (∀ z, 1 ≤ z → z ≤ N →
      (w.foldr (ArcM.step (N - 1) allA) (p0, c0)).1 (2 * (z - 1) + 1) = 2 * (pb z - 1) + 1) ∧
    (w.foldr (ArcM.step (N - 1) allA) (p0, c0)).2 = c0 + (run N allA w pt).2
  | [] => ⟨fun z h1 h2 => by show 2 * (pt z - 1) = p0 (2 * (z - 1)); exact (hb0 z h1 h2).symm, ht0, by
      show c0 = c0 + 0; rfl⟩
  | l :: w => by
    obtain ⟨ih1, ih2, ih3⟩ := runT_rel N allA pt pb ht p0 c0 hb0 ht0 w
    have hinv := inv_run N allA ht w
    change (∀ z, 1 ≤ z → z ≤ N → 2 * ((step N allA l (run N allA w pt)).1 z - 1) =
        (ArcM.step (N - 1) allA l (w.foldr (ArcM.step (N - 1) allA) (p0, c0))).1 (2 * (z - 1))) ∧
      (∀ z, 1 ≤ z → z ≤ N → (ArcM.step (N - 1) allA l (w.foldr (ArcM.step (N - 1) allA) (p0, c0))).1
        (2 * (z - 1) + 1) = 2 * (pb z - 1) + 1) ∧
      (ArcM.step (N - 1) allA l (w.foldr (ArcM.step (N - 1) allA) (p0, c0))).2 =
        c0 + (step N allA l (run N allA w pt)).2
    rw [stepM_eq, stepP_eq]
    by_cases hc : 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ N ∧ decide (0 < l) ≠ allA
    · rw [if_pos hc, if_pos ⟨hc.1, by omega, hc.2.2⟩]
      set t := w.foldr (ArcM.step (N - 1) allA) (p0, c0)
      obtain ⟨c1, c2⟩ := capBelow_rel (S := fun z => 1 ≤ z ∧ z ≤ N) (φ := fun z => 2 * (z - 1))
        (s := run N allA w pt) (t := t) (a := l.natAbs) (b := l.natAbs + 1)
        (fun x y hx hy h => by omega) hinv (fun z hz => ih1 z hz.1 hz.2) ⟨hc.1, by omega⟩
        ⟨by omega, hc.2.1⟩ (by omega)
      rw [show 2 * (l.natAbs + 1 - 1) = 2 * l.natAbs by omega] at c1 c2
      refine ⟨fun z h1 h2 => c2 z ⟨h1, h2⟩, fun z h1 h2 => ?_, ?_⟩
      · have ev1 : t.1 (2 * (l.natAbs - 1)) = 2 * ((run N allA w pt).1 l.natAbs - 1) :=
          (ih1 _ hc.1 (by omega)).symm
        have ev2 : t.1 (2 * l.natAbs) = 2 * ((run N allA w pt).1 (l.natAbs + 1) - 1) := by
          have := (ih1 (l.natAbs + 1) (by omega) hc.2.1).symm
          rwa [show 2 * (l.natAbs + 1 - 1) = 2 * l.natAbs by omega] at this
        have e : ∀ x, (capBelow (2 * (l.natAbs - 1)) (2 * l.natAbs) t).1 x = if x = 2 * (l.natAbs - 1) then 2 * l.natAbs
            else if x = 2 * l.natAbs then 2 * (l.natAbs - 1) else (join (2 * (l.natAbs - 1)) (2 * l.natAbs) t.1).1 x :=
          fun x => rfl
        rw [e, if_neg (by omega), if_neg (by omega), join_fst, ev1, ev2]
        split_ifs <;> first | omega | exact ih2 z h1 h2
      · rw [c1]
        show t.2 + (join (2 * (l.natAbs - 1)) (2 * l.natAbs) t.1).2 =
          c0 + ((run N allA w pt).2 + (join (2 * (l.natAbs - 1)) (2 * l.natAbs) t.1).2)
        rw [ih3]; omega
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, by omega, h.2.2⟩)]
      exact ⟨ih1, ih2, ih3⟩

/-- **The plat closure is the trace closure of the word followed by a block with its cups and caps.**  If the
`ArcM` state `p0` on `2b` strands pairs its bottom ends as the caps `P.top` and its top ends as the cups `P.bot`
(the state of an `e`-word realising the diagram `cups ∘ caps` of `P`, with `c0` loops), then stacking the smoothed
word of `P` below it and closing all strands counts the circles of the smoothed plat closure, plus `c0`. -/
theorem trace_closure_eq_plat (P : Plat) (hP : Plat.IsPlat P) (allA : Bool) (p0 : ℕ → ℕ) (c0 : ℕ)
    (hb0 : ∀ z, 1 ≤ z → z ≤ 2 * P.b → p0 (2 * (z - 1)) = 2 * (Plat.partner P.top z - 1))
    (ht0 : ∀ z, 1 ≤ z → z ≤ 2 * P.b → p0 (2 * (z - 1) + 1) = 2 * (Plat.partner P.bot z - 1) + 1) :
    (P.word.foldr (ArcM.step (2 * P.b - 1) allA) (p0, c0)).2 +
        closeN (2 * P.b) 0 (P.word.foldr (ArcM.step (2 * P.b - 1) allA) (p0, c0)).1 =
      c0 + platStateCircles P allA := by
  obtain ⟨hb, -, hbot, htop⟩ := hP
  set N := 2 * P.b with hN
  have pb := pairFlat_perm_of_isNCPairing hbot
  have pt := pairFlat_perm_of_isNCPairing htop
  have hmem : ∀ {ps : List (ℕ × ℕ)}, (pairFlat ps).Perm (List.range' 1 N) →
      ∀ z, z ∈ pairFlat ps ↔ 1 ≤ z ∧ z ≤ N := fun h z => by
    rw [h.mem_iff, List.mem_range'_1]; omega
  have hπt : Inv (fun z => 1 ≤ z ∧ z ≤ N) (Plat.partner P.top) :=
    (inv_partner (pt.nodup_iff.2 List.nodup_range')).congr fun z => (hmem pt z).symm
  have hπb : Inv (fun z => 1 ≤ z ∧ z ≤ N) (Plat.partner P.bot) :=
    (inv_partner (pb.nodup_iff.2 List.nodup_range')).congr fun z => (hmem pb z).symm
  obtain ⟨r1, r2, r3⟩ := runT_rel N allA _ _ hπt p0 c0 hb0 ht0 P.word
  have hq := inv_run N allA hπt P.word
  obtain ⟨q, hqd⟩ : ∃ q, q = run N allA P.word (Plat.partner P.top) := ⟨_, rfl⟩
  rw [← hqd] at r1 r3 hq
  -- the cups of `P`, joined by increasing larger end
  have hnd := pb.nodup_iff.2 List.nodup_range'
  have hqb : Inv (· ∈ pairFlat P.bot) q.1 := hq.congr fun z => hmem pb z
  have hk := closeP_key P.bot q.1 hnd hqb
  have hpk := pairFlat_perm_key P.bot
  have hs := closeP_perm (srt_perm pb) q.1 (hpk.nodup_iff.1 hnd) (hqb.congr fun z => hpk.mem_iff.symm)
  have hc := close_rel hπb N 0 q.1 _ (by omega)
    (hq.congr fun z => by
      unfold live
      constructor
      · intro h; exact ⟨h.1, h.2.1⟩
      · intro h; exact ⟨h.1, h.2, Or.inl (by omega)⟩)
    (fun z hz => by
      have h1 : 1 ≤ q.1 z := (hq z ⟨hz.1, hz.2.1⟩).1.1
      have hz1 : 1 ≤ z := hz.1
      have e1 : psi (Plat.partner P.bot) 0 (q.1 z) = 2 * (q.1 z - 1) := by unfold psi; rw [if_neg (by omega)]
      have e2 : psi (Plat.partner P.bot) 0 z = 2 * (z - 1) := by unfold psi; rw [if_neg (by omega)]
      rw [e1, e2]; exact r1 z hz.1 hz.2.1)
    (fun z h1 h2 _ _ => r2 z h1 h2)
  unfold platStateCircles
  rw [← hN, ← hqd, r3, hk, hs, hc]
  omega

end ArcP

/-! ### The loop totals of a plat -/

open ArcP in
/-- **The cup–cap block of a plat, at level one.**  Stacking the cup–cap letters `Eword P` below the identity on the
`2b` strands pairs the bottom ends as the caps `P.top` and the top ends as the cups `P.bot`, and closes no loop
(`block_spec`, `partner_eq_planPartner`). -/
theorem platBlock (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (allA : Bool) :
    (runW P.k allA ((Engine.Plat.Eword P).map Letter.E)).2 = 0 ∧
    ∀ z, 1 ≤ z → z ≤ 2 * P.b →
      (runW P.k allA ((Engine.Plat.Eword P).map Letter.E)).1 (2 * (z - 1)) =
          2 * (Engine.Plat.partner P.top z - 1) ∧
        (runW P.k allA ((Engine.Plat.Eword P).map Letter.E)).1 (2 * (z - 1) + 1) =
          2 * (Engine.Plat.partner P.bot z - 1) + 1 := by
  have hv := Engine.Plat.platWord_valid P hP
  obtain ⟨hb1, -, hbot, htop⟩ := hP
  obtain ⟨-, hb, hlb⟩ := Engine.Plat.cupPlan_spec hbot
  obtain ⟨-, ht, hlt⟩ := Engine.Plat.cupPlan_spec htop
  have hk1 : P.k + 1 = 2 * P.b := by unfold Engine.Plat.k; omega
  have hE : (Engine.Plat.Eword P).map Letter.E =
      (Engine.Plat.ewordPlan0 (Engine.Plat.cupPlan (2 * P.b) P.bot) (Engine.Plat.cupPlan (2 * P.b) P.top)).map
        fun i => Letter.E (i + 1) := by
    rw [Engine.Plat.Eword, List.map_map]; rfl
  have hvE : ValidW P.k ((Engine.Plat.Eword P).map Letter.E) := fun a ha =>
    hv a (List.mem_append_right _ ha)
  obtain ⟨hpair, hloops⟩ := ArcM.isPairing_runW P.k allA _ hvE
  rw [hE] at hpair hloops ⊢
  obtain ⟨c1, c2⟩ := EwLP_letters allA (P.k + 1)
    (Engine.Plat.ewordPlan0 (Engine.Plat.cupPlan (2 * P.b) P.bot) (Engine.Plat.cupPlan (2 * P.b) P.top))
  rw [c1] at hpair
  rw [c2] at hloops
  obtain ⟨h0, hval⟩ := block_spec _ _ hb ht (by omega) (P.k + 1) (by omega) _ hpair
  refine ⟨by rw [hloops, h0], fun z hz1 hz2 => ?_⟩
  have pb := Engine.Plat.partner_eq_planPartner hbot (z - 1) (by omega)
  have pt := Engine.Plat.partner_eq_planPartner htop (z - 1) (by omega)
  rw [Nat.sub_add_cancel hz1] at pb pt
  obtain ⟨v1, v2⟩ := hval (z - 1) (by omega)
  rw [v1, v2, pb, pt, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem runW_platWord (P : Engine.Plat) (allA : Bool) :
    runW P.k allA (Engine.Plat.platWord P) =
      P.word.foldr (ArcM.step P.k allA) (runW P.k allA ((Engine.Plat.Eword P).map Letter.E)) := by
  rw [runW, Engine.Plat.platWord, List.foldr_append, List.foldr_map]
  rfl

open ArcP in
/-- **The trace closure of the plat word has the circles of the plat closure**, in both states. -/
theorem stateCirclesW_platWord (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (allA : Bool) :
    stateCirclesW P.k allA (Engine.Plat.platWord P) = platStateCircles P allA := by
  obtain ⟨h0, hv⟩ := platBlock P hP allA
  have hk1 : P.k + 1 = 2 * P.b := by have := hP.1; unfold Engine.Plat.k; omega
  set s := runW P.k allA ((Engine.Plat.Eword P).map Letter.E) with hsdef
  have e := trace_closure_eq_plat P hP allA s.1 s.2 (fun z h1 h2 => (hv z h1 h2).1) (fun z h1 h2 => (hv z h1 h2).2)
  have hs : ((s.1, s.2) : (ℕ → ℕ) × ℕ) = s := rfl
  rw [hs, h0, Nat.zero_add] at e
  unfold stateCirclesW
  rw [runW_platWord, ← hsdef, hk1]
  exact e

/-- **The cabling lemma, plats, all-A.**  `LAP P n = n (platSA P − 1)`: no correction for the cup–caps. -/
theorem LAP_eq (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (n : ℕ) : LAP P n = n * (platSA P - 1) := by
  rw [LAP, LPlat, LW_eq true P.k _ (Engine.Plat.platWord_valid P hP) n, stateCirclesW_platWord P hP true]
  rfl

/-- **The cabling lemma, plats, all-B.**  `LBP P n = n (platSB P − 1)`. -/
theorem LBP_eq (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (n : ℕ) : LBP P n = n * (platSB P - 1) := by
  rw [LBP, LPlat, LW_eq false P.k _ (Engine.Plat.platWord_valid P hP) n, stateCirclesW_platWord P hP false]
  rfl

/-- The `ArcM` state of a word of `e`'s (`e_j` at the bottom ends of strands `j − 1`, `j`; first letter at the
bottom), stacked below the identity. -/
def eRun (E : List ℕ) : (ℕ → ℕ) × ℕ := E.foldr (fun j s => ArcM.capBelow (2 * (j - 1)) (2 * j) s) (ArcM.init, 0)

/-- The `e`-word `E` realises the block `cups ∘ caps` of `P` with no closed loop: its bottom ends are paired as the
caps `P.top`, its top ends as the cups `P.bot`.  Decidable. -/
def EBlockOK (P : Engine.Plat) (E : List ℕ) : Bool :=
  (eRun E).2 == 0 && (List.range' 1 (2 * P.b)).all fun z =>
    (eRun E).1 (2 * (z - 1)) == 2 * (Engine.Plat.partner P.top z - 1) &&
      (eRun E).1 (2 * (z - 1) + 1) == 2 * (Engine.Plat.partner P.bot z - 1) + 1

theorem eRun_eq_runW (k : ℕ) (allA : Bool) : ∀ E : List ℕ, (∀ j ∈ E, 1 ≤ j ∧ j ≤ k) →
    eRun E = runW k allA (E.map Letter.E)
  | [], _ => rfl
  | j :: E, h => by
    have ih := eRun_eq_runW k allA E (fun i hi => h i (List.mem_cons_of_mem _ hi))
    change ArcM.capBelow (2 * (j - 1)) (2 * j) (eRun E) = stepW k allA (.E j) (runW k allA (E.map Letter.E))
    rw [stepW_E, if_pos (h j List.mem_cons_self), ih]

/-- **The cup–cap word of every plat realises its block** (`platBlock`): the decidable check `EBlockOK P (Eword P)`
holds for every plat. -/
theorem eBlockOK_Eword (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) : EBlockOK P (Engine.Plat.Eword P) = true := by
  obtain ⟨h0, hv⟩ := platBlock P hP true
  rw [← eRun_eq_runW P.k true _ (Engine.Plat.Eword_le P hP)] at h0 hv
  simp only [EBlockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range'_1]
  exact ⟨h0, fun z hz => ⟨(hv z hz.1 (by omega)).1, (hv z hz.1 (by omega)).2⟩⟩

-- `4_1` as a 4-plat and `9_42` as a 6-plat: the cup–cap words `[1, 3]` and `[1, 3, 5, 2]` realise their blocks.
example : EBlockOK ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ [1, 3] = true := by decide
example : EBlockOK ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩
    [1, 3, 5, 2] = true := by decide

/-! ### Le's window, plats -/

/-- The top of Le's `A`-window of a plat: `|w| n² + 2n (platSA P − 1) − wr (n² + 2n)`, `w = P.word`,
`wr = platWrithe P`. -/
def leHiP (P : Engine.Plat) (n : ℕ) : ℤ :=
  (P.word.length : ℤ) * (n : ℤ) ^ 2 + 2 * (n : ℤ) * ((platSA P : ℤ) - 1) -
    Engine.Plat.platWrithe P * ((n : ℤ) ^ 2 + 2 * n)

/-- The bottom of Le's `A`-window of a plat: `−|w| n² − 2n (platSB P − 1) − wr (n² + 2n)`. -/
def leLoP (P : Engine.Plat) (n : ℕ) : ℤ :=
  -((P.word.length : ℤ) * (n : ℤ) ^ 2) - 2 * (n : ℤ) * ((platSB P : ℤ) - 1) -
    Engine.Plat.platWrithe P * ((n : ℤ) ^ 2 + 2 * n)

/-- **Le's degree bound with its centre, plats.**  For every plat and every colour `n`, the exponents of
`jonesPolyP P n` lie in `[leLoP P n, leHiP P n]`. -/
theorem jonesPolyP_supportedIn_le (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (n : ℕ) :
    SupportedIn (jonesPolyP P n) (leLoP P n) (leHiP P n) := by
  have hA : (LAP P n : ℤ) = n * ((platSA P : ℤ) - 1) := by
    rw [LAP_eq P hP, Nat.cast_mul, Nat.cast_sub (one_le_platSA P hP), Nat.cast_one]
  have hB : (LBP P n : ℤ) = n * ((platSB P : ℤ) - 1) := by
    rw [LBP_eq P hP, Nat.cast_mul, Nat.cast_sub (one_le_platSB P hP), Nat.cast_one]
  have h := jonesPolyP_supportedIn_LA P hP n
  rw [hA, hB] at h
  intro e he
  have := Finset.mem_Icc.mp (h he)
  rw [Finset.mem_Icc, leLoP, leHiP]
  constructor <;> linarith [this.1, this.2]

/-- On a nested plat the window is the Markov one. -/
theorem leHiP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    leHiP (Engine.Plat.ofBraid (k + 1) w) n = leHiM k w n := by
  rw [leHiP, leHiM, platSA_ofBraid k w hv, Engine.Plat.platWrithe_ofBraid k w hv]
  rfl

theorem leLoP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    leLoP (Engine.Plat.ofBraid (k + 1) w) n = leLoM k w n := by
  rw [leLoP, leLoM, platSB_ofBraid k w hv, Engine.Plat.platWrithe_ofBraid k w hv]
  rfl

-- `4_1` as a 4-plat: `|w| = 4`, `platSA = platSB = 3`, `platWrithe = 0`.
example : leHiP ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ 2 = 4 * 4 + 2 * 2 * 2 ∧
    leLoP ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ 2 = -(4 * 4) - 2 * 2 * 2 := by decide

end JonesRec.Recon.Le

#print axioms JonesRec.Recon.Le.good_EcabMR
#print axioms JonesRec.Recon.Le.good_cableWR
#print axioms JonesRec.Recon.Le.jonesPolyP_supportedIn_LA
#print axioms JonesRec.Recon.Le.EwLP_ewordPlan0
#print axioms JonesRec.Recon.Le.ArcP.trace_closure_eq_plat
#print axioms JonesRec.Recon.Le.platBlock
#print axioms JonesRec.Recon.Le.eBlockOK_Eword
#print axioms JonesRec.Recon.Le.stateCirclesW_platWord
#print axioms JonesRec.Recon.Le.LAP_eq
#print axioms JonesRec.Recon.Le.LBP_eq
#print axioms JonesRec.Recon.Le.jonesPolyP_supportedIn_le
#print axioms JonesRec.Recon.Le.leHiP_ofBraid
#print axioms JonesRec.Recon.Le.leLoP_ofBraid
