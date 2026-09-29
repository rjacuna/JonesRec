import JonesRec.Recon.Le.PartialClosure
import JonesRec.Recon.Le.StatesM
import JonesRec.Recon.MStrand.Integrality
import JonesRec.Recon.LeWindow

/-!
# Le's band with its centre for a braid on `m` strands

`LeBand.lean`, `LeCable.lean` and `LeWindow.lean` prove Le's degree bound with its centre for the coloured Jones
polynomial `jonesPoly w n` of a 3-braid.  This file proves it for `jonesPolyM k w n`, the polynomial of the Markov
closure of a braid on `m = k + 1` strands (`MStrand/Integrality.lean`), for every `k`.

**Layer (L-a): the band up to two loop totals** (`jonesPolyM_supportedIn_LA`).  For every word `w` with letters
`±1, …, ±k` (`Valid k w`) and every colour `n`, with `wr = Engine.writhe w`, every exponent of `jonesPolyM k w n`
lies in `[−|w| n² − 2·LBM k w n − wr (n² + 2n), |w| n² + 2·LAM k w n − wr (n² + 2n)]`.  Here `LAM k w n` (`LBM`) is
the number of loops closed while stacking the all-A (all-B) reference of the cabled braid `cableRM δZ unitT n k w`
(`cableRefM`, loops `cableLM`) and then closing its last `k` cables (`cutPM`, loops `cutLM`), the reference of
`cutRM δZ n k`.  The proof is `LeBand.lean`'s: the class `Good` is closed under stacking and `wrR`, so the cabled
crossing at position `n (|l| − 1)` of `NS n k` strands (`good_crossRM`), the cabled braid (`good_cableRM`) and the
cut, `pcIterR n` per cable (`good_cutRM`), are `Good`.

**Layer (L-b): the loop totals** (`LAM_eq`, `LBM_eq`).  `LAM k w n = n (sAM k w − 1)` and
`LBM k w n = n (sBM k w − 1)`, where `sAM k w`, `sBM k w` are the circles of the all-A / all-B state of the closed
braid (`StatesM.lean`).  Three steps:
* **The cable.**  On `n (k + 1)` strands the level-`n` reference is the `n`-cable of the level-`1` reference
  `cableRef1` (the stacked smoothings `xRef` of the letters), with `n` times its loops (`cableRefM_cab`, from
  `XabRef_cab`, `cab_comp`, `nloops_cab`).  `NS n k` and `n (k + 1)` are equal but not definitionally, so one
  `relab (finCongr _)` bridge is used (`cableRefM_cast`, `ncl_relab_cast`).
* **The cut.**  Closing strands keeps `loops + closure circles` (`cutLM_add_ncl`, from `pcIterL_add_ncl`), and the cut
  of a cable is the cable of the cut (`pcIterP_cab_core`), which on one strand closes to one circle; so the cut
  reference closes to `n` circles (`ncl_cutPM_cab`), and `LM + n = n (loops + circles of the level-1 reference)`
  (`LM_add`).
* **Level one is the automaton.**  The arc system `p` of `StatesM.lean` is the pairing of the level-`1` reference
  (`ArcM.IsPairing`: two ends are joined iff they are equal or paired by `p`).  Stacking `e` below a diagram joins
  its two bottom ends and caps the new ones (`comp_eP_iff`, from `comp_cupB` and the mirror of `comp_cup`), which is
  `ArcM.capBelow` (`isPairing_capBelow`), and closes a loop exactly when the two ends were paired (`nloops_eP`), which
  is `ArcM.join`'s count; so `runM` computes the reference and its loops (`isPairing_runM`).  Closing the strands one
  at a time joins pairs of points of a finite setoid, each join lowering the number of classes by one unless it closes
  a circle (`card_sup_pairS_of_rel`, `card_sup_pairS_of_not`), and a pairing on `2N` points has `N` classes
  (`card_quotient_of_isPairing`); so `closeN` counts the closure circles (`closeN_eq_ncl`) and
  `stateCirclesM k dir w = cableL1 + ncl (cableRef1)` (`stateCirclesM_eq`).

**The window** (`jonesPolyM_supportedIn_le`).  `leHiM k w n = |w| n² + 2n (sAM k w − 1) − wr (n² + 2n)` and
`leLoM k w n = −|w| n² − 2n (sBM k w − 1) − wr (n² + 2n)` are computable, and `jonesPolyM k w n` is supported in
`[leLoM k w n, leHiM k w n]` for every valid word.  On three strands they are the 3-strand window: `leHiM 2 w n =
leHiA w n`, `leLoM 2 w n = leLoA w n` (`leHiM_two`, `leLoM_two`, from `sAM_two`, `sBM_two`), and `LAM 2 w n = LA w n`
(`LAM_two`, `LBM_two`).

`Valid k w` is needed: the positions of the cabled crossings must be in range (`crossRM` puts the letter `j` at
position `n (j − 1)`).  Nothing here needs `w` to be a knot word.

Mathlib supplies `Setoid` (`Setoid.ker`, `Setoid.quotientKerEquivRange`), `Finset.card_union_of_disjoint`,
`Finset.card_image_of_injOn`, `Fintype.card_lt_of_surjective_not_injective`, `finCongr` and `grind` (the pairing
arithmetic, `capBelow_arith`, `join_arith`).  From this project: `Good`, `HiBd`, `LoBd`,
`frame_supportedIn`, `XabRef`, `XabL`, `xRef`, `eRef`, `eP`, `pcIterP`, `pcIterL`, `LA`, `LB` (`LeBand.lean`),
`pcIterL_add_ncl`, `LA_eq`, `LB_eq` (`LeCable.lean`), `cab`, `relab`, `cab_comp`, `nloops_cab`, `ncl_cab`,
`XabRef_cab` (`CableFunctor.lean`), `pcIterP_cab_core`, `comp_cupB`, `clS` (`PartialClosure.lean`), `sAM`, `sBM`,
`ArcM`, `sAM_two`, `sBM_two` (`StatesM.lean`), `crossRM`, `cableRM`, `cutRM`, `jonesPolyM` (`MStrand`), `leHiA`,
`leLoA` (`LeWindow.lean`), and the partition calculus of `TL/Match`.  Headlines: `jonesPolyM_supportedIn_LA`,
`LAM_eq`, `LBM_eq`, `jonesPolyM_supportedIn_le`, `leHiM_two`, `leLoM_two`; also `stateCirclesM_eq`.
-/

namespace JonesRec.Recon.Le
open JonesRec.TLC JonesRec.TLC.Match JonesRec.Recon LaurentPolynomial
open Function hiding comp

/-! ### The references of the cabled braid on `m` strands -/

/-- The reference of the `n`-cabled crossing of the letter `l` on `N` strands (the cables of `|l|`, `|l| + 1`, at
position `n (|l| − 1)`): its A-smoothing (`dir = true`) or its B-smoothing (`dir = false`). -/
@[implicit_reducible] noncomputable def crossRefM (dir : Bool) (N n : ℕ) (l : ℤ) : Part (Fin N) (Fin N) :=
  XabRef dir (decide (0 < l)) N (n * (l.natAbs - 1)) n n

/-- The loops closed inside the reference of the `n`-cabled crossing of `l`. -/
noncomputable def crossLM (dir : Bool) (N n : ℕ) (l : ℤ) : ℕ :=
  XabL dir (decide (0 < l)) N (n * (l.natAbs - 1)) n n

/-- The reference of the cabled braid: the references of its crossings, stacked (first letter at the bottom). -/
@[implicit_reducible] noncomputable def cableRefM (dir : Bool) (N n : ℕ) : List ℤ → Part (Fin N) (Fin N)
  | [] => idP N
  | l :: w => comp (cableRefM dir N n w) (crossRefM dir N n l)

/-- The loops closed while stacking the reference of the cabled braid. -/
noncomputable def cableLM (dir : Bool) (N n : ℕ) : List ℤ → ℕ
  | [] => 0
  | l :: w => cableLM dir N n w + crossLM dir N n l + nloops (cableRefM dir N n w) (crossRefM dir N n l)

theorem good_crossRM (dir : Bool) (n k : ℕ) (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) :
    Good dir (crossRM δZ unitT n k l) (n * n + 2 * (crossLM dir (NS n k) n l : ℤ)) (crossRefM dir (NS n k) n l) := by
  rw [crossRM, val_sign_unitT, val_sign_unitT', crossLM, crossRefM]
  refine (Good.XabR _ _ _ _ n n ?_).congr (by ring) rfl
  rw [NS_eq]
  calc n * (l.natAbs - 1) + n + n = n * (l.natAbs - 1 + 2) := by ring
    _ ≤ n * (k + 1) := Nat.mul_le_mul_left n (by omega)

/-- **The cabled braid on `k + 1` strands** is `Good`, with offset `|w| n²` plus twice the loops of its reference. -/
theorem good_cableRM (dir : Bool) (n k : ℕ) : ∀ w : List ℤ, Valid k w →
    Good dir (cableRM δZ unitT n k w) ((w.length : ℤ) * n ^ 2 + 2 * (cableLM dir (NS n k) n w : ℤ))
      (cableRefM dir (NS n k) n w)
  | [], _ => (Good.one _).congr (by simp [cableLM]) rfl
  | l :: w, hv => ((good_cableRM dir n k w hv.tail).stack (good_crossRM dir n k l hv.head)).congr
      (by rw [cableLM, List.length_cons]; push_cast; ring) rfl

/-- The reference of the cut: close the last `k` cables, `pcIterP n` per cable. -/
@[implicit_reducible] noncomputable def cutPM (n : ℕ) :
    ∀ k, Part (Fin (NS n k)) (Fin (NS n k)) → Part (Fin n) (Fin n)
  | 0, A => A
  | k + 1, A => cutPM n k (pcIterP (m := NS n k) n A)

/-- The loops closed by the reference in the cut. -/
noncomputable def cutLM (n : ℕ) : ∀ k, Part (Fin (NS n k)) (Fin (NS n k)) → ℕ
  | 0, _ => 0
  | k + 1, A => pcIterL (m := NS n k) n A + cutLM n k (pcIterP (m := NS n k) n A)

/-- **The cut** of the last `k` cables keeps `Good`, adding twice the loops the reference closes. -/
theorem good_cutRM {dir : Bool} (n : ℕ) : ∀ k {C : NCDiag (NS n k) (NS n k) →₀ LaurentPolynomial ℤ} {a : ℤ}
    {A : Part (Fin (NS n k)) (Fin (NS n k))}, Good dir C a A →
      Good dir (cutRM δZ n k C) (a + 2 * (cutLM n k A : ℤ)) (cutPM n k A)
  | 0, _, _, _, h => h.congr (by simp [cutLM]) rfl
  | k + 1, _, _, _, h =>
    (good_cutRM n k (Good.pcIterR (m := NS n k) n h)).congr (by rw [cutLM]; push_cast; ring) rfl

/-- The loop total of the reference of `cutRM δZ n k (cableRM δZ unitT n k w)`: all-A (`dir = true`) or all-B. -/
noncomputable def LM (dir : Bool) (k : ℕ) (w : List ℤ) (n : ℕ) : ℕ :=
  cableLM dir (NS n k) n w + cutLM n k (cableRefM dir (NS n k) n w)

/-- The loop total of the all-A reference of the cut cabled braid on `k + 1` strands. -/
noncomputable def LAM (k : ℕ) (w : List ℤ) (n : ℕ) : ℕ := LM true k w n

/-- The loop total of the all-B reference of the cut cabled braid on `k + 1` strands. -/
noncomputable def LBM (k : ℕ) (w : List ℤ) (n : ℕ) : ℕ := LM false k w n

/-- **Upper end of Le's band, `k + 1` strands.** -/
theorem jonesPolyM_upTo_LA (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    UpTo (jonesPolyM k w n) ((w.length : ℤ) * n ^ 2 + 2 * (LAM k w n : ℤ) - Engine.writhe w * (n ^ 2 + 2 * n)) := by
  obtain ⟨ε, hε, hf, -⟩ := frame_supportedIn w n
  rw [jonesPolyM, hε]
  have hc := (good_cutRM n k (good_cableRM true n k w hv)).hiBd.upTo (did admissible_nc n)
  intro e he
  have := (hf.mul hc) e he
  rw [LAM, LM]; push_cast at this ⊢; linarith

/-- **Lower end of Le's band, `k + 1` strands.** -/
theorem jonesPolyM_downTo_LB (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    DownTo (jonesPolyM k w n)
      (-((w.length : ℤ) * n ^ 2) - 2 * (LBM k w n : ℤ) - Engine.writhe w * (n ^ 2 + 2 * n)) := by
  obtain ⟨ε, hε, -, hf⟩ := frame_supportedIn w n
  rw [jonesPolyM, hε]
  have hc := (good_cutRM n k (good_cableRM false n k w hv)).loBd.downTo (did admissible_nc n)
  intro e he
  have := (hf.mul hc) e he
  rw [LBM, LM]; push_cast at this ⊢; linarith

/-- **Le's band with its position, `k + 1` strands, layer (L-a).**  For every word with letters `±1, …, ±k`,
`jonesPolyM k w n` is supported in `[−|w|n² − 2·LBM k w n − wr·(n²+2n), |w|n² + 2·LAM k w n − wr·(n²+2n)]`,
`wr = writhe w`. -/
theorem jonesPolyM_supportedIn_LA (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    SupportedIn (jonesPolyM k w n)
      (-((w.length : ℤ) * n ^ 2) - 2 * (LBM k w n : ℤ) - Engine.writhe w * (n ^ 2 + 2 * n))
      ((w.length : ℤ) * n ^ 2 + 2 * (LAM k w n : ℤ) - Engine.writhe w * (n ^ 2 + 2 * n)) := fun e he =>
  Finset.mem_Icc.mpr ⟨jonesPolyM_downTo_LB k w hv n e he, jonesPolyM_upTo_LA k w hv n e he⟩

/-! ### The level-`n` reference is the `n`-cable of the level-`1` reference -/

/-- The level-`1` reference: the smoothings `xRef` of the letters, stacked (first letter at the bottom). -/
@[implicit_reducible] noncomputable def cableRef1 (dir : Bool) (N : ℕ) : List ℤ → Part (Fin N) (Fin N)
  | [] => idP N
  | l :: w => comp (cableRef1 dir N w) (xRef dir (decide (0 < l)) N l.natAbs)

/-- The loops closed while stacking the level-`1` reference. -/
noncomputable def cableL1 (dir : Bool) (N : ℕ) : List ℤ → ℕ
  | [] => 0
  | l :: w => cableL1 dir N w + nloops (cableRef1 dir N w) (xRef dir (decide (0 < l)) N l.natAbs)

/-- **The cabling of the reference**: on `n N` strands the reference of the `n`-cabled braid is the `n`-cable of the
level-`1` reference, and it closes `n` times its loops. -/
theorem cableRefM_cab (dir : Bool) (n N : ℕ) : ∀ w : List ℤ, (∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ N) →
    cableRefM dir (n * N) n w = cab n (cableRef1 dir N w) ∧ cableLM dir (n * N) n w = n * cableL1 dir N w
  | [], _ => ⟨(cab_idP n N).symm, by simp [cableLM, cableL1]⟩
  | l :: w, hv => by
    obtain ⟨h1, h2⟩ := cableRefM_cab dir n N w (fun l' h' => hv l' (List.mem_cons_of_mem _ h'))
    obtain ⟨hl1, hl2⟩ := hv l List.mem_cons_self
    obtain ⟨x1, x2⟩ := XabRef_cab dir (decide (0 < l)) n N l.natAbs hl1 hl2
    refine ⟨?_, ?_⟩
    · rw [cableRefM, cableRef1, h1, crossRefM, x1, cab_comp]
    · rw [cableLM, cableL1, h1, h2, crossLM, x2, crossRefM, x1, nloops_cab]; ring

theorem relab_finCongr_rfl {N : ℕ} (h : N = N) (X : Part (Fin N) (Fin N)) : relab (finCongr h) (finCongr h) X = X := by
  ext u w; rcases u with u | u <;> rcases w with w | w <;> rfl

/-- The reference and its loops at two equal strand counts. -/
theorem cableRefM_cast (dir : Bool) (n : ℕ) (w : List ℤ) {N N' : ℕ} (h : N = N') :
    cableRefM dir N n w = relab (finCongr h) (finCongr h) (cableRefM dir N' n w) ∧
      cableLM dir N n w = cableLM dir N' n w := by
  subst h; exact ⟨(relab_finCongr_rfl _ _).symm, rfl⟩

theorem ncl_relab_cast {N N' : ℕ} (h : N = N') (X : Part (Fin N') (Fin N')) :
    ncl (relab (finCongr h) (finCongr h) X) = ncl X := by
  subst h; rw [relab_finCongr_rfl]

/-- A diagram on one strand closes to one circle. -/
theorem ncl_of_eq_one {N : ℕ} (hN : N = 1) (R : Part (Fin N) (Fin N)) : ncl R = 1 := by
  subst hN
  rw [ncl, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ (Sum.inl 0)⟩⟩
  induction a using Quotient.inductionOn with | h u => ?_
  induction b using Quotient.inductionOn with | h v => ?_
  apply Quotient.sound
  refine (le_sup_right : closer (Fin 1) ≤ R ⊔ closer (Fin 1)) ?_
  show Sum.elim id id u = Sum.elim id id v
  exact Subsingleton.elim _ _

/-- **The cut of a cable closes to `n` circles.** -/
theorem ncl_cutPM_cab (n : ℕ) : ∀ k (R : Part (Fin (k + 1)) (Fin (k + 1))) (h : NS n k = n * (k + 1)),
    ncl (cutPM n k (relab (finCongr h) (finCongr h) (cab n R))) = n
  | 0, R, h => by
    show ncl (relab (finCongr h) (finCongr h) (cab n R)) = n
    rw [ncl_relab_cast, ncl_cab, ncl_of_eq_one rfl, mul_one]
  | k + 1, R, h => by
    have hM : n * (k + 1) = NS n k := (NS_eq n k).symm
    have hk : n * (k + 1 + 1) = NS n k + n := by rw [NS_eq]; ring
    have key : pcIterP (m := NS n k) n (relab (finCongr h) (finCongr h) (cab n R)) =
        relab (finCongr hM.symm) (finCongr hM.symm) (cab n (pcIterP 1 R)) :=
      pcIterP_cab_core n (k + 1) 1 (NS n k) n hM hk R
    show ncl (cutPM n k (pcIterP (m := NS n k) n (relab (finCongr h) (finCongr h) (cab n R)))) = n
    rw [key]
    exact ncl_cutPM_cab n k (pcIterP 1 R) hM.symm

/-- **The cut keeps circles**: the loops the cut closes plus the circles of the closure of the cut reference. -/
theorem cutLM_add_ncl (n : ℕ) : ∀ k (A : Part (Fin (NS n k)) (Fin (NS n k))), cutLM n k A + ncl (cutPM n k A) = ncl A
  | 0, A => Nat.zero_add _
  | k + 1, A => by
    have h1 := cutLM_add_ncl n k (pcIterP (m := NS n k) n A)
    have h2 := Cable.pcIterL_add_ncl (m := NS n k) n A
    show pcIterL (m := NS n k) n A + cutLM n k (pcIterP (m := NS n k) n A) +
      ncl (cutPM n k (pcIterP (m := NS n k) n A)) = ncl A
    rw [Nat.add_assoc, h1]
    exact h2

/-- **The loop total, cabled**: `LM + n = n · (loops + closure circles of the level-1 reference)`. -/
theorem LM_add (dir : Bool) (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    LM dir k w n + n = n * (cableL1 dir (k + 1) w + ncl (cableRef1 dir (k + 1) w)) := by
  have hv' : ∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ k + 1 := fun l hl => ⟨(hv l hl).1, by have := (hv l hl).2; omega⟩
  obtain ⟨c1, c2⟩ := cableRefM_cab dir n (k + 1) w hv'
  obtain ⟨e1, e2⟩ := cableRefM_cast dir n w (NS_eq n k)
  have hcut := cutLM_add_ncl n k (cableRefM dir (NS n k) n w)
  have hn : ncl (cutPM n k (cableRefM dir (NS n k) n w)) = n := by
    rw [e1, c1]; exact ncl_cutPM_cab n k _ (NS_eq n k)
  have hA : ncl (cableRefM dir (NS n k) n w) = n * ncl (cableRef1 dir (k + 1) w) := by
    rw [e1, ncl_relab_cast, c1, ncl_cab]
  unfold LM
  rw [e2, c2, mul_add]
  omega

/-! ### Level one: the arc system of `StatesM.lean` is the pairing of the reference -/

namespace ArcM

/-- The point of an arc system for a boundary point: the bottom end of strand `i` is `2 i`, the top end `2 i + 1`. -/
def pt {N : ℕ} : Fin N ⊕ Fin N → ℕ := Sum.elim (fun i => 2 * (i : ℕ)) (fun i => 2 * (i : ℕ) + 1)

theorem pt_lt {N : ℕ} (u : Fin N ⊕ Fin N) : pt u < 2 * N := by
  rcases u with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp only [pt, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem pt_inj {N : ℕ} {u v : Fin N ⊕ Fin N} (h : pt u = pt v) : u = v := by
  rcases u with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
    simp only [pt, Sum.elim_inl, Sum.elim_inr] at h <;> first | omega | (congr 1; ext; simp only; omega)

theorem pt_surj {N z : ℕ} (hz : z < 2 * N) : ∃ u : Fin N ⊕ Fin N, pt u = z := by
  rcases Nat.even_or_odd' z with ⟨j, rfl | rfl⟩
  · exact ⟨Sum.inl ⟨j, by omega⟩, rfl⟩
  · exact ⟨Sum.inr ⟨j, by omega⟩, rfl⟩

/-- The arc system `p` is the pairing of the diagram `D`: two ends are joined iff they are equal or paired. -/
def IsPairing {N : ℕ} (p : ℕ → ℕ) (D : Part (Fin N) (Fin N)) : Prop :=
  ∀ u v, D u v ↔ (pt u = pt v ∨ p (pt u) = pt v)

theorem isPairing_init (N : ℕ) : IsPairing init (idP N) := by
  intro u v
  rw [idP_apply]
  rcases u with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
    simp only [idL, pt, init, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> omega

/-! #### Stacking `e` below a diagram -/

/-- A cap under a diagram, pointwise (the mirror of `comp_cup`). -/
theorem comp_capB_iff {γ : Type*} (n i : ℕ) (hi : i ≤ n) (x : Part (Fin n) γ) (u v : Fin (n + 2) ⊕ γ) :
    comp x (capP n i) u v ↔ addPt (dual x) (cupπ n i hi (Sum.swap u)) (cupπ n i hi (Sum.swap v)) := by
  rw [← dual_dual (comp x (capP n i)), dual_comp, dual_capP, comp_cup n i hi]
  exact Iff.rfl

/-- Points avoiding the two capped ends come from the diagram below the cap. -/
theorem skip_preimage {m l : ℕ} (hl : l ≤ m) (u : Fin (m + 2) ⊕ Fin (m + 2)) (h1 : pt u ≠ 2 * l)
    (h2 : pt u ≠ 2 * l + 2) : ∃ w : Fin m ⊕ Fin (m + 2), Sum.map (skip m l) id w = u := by
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩
  · simp only [pt, Sum.elim_inl] at h1 h2
    by_cases hjl : j < l
    · refine ⟨Sum.inl ⟨j, by omega⟩, ?_⟩
      simp [skip, hjl]
    · refine ⟨Sum.inl ⟨j - 2, by omega⟩, ?_⟩
      simp only [Sum.map_inl, skip, Sum.inl.injEq]
      rw [if_neg (by simp; omega)]
      ext; simp; omega
  · exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩

theorem pt_skip {m l : ℕ} (w : Fin m ⊕ Fin (m + 2)) :
    pt (Sum.map (skip m l) id w) ≠ 2 * l ∧ pt (Sum.map (skip m l) id w) ≠ 2 * l + 2 := by
  rcases w with ⟨j, hj⟩ | ⟨j, hj⟩
  · simp only [Sum.map_inl, skip, pt, Sum.elim_inl]
    split_ifs <;> simp <;> omega
  · simp only [Sum.map_inr, id, pt, Sum.elim_inr]; omega

theorem cupπ_swap_skip {m l : ℕ} (hl : l ≤ m) (w : Fin m ⊕ Fin (m + 2)) :
    cupπ (α := Fin (m + 2)) m l hl (Sum.swap (Sum.map (skip m l) id w)) = Sum.inl (Sum.swap w) := by
  rcases w with ⟨j, hj⟩ | ⟨j, hj⟩
  · simp only [Sum.map_inl, Sum.swap_inl, skip]
    split_ifs with h
    · rw [cupπ_lt m l hl j _ h]
    · rw [cupπ_ge m l hl (j + 2) _ (by omega)]
      simp
  · rfl

/-- **Stacking `e` below a diagram**, pointwise: the two new bottom ends are joined to each other only, and the other
ends are joined as in the diagram with its two old bottom ends `l`, `l + 1` joined. -/
theorem comp_eP_iff {m l : ℕ} (hl : l ≤ m) (D : Part (Fin (m + 2)) (Fin (m + 2))) (u v : Fin (m + 2) ⊕ Fin (m + 2)) :
    comp D (eP m l) u v ↔
      ((pt u = 2 * l ∨ pt u = 2 * l + 2) ∧ (pt v = 2 * l ∨ pt v = 2 * l + 2)) ∨
      (¬ (pt u = 2 * l ∨ pt u = 2 * l + 2) ∧ ¬ (pt v = 2 * l ∨ pt v = 2 * l + 2) ∧
        (D u v ∨ (D u (Sum.inl ⟨l, by omega⟩) ∧ D (Sum.inl ⟨l + 1, by omega⟩) v) ∨
          (D u (Sum.inl ⟨l + 1, by omega⟩) ∧ D (Sum.inl ⟨l, by omega⟩) v))) := by
  rw [eP, ← comp_assoc', comp_cupB m l hl, comp_capB_iff m l hl]
  have hS : ∀ u : Fin (m + 2) ⊕ Fin (m + 2), (pt u = 2 * l ∨ pt u = 2 * l + 2) →
      cupπ (α := Fin (m + 2)) m l hl (Sum.swap u) = Sum.inr () := by
    rintro (⟨j, hj⟩ | ⟨j, hj⟩) h
    · simp only [pt, Sum.elim_inl] at h
      exact cupπ_mid m l hl j hj (by omega)
    · simp only [pt, Sum.elim_inr] at h; omega
  by_cases hu : pt u = 2 * l ∨ pt u = 2 * l + 2 <;> by_cases hv : pt v = 2 * l ∨ pt v = 2 * l + 2
  · rw [hS u hu, hS v hv]; simp [hu, hv]
  · obtain ⟨w2, rfl⟩ := skip_preimage hl v (by tauto) (by tauto)
    rw [hS u hu, cupπ_swap_skip]; simp [hu, hv]
  · obtain ⟨w1, rfl⟩ := skip_preimage hl u (by tauto) (by tauto)
    rw [hS v hv, cupπ_swap_skip]; simp [hu, hv]
  · obtain ⟨w1, rfl⟩ := skip_preimage hl u (by tauto) (by tauto)
    obtain ⟨w2, rfl⟩ := skip_preimage hl v (by tauto) (by tauto)
    rw [cupπ_swap_skip, cupπ_swap_skip, addPt_inl_inl]
    simp only [hu, hv, false_or, false_and, not_false_eq_true, true_and]
    rcases w1 with _ | _ <;> rcases w2 with _ | _ <;> exact sup_pairS_iff _ _ _ _ _

theorem join_fst (a b : ℕ) (p : ℕ → ℕ) (z : ℕ) :
    (join a b p).1 z = if p a = b then p z else if z = p a then p b else if z = p b then p a else p z := by
  unfold join; by_cases h : p a = b <;> simp [h]

theorem join_snd (a b : ℕ) (p : ℕ → ℕ) : (join a b p).2 = if p a = b then 1 else 0 := by
  unfold join; by_cases h : p a = b <;> simp [h]

theorem capBelow_fst (a b : ℕ) (p : ℕ → ℕ) (c z : ℕ) :
    (capBelow a b (p, c)).1 z = if z = a then b else if z = b then a else (join a b p).1 z := rfl

theorem dual_apply {α β : Type*} (D : Part α β) (a b : β ⊕ α) : dual D a b ↔ D (Sum.swap a) (Sum.swap b) :=
  Iff.rfl

/-- The pairing, as an arithmetic fact about the arc system. -/
theorem inv_iff {S : ℕ → Prop} {p : ℕ → ℕ} (hp : Inv S p) {x y : ℕ} (hx : S x) (hy : S y) :
    p x = y ↔ p y = x := by
  obtain ⟨-, -, hx3⟩ := hp x hx
  obtain ⟨-, -, hy3⟩ := hp y hy
  constructor <;> rintro rfl <;> assumption

/-- The arithmetic of `capBelow`: the pairing after joining the ends `A`, `B` and pairing them again. -/
theorem capBelow_arith {p : ℕ → ℕ} {A B x y : ℕ} (hAB : A ≠ B) (x3 : p (p x) = x) (a2 : p A ≠ A)
    (a3 : p (p A) = A) (b2 : p B ≠ B) (b3 : p (p B) = B) :
    (((x = A ∨ x = B) ∧ (y = A ∨ y = B)) ∨ (¬ (x = A ∨ x = B) ∧ ¬ (y = A ∨ y = B) ∧
      ((x = y ∨ p x = y) ∨ ((x = A ∨ p x = A) ∧ (B = y ∨ p B = y)) ∨ ((x = B ∨ p x = B) ∧ (A = y ∨ p A = y))))) ↔
    (x = y ∨ (if x = A then B else if x = B then A else if p A = B then p x else
      if x = p A then p B else if x = p B then p A else p x) = y) := by
  grind

/-- The arithmetic of `join` away from the joined ends. -/
theorem join_arith {p : ℕ → ℕ} {X Y a b : ℕ} (hXY : X ≠ Y) (haX : a ≠ X) (haY : a ≠ Y) (hbX : b ≠ X)
    (hbY : b ≠ Y) (a3 : p (p a) = a) (x3 : p (p X) = X) (y3 : p (p Y) = Y) :
    ((a = b ∨ p a = b) ∨ ((a = X ∨ p a = X) ∧ (Y = b ∨ p Y = b)) ∨ ((a = Y ∨ p a = Y) ∧ (X = b ∨ p X = b))) ↔
    (a = b ∨ (if p X = Y then p a else if a = p X then p Y else if a = p Y then p X else p a) = b) := by
  grind

/-- **Stacking `e` below is `capBelow`.** -/
theorem isPairing_capBelow {m l : ℕ} (hl : l ≤ m) {p : ℕ → ℕ} {D : Part (Fin (m + 2)) (Fin (m + 2))}
    (hp : Inv (· < 2 * (m + 2)) p) (hD : IsPairing p D) (c : ℕ) :
    IsPairing (capBelow (2 * l) (2 * l + 2) (p, c)).1 (comp D (eP m l)) := by
  unfold IsPairing at hD
  intro u v
  rw [comp_eP_iff hl]
  simp only [hD]
  have pa : pt (Sum.inl ⟨l, by omega⟩ : Fin (m + 2) ⊕ Fin (m + 2)) = 2 * l := rfl
  have pb : pt (Sum.inl ⟨l + 1, by omega⟩ : Fin (m + 2) ⊕ Fin (m + 2)) = 2 * l + 2 := by simp [pt]; ring
  rw [pa, pb]
  generalize hx : pt u = x
  generalize hy : pt v = y
  have hxl : x < 2 * (m + 2) := hx ▸ pt_lt u
  have hyl : y < 2 * (m + 2) := hy ▸ pt_lt v
  have hA : 2 * l < 2 * (m + 2) := by omega
  have hB : 2 * l + 2 < 2 * (m + 2) := by omega
  obtain ⟨x1, x2, x3⟩ := hp x hxl
  obtain ⟨y1, y2, y3⟩ := hp y hyl
  obtain ⟨a1, a2, a3⟩ := hp _ hA
  obtain ⟨b1, b2, b3⟩ := hp _ hB
  rw [capBelow_fst, join_fst]
  exact capBelow_arith (by omega) x3 a2 a3 b2 b3

/-- **Stacking `e` below closes a loop exactly when the two joined ends were paired.** -/
theorem nloops_eP {m l : ℕ} (hl : l ≤ m) {p : ℕ → ℕ} {D : Part (Fin (m + 2)) (Fin (m + 2))}
    (hp : Inv (· < 2 * (m + 2)) p) (hD : IsPairing p D) :
    nloops D (eP m l) = (join (2 * l) (2 * l + 2) p).2 := by
  unfold IsPairing at hD
  have h1 : nloops D (eP m l) = nloops D (cupP m l) := by
    have := nloops_assoc D (cupP m l) (capP m l)
    rw [nloops_capB m l hl, nloops_cup m l hl] at this
    rw [eP]; omega
  rw [h1, ← nloops_dual D (cupP m l), dual_cupP]
  have pa : pt (Sum.inl ⟨l, by omega⟩ : Fin (m + 2) ⊕ Fin (m + 2)) = 2 * l := rfl
  have pb : pt (Sum.inl ⟨l + 1, by omega⟩ : Fin (m + 2) ⊕ Fin (m + 2)) = 2 * l + 2 := by simp [pt]; ring
  have hA : 2 * l < 2 * (m + 2) := by omega
  have hB : 2 * l + 2 < 2 * (m + 2) := by omega
  obtain ⟨a1, a2, a3⟩ := hp _ hA
  obtain ⟨b1, b2, b3⟩ := hp _ hB
  -- the relation of the capped join, read on `D`
  have rel : ∀ v : Fin (m + 2) ⊕ Fin m,
      (dual D ⊔ pairS (Sum.inr ⟨l, by omega⟩) (Sum.inr ⟨l + 1, by omega⟩)) (Sum.inr ⟨l, by omega⟩)
        (Sum.map id (skip m l) v) ↔
      (2 * l = pt (Sum.map (skip m l) id (Sum.swap v)) ∨ p (2 * l) = pt (Sum.map (skip m l) id (Sum.swap v))) ∨
      (2 * l + 2 = pt (Sum.map (skip m l) id (Sum.swap v)) ∨
        p (2 * l + 2) = pt (Sum.map (skip m l) id (Sum.swap v))) := by
    intro v
    have e : Sum.swap (Sum.map id (skip m l) v) = Sum.map (skip m l) id (Sum.swap v) := by
      rcases v with _ | _ <;> rfl
    refine (sup_pairS_iff (dual D) _ _ _ _).trans ?_
    simp only [dual_apply, Sum.swap_inr, e, hD, pa, pb]
    grind
  by_cases hpa : p (2 * l) = 2 * l + 2
  · have hj : (join (2 * l) (2 * l + 2) p).2 = 1 := by rw [join_snd, if_pos hpa]
    rw [hj]
    refine nloops_cap_of_not_reach m l hl (dual D) ?_
    rintro ⟨v, hv⟩
    rw [rel v] at hv
    obtain ⟨s1, s2⟩ := pt_skip (m := m) (l := l) (Sum.swap v)
    have hb : p (2 * l + 2) = 2 * l := by rw [← hpa]; exact a3
    omega
  · have hj : (join (2 * l) (2 * l + 2) p).2 = 0 := by rw [join_snd, if_neg hpa]
    rw [hj]
    refine nloops_cap_of_reach m l hl (dual D) ?_
    obtain ⟨u0, hu0⟩ := pt_surj a1
    obtain ⟨w0, rfl⟩ := skip_preimage hl u0 (by rw [hu0]; exact a2) (by rw [hu0]; exact hpa)
    refine ⟨Sum.swap w0, ?_⟩
    rw [rel, Sum.swap_swap, hu0]
    exact Or.inl (Or.inr rfl)

/-- `e` at gap `j` (strands `j`, `j + 1`, numbered from `1`) below a diagram, on any number of strands. -/
theorem isPairing_eRef {N j : ℕ} (h1 : 1 ≤ j) (h2 : j + 1 ≤ N) {p : ℕ → ℕ} {D : Part (Fin N) (Fin N)}
    (hp : Inv (· < 2 * N) p) (hD : IsPairing p D) (c : ℕ) :
    IsPairing (capBelow (2 * (j - 1)) (2 * j) (p, c)).1 (comp D (eRef N j)) ∧
      nloops D (eRef N j) = (join (2 * (j - 1)) (2 * j) p).2 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have he : eRef (m + 2) (l + 1) = eP m l := by simp [eRef, show l ≤ m by omega]
  rw [he, show 2 * (l + 1 - 1) = 2 * l by omega, show 2 * (l + 1) = 2 * l + 2 by ring]
  exact ⟨isPairing_capBelow (by omega) hp hD c, nloops_eP (by omega) hp hD⟩

/-- **The automaton computes the level-`1` reference and its loops.** -/
theorem isPairing_runM (k : ℕ) (dir : Bool) : ∀ w : List ℤ, Valid k w →
    IsPairing (runM k dir w).1 (cableRef1 dir (k + 1) w) ∧ (runM k dir w).2 = cableL1 dir (k + 1) w
  | [], _ => ⟨isPairing_init _, rfl⟩
  | l :: w, hv => by
    obtain ⟨ih1, ih2⟩ := isPairing_runM k dir w hv.tail
    obtain ⟨hl1, hl2⟩ := hv.head
    have hinv := inv_runM k dir w
    change IsPairing (step k dir l (runM k dir w)).1
        (comp (cableRef1 dir (k + 1) w) (xRef dir (decide (0 < l)) (k + 1) l.natAbs)) ∧
      (step k dir l (runM k dir w)).2 =
        cableL1 dir (k + 1) w + nloops (cableRef1 dir (k + 1) w) (xRef dir (decide (0 < l)) (k + 1) l.natAbs)
    unfold step
    by_cases hd : decide (0 < l) = dir
    · rw [if_neg (by tauto)]
      simp only [xRef, hd, if_true, comp_idP, nloops_idP_right, add_zero]
      exact ⟨ih1, ih2⟩
    · rw [if_pos ⟨hl1, hl2, hd⟩]
      simp only [xRef, hd, if_false]
      obtain ⟨r1, r2⟩ := isPairing_eRef (N := k + 1) hl1 (by omega) hinv ih1 (runM k dir w).2
      exact ⟨r1, by rw [capBelow, ih2, r2]⟩

/-! #### Closing the strands -/

theorem card_sup_pairS_of_rel {V : Type*} (r : Setoid V) {x y : V} (h : r x y) :
    Nat.card (Quotient (r ⊔ pairS x y)) = Nat.card (Quotient r) := by
  have hle : pairS x y ≤ r := Setoid.eqvGen_le fun u w ⟨hu, hw⟩ => by subst hu hw; exact h
  rw [sup_eq_left.2 hle]

theorem card_sup_pairS_of_not {V : Type*} [Finite V] (r : Setoid V) {x y : V} (h : ¬ r x y) :
    Nat.card (Quotient (r ⊔ pairS x y)) + 1 = Nat.card (Quotient r) := by
  classical
  have hle := ncard_innerSet_le_sup_pairS r x y ∅
  rw [innerSet_empty, innerSet_empty, Set.ncard_univ, Set.ncard_univ] at hle
  have hs : ∀ a b, r a b → (r ⊔ pairS x y) a b := fun a b hab => (le_sup_left : r ≤ r ⊔ pairS x y) hab
  let φ : Quotient r → Quotient (r ⊔ pairS x y) := Quotient.map id hs
  have hsurj : Surjective φ := by
    rintro ⟨q⟩; exact ⟨Quotient.mk r q, rfl⟩
  have hninj : ¬ Injective φ := fun hi => h (Quotient.exact (hi (Quotient.sound
    ((le_sup_right : pairS x y ≤ r ⊔ pairS x y) (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)) :
      φ (Quotient.mk r x) = φ (Quotient.mk r y))))
  haveI := Fintype.ofFinite (Quotient r)
  haveI := Fintype.ofFinite (Quotient (r ⊔ pairS x y))
  have hlt := Fintype.card_lt_of_surjective_not_injective φ hsurj hninj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle ⊢
  omega

/-- A pairing of `2N` points has `N` classes. -/
theorem card_quotient_of_isPairing {N : ℕ} {p : ℕ → ℕ} {D : Part (Fin N) (Fin N)} (hp : Inv (· < 2 * N) p)
    (hD : IsPairing p D) : Nat.card (Quotient D) = N := by
  classical
  set f : Fin N ⊕ Fin N → ℕ := fun u => min (pt u) (p (pt u)) with hf
  have hker : D = Setoid.ker f := by
    ext u v
    rw [hD, Setoid.ker_def]
    show _ ↔ min (pt u) (p (pt u)) = min (pt v) (p (pt v))
    have hx := pt_lt u
    have hy := pt_lt v
    obtain ⟨x1, x2, x3⟩ := hp _ hx
    obtain ⟨y1, y2, y3⟩ := hp _ hy
    grind
  set S := (Finset.range (2 * N)).filter (fun z => z < p z) with hS
  set T := (Finset.range (2 * N)).filter (fun z => p z < z) with hT
  have hrange : Set.range f = ↑S := by
    ext z
    simp only [Set.mem_range, hS, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, rfl⟩
      have hx := pt_lt u
      obtain ⟨x1, x2, x3⟩ := hp _ hx
      simp only [hf]
      rcases Nat.lt_or_ge (pt u) (p (pt u)) with h1 | h1
      · rw [min_eq_left h1.le]; exact ⟨hx, h1⟩
      · rw [min_eq_right h1, x3]; exact ⟨x1, by omega⟩
    · rintro ⟨hz, hz'⟩
      obtain ⟨u, hu⟩ := pt_surj hz
      exact ⟨u, by simp only [hf, hu]; exact min_eq_left hz'.le⟩
  have hcard : Nat.card (Quotient D) = S.card := by
    rw [hker, Nat.card_congr (Setoid.quotientKerEquivRange f), hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hST : S.card + T.card = 2 * N := by
    rw [← Finset.card_union_of_disjoint]
    · have : S ∪ T = Finset.range (2 * N) := by
        ext z
        simp only [hS, hT, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
        · intro h
          have := (hp z h).2.1
          rcases Nat.lt_or_gt_of_ne this with h1 | h1
          · exact Or.inr ⟨h, h1⟩
          · exact Or.inl ⟨h, h1⟩
      rw [this, Finset.card_range]
    · rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [hS, hT, Finset.mem_filter] at h1 h2
      omega
  have hTS : T = S.image p := by
    ext z
    simp only [hS, hT, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨z1, -, z3⟩ := hp z h1
      exact ⟨p z, ⟨z1, by rw [z3]; exact h2⟩, z3⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      obtain ⟨y1, -, y3⟩ := hp y h1
      exact ⟨y1, by rw [y3]; exact h2⟩
  have hinj : Set.InjOn p ↑S := by
    intro a ha b hb hab
    simp only [hS, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
    have := congrArg p hab
    rwa [(hp a ha.1).2.2, (hp b hb.1).2.2] at this
  rw [hTS, Finset.card_image_of_injOn hinj] at hST
  omega

/-- `D` with the strands `< i` closed. -/
@[implicit_reducible] def Rcl {N : ℕ} (D : Part (Fin N) (Fin N)) (i : ℕ) : Setoid (Fin N ⊕ Fin N) :=
  D ⊔ clS (fun x : Fin N => (x : ℕ) < i)

theorem clS_lt_succ (N i : ℕ) (hi : i < N) :
    clS (fun x : Fin N => (x : ℕ) < i + 1) =
      clS (fun x : Fin N => (x : ℕ) < i) ⊔ pairS (Sum.inr ⟨i, hi⟩) (Sum.inl ⟨i, hi⟩) := by
  ext u w
  rw [sup_pairS_iff]
  simp only [clS_iff]
  rcases u with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases w with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq,
      false_or] <;> omega

theorem Rcl_succ {N : ℕ} (D : Part (Fin N) (Fin N)) (i : ℕ) (hi : i < N) :
    Rcl D (i + 1) = Rcl D i ⊔ pairS (Sum.inr ⟨i, hi⟩) (Sum.inl ⟨i, hi⟩) := by
  rw [Rcl, Rcl, clS_lt_succ N i hi, sup_assoc]

theorem Rcl_zero {N : ℕ} (D : Part (Fin N) (Fin N)) : Rcl D 0 = D := by
  rw [Rcl, sup_eq_left]
  rintro u w (rfl | ⟨h, -⟩)
  · exact D.refl' u
  · exact absurd h (Nat.not_lt_zero _)

theorem Rcl_all {N : ℕ} (D : Part (Fin N) (Fin N)) : Rcl D N = D ⊔ closer (Fin N) := by
  rw [Rcl]
  congr 1
  ext u w
  rw [clS_iff]
  show _ ↔ Sum.elim id id u = Sum.elim id id w
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · rfl
    · exact h
  · intro h; exact Or.inr ⟨(Sum.elim id id u).isLt, h⟩

/-- **Closing strand by strand counts the classes.**  With the strands `< i` of `D` closed, and `p` the pairing of
the remaining ends, closing the remaining `r` strands one at a time closes `closeN r i p` circles, and the classes
now plus those circles are the closure circles of `D` plus `r`. -/
theorem closeN_card {N : ℕ} (D : Part (Fin N) (Fin N)) : ∀ (r i : ℕ) (p : ℕ → ℕ), i + r = N →
    Inv (fun z => 2 * i ≤ z ∧ z < 2 * N) p →
    (∀ u v : Fin N ⊕ Fin N, 2 * i ≤ pt u → 2 * i ≤ pt v → (Rcl D i u v ↔ pt u = pt v ∨ p (pt u) = pt v)) →
    Nat.card (Quotient (Rcl D i)) + closeN r i p = ncl D + r
  | 0, i, p, hN, _, _ => by
    obtain rfl : i = N := by omega
    rw [Rcl_all]; rfl
  | r + 1, i, p, hN, hp, hR => by
    have hi : i < N := by omega
    have px : pt (Sum.inr ⟨i, hi⟩ : Fin N ⊕ Fin N) = 2 * i + 1 := rfl
    have py : pt (Sum.inl ⟨i, hi⟩ : Fin N ⊕ Fin N) = 2 * i := rfl
    have hxl : 2 * i ≤ 2 * i + 1 ∧ 2 * i + 1 < 2 * N := ⟨by omega, by omega⟩
    have hyl : 2 * i ≤ 2 * i ∧ 2 * i < 2 * N := ⟨le_rfl, by omega⟩
    obtain ⟨x1, x2, -⟩ := hp _ hxl
    obtain ⟨y1, y2, -⟩ := hp _ hyl
    have hxy : Rcl D i (Sum.inr ⟨i, hi⟩) (Sum.inl ⟨i, hi⟩) ↔ p (2 * i + 1) = 2 * i := by
      rw [hR _ _ (by rw [px]; omega) (by rw [py]), px, py]; omega
    -- the pairing after the join
    have hinv' : Inv (fun z => 2 * (i + 1) ≤ z ∧ z < 2 * N) (join (2 * i + 1) (2 * i) p).1 :=
      (inv_join hp hxl hyl (by omega)).congr fun z => by omega
    have hR' : ∀ u v : Fin N ⊕ Fin N, 2 * (i + 1) ≤ pt u → 2 * (i + 1) ≤ pt v →
        (Rcl D (i + 1) u v ↔ pt u = pt v ∨ (join (2 * i + 1) (2 * i) p).1 (pt u) = pt v) := by
      intro u v hu hv
      rw [Rcl_succ D i hi]
      refine (sup_pairS_iff _ _ _ _ _).trans ?_
      rw [hR u v (by omega) (by omega), hR u _ (by omega) (by rw [px]; omega),
        hR _ v (by rw [py]) (by omega), hR u _ (by omega) (by rw [py]), hR _ v (by rw [px]; omega) (by omega), px, py]
      have hul : 2 * i ≤ pt u ∧ pt u < 2 * N := ⟨by omega, pt_lt u⟩
      have hvl : 2 * i ≤ pt v ∧ pt v < 2 * N := ⟨by omega, pt_lt v⟩
      obtain ⟨u1, u2, u3⟩ := hp _ hul
      obtain ⟨v1, v2, v3⟩ := hp _ hvl
      obtain ⟨-, -, x3⟩ := hp _ hxl
      obtain ⟨-, -, y3⟩ := hp _ hyl
      rw [join_fst]
      exact join_arith (by omega) (by omega) (by omega) (by omega) (by omega) u3 x3 y3
    have ih := closeN_card D r (i + 1) _ (by omega) hinv' hR'
    rw [Rcl_succ D i hi] at ih
    simp only [closeN]
    by_cases hc : p (2 * i + 1) = 2 * i
    · have hj : (join (2 * i + 1) (2 * i) p).2 = 1 := by rw [join_snd, if_pos hc]
      rw [card_sup_pairS_of_rel _ (hxy.2 hc)] at ih
      rw [hj]; omega
    · have hj : (join (2 * i + 1) (2 * i) p).2 = 0 := by rw [join_snd, if_neg hc]
      have := card_sup_pairS_of_not (Rcl D i) (fun h => hc (hxy.1 h))
      rw [hj]; omega

/-- **`closeN` counts the closure circles** of the diagram whose pairing it is given. -/
theorem closeN_eq_ncl {N : ℕ} {p : ℕ → ℕ} {D : Part (Fin N) (Fin N)} (hp : Inv (· < 2 * N) p)
    (hD : IsPairing p D) : closeN N 0 p = ncl D := by
  have h := closeN_card D N 0 p (by omega) (hp.congr fun z => by omega) (fun u v _ _ => by rw [Rcl_zero]; exact hD u v)
  rw [Rcl_zero, card_quotient_of_isPairing hp hD] at h
  omega

end ArcM

open ArcM

/-- **The circles of the state are the loops and closure circles of the level-`1` reference.** -/
theorem stateCirclesM_eq (k : ℕ) (dir : Bool) (w : List ℤ) (hv : Valid k w) :
    stateCirclesM k dir w = cableL1 dir (k + 1) w + ncl (cableRef1 dir (k + 1) w) := by
  obtain ⟨h1, h2⟩ := isPairing_runM k dir w hv
  unfold stateCirclesM
  rw [h2, closeN_eq_ncl (inv_runM k dir w) h1]

/-- The loop total is `n` times the circles of the state, less one. -/
theorem LM_eq (dir : Bool) (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    LM dir k w n = n * (stateCirclesM k dir w - 1) := by
  have h := LM_add dir k w hv n
  rw [← stateCirclesM_eq k dir w hv] at h
  rw [Nat.mul_sub_one]
  omega

/-- **The cabling lemma, `k + 1` strands, all-A.**  `LAM k w n = n (sAM k w − 1)`. -/
theorem LAM_eq (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) : LAM k w n = n * (sAM k w - 1) :=
  LM_eq true k w hv n

/-- **The cabling lemma, `k + 1` strands, all-B.**  `LBM k w n = n (sBM k w − 1)`. -/
theorem LBM_eq (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) : LBM k w n = n * (sBM k w - 1) :=
  LM_eq false k w hv n

/-- On three strands the loop totals are those of `LeBand.lean`. -/
theorem LAM_two (w : List ℤ) (hv : Valid 2 w) (n : ℕ) : LAM 2 w n = LA w n := by
  rw [LAM_eq 2 w hv, LA_eq, sAM_two w hv]

theorem LBM_two (w : List ℤ) (hv : Valid 2 w) (n : ℕ) : LBM 2 w n = LB w n := by
  rw [LBM_eq 2 w hv, LB_eq, sBM_two w hv]

/-! ### Le's window, `k + 1` strands -/

/-- The top of Le's `A`-window on `k + 1` strands: `|w| n² + 2n (sAM k w − 1) − wr (n² + 2n)`. -/
def leHiM (k : ℕ) (w : List ℤ) (n : ℕ) : ℤ :=
  (w.length : ℤ) * (n : ℤ) ^ 2 + 2 * (n : ℤ) * ((sAM k w : ℤ) - 1) - Engine.writhe w * ((n : ℤ) ^ 2 + 2 * n)

/-- The bottom of Le's `A`-window on `k + 1` strands: `−|w| n² − 2n (sBM k w − 1) − wr (n² + 2n)`. -/
def leLoM (k : ℕ) (w : List ℤ) (n : ℕ) : ℤ :=
  -((w.length : ℤ) * (n : ℤ) ^ 2) - 2 * (n : ℤ) * ((sBM k w : ℤ) - 1) - Engine.writhe w * ((n : ℤ) ^ 2 + 2 * n)

/-- **Le's degree bound with its centre, `k + 1` strands.**  For every word with letters `±1, …, ±k` and every
colour `n`, the exponents of `jonesPolyM k w n` lie in `[leLoM k w n, leHiM k w n]`. -/
theorem jonesPolyM_supportedIn_le (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    SupportedIn (jonesPolyM k w n) (leLoM k w n) (leHiM k w n) := by
  have hA : (LAM k w n : ℤ) = n * ((sAM k w : ℤ) - 1) := by
    rw [LAM_eq k w hv, Nat.cast_mul, Nat.cast_sub (one_le_sAM k w), Nat.cast_one]
  have hB : (LBM k w n : ℤ) = n * ((sBM k w : ℤ) - 1) := by
    rw [LBM_eq k w hv, Nat.cast_mul, Nat.cast_sub (one_le_sBM k w), Nat.cast_one]
  have h := jonesPolyM_supportedIn_LA k w hv n
  rw [hA, hB] at h
  intro e he
  have := Finset.mem_Icc.mp (h he)
  rw [Finset.mem_Icc, leLoM, leHiM]
  constructor <;> linarith [this.1, this.2]

/-- On three strands the window is the 3-strand one. -/
theorem leHiM_two (w : List ℤ) (hv : Valid 2 w) (n : ℕ) : leHiM 2 w n = leHiA w n := by
  rw [leHiM, leHiA, sAM_two w hv]

theorem leLoM_two (w : List ℤ) (hv : Valid 2 w) (n : ℕ) : leLoM 2 w n = leLoA w n := by
  rw [leLoM, leLoA, sBM_two w hv]

example : leHiM 3 [1, -2, 3] 2 = 3 * 4 + 2 * 2 * (3 - 1) - 1 * (4 + 4) := by decide

end JonesRec.Recon.Le

#print axioms JonesRec.Recon.Le.good_cableRM
#print axioms JonesRec.Recon.Le.good_cutRM
#print axioms JonesRec.Recon.Le.jonesPolyM_supportedIn_LA
#print axioms JonesRec.Recon.Le.cableRefM_cab
#print axioms JonesRec.Recon.Le.ncl_cutPM_cab
#print axioms JonesRec.Recon.Le.LM_add
#print axioms JonesRec.Recon.Le.ArcM.comp_eP_iff
#print axioms JonesRec.Recon.Le.ArcM.isPairing_runM
#print axioms JonesRec.Recon.Le.ArcM.closeN_eq_ncl
#print axioms JonesRec.Recon.Le.stateCirclesM_eq
#print axioms JonesRec.Recon.Le.LAM_eq
#print axioms JonesRec.Recon.Le.LBM_eq
#print axioms JonesRec.Recon.Le.LAM_two
#print axioms JonesRec.Recon.Le.LBM_two
#print axioms JonesRec.Recon.Le.jonesPolyM_supportedIn_le
#print axioms JonesRec.Recon.Le.leHiM_two
#print axioms JonesRec.Recon.Le.leLoM_two
