import JonesRec.Ore.Sys.System

/-!
# The rank-witness check of the system route, evaluated natively

`Sys/System.lean`'s `WitCheck c r w` is written for `decide +kernel`: its matrix `witnessML` evaluates `r_l` by
`hornerZ` (integer coefficients cast into `ZMod p` at every use) and recomputes the last companion row inside every
compound entry.  Compiled code evaluates it call-by-value, so this file gives an equivalent check `WitCheckF` in which
the reductions `r_l mod p` are computed once (`redLists`, evaluated by `hornerL`) and the last companion row once per
point (`lvecF`, `witLoopF`), and proves `WitCheckF c r w → WitCheck c r w` (`witCheck_of_F`): the loops agree
step by step.

The witness hint's inverse `B = 𝕄⁻¹ mod p` need not be supplied: `mkWit` fills it by Gauss–Jordan elimination
(`gjInv`, an unverified function whose output is only ever checked by `𝕄 B = 1`).

**Headlines** (namespace `JonesRec.Ore.Native`).
* `hornerL`, `redLists`, `rvOf`, `lvecF`, `witLoopF`, `witnessMLF`, **`witnessMLF_eq`**.
* `witMatF`, **`WitCheckF`** (decidable), **`witCheck_of_F`**; `gjInv`, `mkWit`.

No `native_decide` here.
-/

namespace JonesRec.Ore.Native

open Polynomial JonesRec.Ore JonesRec.Ore.Sys JonesRec.Ore.DCurv

section Loop

variable {K : Type*} [CommRing K]

/-- Horner evaluation of a coefficient list over `K`. -/
def hornerL : List K → K → K
  | [], _ => 0
  | c :: l, y => c + y * hornerL l y

lemma hornerL_map (l : List ℤ) (y : K) : hornerL (l.map (Int.cast : ℤ → K)) y = hornerZ l y := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.map_cons, hornerL, ih, hornerZ]

/-- `lvec` with the inverse of `r_n(x)` computed once. -/
def lvecF (n : ℕ) (rv : ℕ → K → K) (iv : K → K) (x : K) : List K :=
  let c := iv (rv n x)
  (List.range n).map fun l => -(rv l x * c)

lemma lvecF_eq {n : ℕ} {rv rv' : ℕ → K → K} (h : ∀ l ≤ n, ∀ y, rv' l y = rv l y) (iv : K → K) (x : K) :
    lvecF n rv' iv x = lvec n rv iv x := by
  rw [lvecF, lvec, h n le_rfl]
  exact List.map_congr_left fun l hl => by rw [h l (by simp at hl; omega)]

variable [DecidableEq K]

/-- `witLoop` with the last companion row computed once per point. -/
def witLoopF (k' n : ℕ) (L : List (List ℕ)) (rv : ℕ → K → K) (numv denv Dv iv : K → K) (g D0i : K)
    (eL : List K) : ℕ → ℕ → K → K → List (List K) → List (List K) → List (List K)
  | 0, _, _, _, _, acc => acc
  | fuel + 1, j, x, s, V, acc =>
    let lv := lvecF n rv iv x
    witLoopF k' n L rv numv denv Dv iv g D0i eL fuel (j + 1) (x * g) (s * (denv x * iv (numv x)))
      (mulL L.length (compL k' n L fun l => lv.getD l 0) V)
      (addL acc (smulL (eL.getD j 0 * s * (Dv x * D0i)) V))

lemma witLoopF_eq (k' n : ℕ) (L : List (List ℕ)) {rv rv' : ℕ → K → K} (h : ∀ l ≤ n, ∀ y, rv' l y = rv l y)
    (numv denv Dv iv : K → K) (g D0i : K) (eL : List K) :
    ∀ fuel j x s V acc, witLoopF k' n L rv' numv denv Dv iv g D0i eL fuel j x s V acc =
      witLoop k' n L rv numv denv Dv iv g D0i eL fuel j x s V acc
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, j, x, s, V, acc => by
    rw [witLoopF, witLoop, lvecF_eq h]
    exact witLoopF_eq k' n L h numv denv Dv iv g D0i eL fuel _ _ _ _ _

/-- `witnessML` through `witLoopF`. -/
def witnessMLF (k' n : ℕ) (rv : ℕ → K → K) (numv denv Dv iv : K → K) (g x₀ : K) (d : ℕ) : List (List K) :=
  let L := subsL (k' + 1) n
  witLoopF k' n L rv numv denv Dv iv g (iv (Dv x₀)) (orbEL g d) (d + 2) 0 x₀ 1 (idL L.length) (zeroL L.length)

theorem witnessMLF_eq {k' n : ℕ} {rv rv' : ℕ → K → K} (h : ∀ l ≤ n, ∀ y, rv' l y = rv l y)
    (numv denv Dv iv : K → K) (g x₀ : K) (d : ℕ) :
    witnessMLF k' n rv' numv denv Dv iv g x₀ d = witnessML k' n rv numv denv Dv iv g x₀ d :=
  witLoopF_eq k' n _ h _ _ _ _ _ _ _ _ _ _ _ _ _

end Loop

/-! ## The check -/

/-- The coefficient lists `r_l mod p`, `l ≤ n`. -/
def redLists (p : ℕ) (r : ℕ → List ℤ) (n : ℕ) : List (List (ZMod p)) :=
  (List.range (n + 1)).map fun l => (r l).map (Int.cast : ℤ → ZMod p)

/-- `r_l(y)` from the reduced lists. -/
def rvOf {p : ℕ} (rp : List (List (ZMod p))) (l : ℕ) (y : ZMod p) : ZMod p := hornerL (rp.getD l []) y

lemma rvOf_redLists {p : ℕ} (r : ℕ → List ℤ) (n : ℕ) : ∀ l ≤ n, ∀ y : ZMod p,
    rvOf (redLists p r n) l y = hornerZ (r l) y := by
  intro l hl y
  rw [rvOf, redLists, getD_range_map _ _ (by omega : l < n + 1), hornerL_map]

/-- The witness matrix `𝕄` of the hint `w`, computed by `witnessMLF` from the reduced lists. -/
def witMatF (c : SysCert) (r : ℕ → List ℤ) (w : WitHint) : List (List (ZMod w.p)) :=
  witnessMLF (c.k - 1) c.n (rvOf (redLists w.p r c.n)) w.numv w.denv
    (DvOf w.p c.g c.orbits (List.replicate c.orbits.length 0)) (invZ w.p) ((c.g : ℤ) : ZMod w.p)
    ((w.x0 : ℕ) : ZMod w.p) w.d

/-- **`WitCheck` for compiled evaluation**: the same conjuncts, with `witMatF` for `witnessML`. -/
def WitCheckF (c : SysCert) (r : ℕ → List ℤ) (w : WitHint) : Prop :=
  c.dcl (List.replicate c.orbits.length 0) w.t0 = w.d ∧ c.classConst w.t0 = w.phi ∧
  gammaOf c.roots0 w.t0 = w.gam ∧ 2 < w.p ∧ w.p < 2 ^ 64 ∧ ((w.x0 : ℕ) : ZMod w.p) ≠ 0 ∧
  ((c.g : ℤ) : ZMod w.p) ≠ 0 ∧ (∀ y ∈ ptsL ((c.g : ℤ) : ZMod w.p) ((c.g : ℤ) : ZMod w.p) w.d, y ≠ 1) ∧
  (∀ y ∈ ptsL ((c.g : ℤ) : ZMod w.p) ((w.x0 : ℕ) : ZMod w.p) (w.d + 1),
    hornerZ (r c.n) y ≠ 0 ∧ w.numv y ≠ 0 ∧ DvOf w.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0) ∧
  Shape (subsL (c.k - 1 + 1) c.n).length w.BL ∧
  mulL (subsL (c.k - 1 + 1) c.n).length (witMatF c r w) w.BL = idL (subsL (c.k - 1 + 1) c.n).length

instance (c : SysCert) (r : ℕ → List ℤ) (w : WitHint) : Decidable (WitCheckF c r w) := by
  unfold WitCheckF Shape; infer_instance

/-- **The compiled check implies the kernel check.** -/
theorem witCheck_of_F {c : SysCert} {r : ℕ → List ℤ} {w : WitHint} (h : WitCheckF c r w) : WitCheck c r w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  rw [witMatF, witnessMLF_eq (rvOf_redLists r c.n)] at h11
  exact h11

/-! ## The inverse, by Gauss–Jordan elimination (unverified: only its product with `𝕄` is trusted) -/

/-- One elimination step on the augmented rows at column `c`. -/
def gjStep {p : ℕ} (m : ℕ) (rows : List (List (ZMod p))) (c : ℕ) : List (List (ZMod p)) :=
  match (List.range m).find? (fun i => decide (c ≤ i) && decide ((rows.getD i []).getD c 0 ≠ 0)) with
  | none => rows
  | some piv =>
    let prow0 := rows.getD piv []
    let inv := (prow0.getD c 0)⁻¹
    let prow := prow0.map (· * inv)
    let rows := (rows.set piv (rows.getD c [])).set c prow
    rows.mapIdx fun i row =>
      if i = c then row else
        let f := row.getD c 0
        if f = 0 then row else List.zipWith (fun a b => a - f * b) row prow

/-- `A⁻¹ mod p` as a list of rows of values in `[0, p)` (unverified). -/
def gjInv (p : ℕ) (A : List (List (ZMod p))) : List (List ℕ) :=
  let m := A.length
  let aug := (List.range m).map fun i => A.getD i [] ++ (List.range m).map fun j => if i = j then (1 : ZMod p) else 0
  ((List.range m).foldl (gjStep m) aug).map fun row => (row.drop m).map (·.val)

/-- A witness hint whose inverse `B` is computed (by `gjInv`) from the witness matrix itself. -/
def mkWit (c : SysCert) (r : ℕ → List ℤ) (t0 : List ℕ) (d : ℕ) (phi : ℚ) (gam : ℤ) (p x0 : ℕ) : WitHint :=
  let w0 : WitHint := ⟨t0, d, phi, gam, p, x0, []⟩
  { w0 with B := gjInv p (witMatF c r w0) }

end JonesRec.Ore.Native
