import JonesRec.Engine.Plat.Data
import Std.Data.HashMap.Lemmas

/-!
# The general plat engine as an executable specification

`skein/modjones.py`'s `plat_closure_general` (and its sparse form) evaluates `⟨caps| ρ(word) |cups⟩` for a plat on
`L = 2b` strands of colour `n`: the state is a vector on the **admissible left-comb label paths**, the bottom cups
give the initial vector, each letter acts on one label through a 6j block, and the top caps with the comb norm give
the closure.  This file is that algorithm as Lean functions over a field `K` with a chosen `A : K`, written to be
read against the Python line by line, as `Engine/Algorithm.lean` is for the 3-strand engine.  That the Python IS
this algorithm is checked by `Engine/Plat/Check.lean` (outside the library build) and `skein/test_lean_engine.py`;
it is evidence, not proof.

* **Paths.**  A path is a list `p = [c 0, c 1, …, c L]` with `c 0 = 0`, `c L = 0` and `(c m, n, c (m+1))`
  admissible, `c m` being the fusion of the first `m` cables (the Python's `c_k` is `c (k+1)` here).  `paths n L`
  lists them by a pruned depth-first search; `mem_paths` characterises them (`AP`) and `paths_nodup` says the list
  has no repeats.  The rest of that section is the bookkeeping of labels under `set`, cup insertion (`insPath`)
  and deletion (`delPath`), and the admissibility of the paths they produce.
* **Blocks.**  A letter `±j` acts on the label `c j` inside the block `(c (j−1), n, n; c (j+1))`: `chY x n z` are the
  labels `y` of the block, `chE x n z` its fusion channels, and `blk` is the Python `generator_block`,
  `R[y, y'] = ∑_e F[y,e] tw_e wE_e F[y',e] Dy[y']` with the direct 6j family `F = Engine.recouple`.
* **Cups.**  `cupVec plan` is the vector of an insertion plan (`Data.lean`, `planOf`): the head is the first cup
  peeled, after cable `m`; its amplitude is `cupAmp` (`cup_amplitudes`), and it forces `c (m+2) = c m`.
* **The closure.**  `closureP A n L bot top w = ∑_p cupVec top p · metric p · V p`, with `V` the bottom cup vector
  pushed through the word.  The state is **tabulated after every letter** (`stepT`) in a hash table keyed by the
  path (`tab`, `look`): read as a function instead, the fold of letters re-evaluates the previous state once per
  channel and the cost is exponential in the word length.  Each letter's blocks are tabulated too (`blkTab`, one
  entry per `(x, z, y, y')` the paths need), as the Python caches its blocks.  `look_tab` and `blkTab_getD` say the
  tables read back the functions they were built from, `stepT_tab` that a tabulated letter is `letterStep`, and
  `closureP_eq` rewrites the closure into the function form the proofs use.
* **The engine.**  `EngineP.closure A P n` runs `closureP` on the plans of the plat's pairings (`cupPlan`), and
  `EngineP.jones` normalises it exactly as `Engine.jones` does: framing factor `A^{−wr·n(n+2)}` with `wr` the plat
  writhe, the sign `(−1)^{n(wr+1)}`, and division by `[n + 1]`.  `EngineP.closure_ofBraid`: on a Markov closure the
  plans are the nested plan (`planOf_nested`), and `EngineP.jones_ofBraid`: the writhe is the exponent sum.
* **Genericity.**  `platGenOrder b n = b·n + 1` is the largest `k` with `[k]` among the engine's divisors, and
  `EngineGenericP A b n` asks `[k] ≠ 0` for `1 ≤ k ≤ platGenOrder b n`.  The order is read off the definitions, as
  follows; it is not itself a theorem (the theorem that the engine computes the invariant at such points is proved
  from the transcendental point, as `Recon/Specialise.lean` does for the 3-strand engine).  Every label of an
  admissible path is at most `b·n` (`AP.lab_le_bn`, from `c m ≤ min(m, L − m)·n`).  The engine divides by
  `A² − A⁻²` (inside every `[k]`), by `[n + 1]` (in `jones`), by factorials `[v]!` of labels `v ≤ b·n` (inside theta
  nets, and in `tet`, whose other inverted factorials are differences of face sums, again at most a label), by
  `Δ_e = ±[e + 1]` with `e ≤ 2n` (in `wE`), by `Δ_c` with `c ≤ b·n` (in `metric`), and by theta nets `θ(a, b, c)`,
  which are nonzero exactly when `[k] ≠ 0` for `k ≤ (a + b + c)/2 + 1`.  The nets it divides by are `θ(x, n, y)` for
  adjacent labels (in `dY`), `θ(x, z, e)` for labels two apart with `(x, e, z)` admissible, `e ≤ 2n` (in
  `recouple`), and `θ(n, n, e)`; each has `(a + b + c)/2 ≤ b·n` (for `b = 1` only `e = 0` occurs).  The norm of the
  path `c m = min(m, L − m)·n` divides by `Δ_{bn} = ±[bn + 1]`, so the order is attained for every word.
  `Engine/Plat/Check.lean` recomputes the largest divisor index by walking the engine's own loops, over the paths
  for small cases and over all label triples the paths allow for `b ≤ 6`, `n ≤ 6`; both give `b·n + 1`.  At
  `b = 3` it is the 3-strand engine's `3n + 1` (`platGenOrder_three`).  The categorical identity with the
  Kauffman–Lins bracket asks for more (`[k] ≠ 0` up to `2bn + 2`, for the Jones–Wenzl projectors on all `2bn`
  strands); that is a condition at the transcendental point, not a divisor of the engine.
-/

namespace JonesRec.Engine.Plat

open TLC
open TLC.TLCat (Adm)

/-! ### Channels of a block -/

/-- The y-channels of the block `(x, n, n; z)`: labels `y` with `(x, n, y)` and `(y, n, z)` admissible. -/
def chY (x n z : ℕ) : List ℕ := (List.range (x + n + 1)).filter fun y => Engine.adm x n y && Engine.adm y n z

/-- The e-channels of the block `(x, n, n; z)`: even `e ≤ 2n` with `(x, e, z)` admissible. -/
def chE (x n z : ℕ) : List ℕ := ((List.range (n + 1)).map (2 * ·)).filter fun e => Engine.adm x e z

theorem chY_nodup (x n z : ℕ) : (chY x n z).Nodup := List.nodup_range.filter _

theorem chE_nodup (x n z : ℕ) : (chE x n z).Nodup :=
  (List.nodup_range.map (fun a b h => by simpa using h)).filter _

theorem mem_chY {x n z y : ℕ} : y ∈ chY x n z ↔ Adm x n y ∧ Adm y n z := by
  unfold chY
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, Engine.adm_iff, Engine.adm_iff]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

theorem mem_chE {x n z e : ℕ} : e ∈ chE x n z ↔ e % 2 = 0 ∧ e ≤ n + n ∧ Adm x e z := by
  unfold chE
  rw [List.mem_filter, List.mem_map, Engine.adm_iff]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩; rw [List.mem_range] at ht; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨e / 2, List.mem_range.2 (by omega), by omega⟩, by omega⟩

/-! ### Paths -/

/-- The label at comb index `m` (`0` past the end). -/
def lab (p : List ℕ) (m : ℕ) : ℕ := p.getD m 0

/-- Continuations `[y₁, …, y_r]` from the label `x` in `r` cables down to the root `0`. -/
def ext (n : ℕ) : ℕ → ℕ → List (List ℕ)
  | x, 0 => if x = 0 then [[]] else []
  | x, r + 1 => ((List.range (x + n + 1)).filter fun y => Engine.adm x n y && decide (y ≤ r * n)).flatMap
      fun y => (ext n y r).map (y :: ·)

/-- The admissible comb paths of `L` cables of colour `n`. -/
def paths (n L : ℕ) : List (List ℕ) := (ext n 0 L).map (0 :: ·)

/-- The chain condition along a continuation. -/
def Ch (n : ℕ) : ℕ → List ℕ → Prop
  | x, [] => x = 0
  | x, y :: q => Adm x n y ∧ Ch n y q

/-- An admissible path of `L` cables, in index form. -/
def AP (n L : ℕ) (p : List ℕ) : Prop :=
  p.length = L + 1 ∧ lab p 0 = 0 ∧ (∀ m < L, Adm (lab p m) n (lab p (m + 1))) ∧ lab p L = 0

theorem lab_cons_zero (x : ℕ) (q : List ℕ) : lab (x :: q) 0 = x := rfl
theorem lab_cons_succ (x : ℕ) (q : List ℕ) (m : ℕ) : lab (x :: q) (m + 1) = lab q m := rfl

theorem Ch_le (n : ℕ) : ∀ (q : List ℕ) (y : ℕ), Ch n y q → y ≤ q.length * n
  | [], y, h => by simp only [Ch] at h; simp [h]
  | z :: q, y, h => by
    obtain ⟨h1, h2⟩ := h
    have := Ch_le n q z h2
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem mem_ext (n : ℕ) : ∀ (r x : ℕ) (q : List ℕ), q ∈ ext n x r ↔ q.length = r ∧ Ch n x q
  | 0, x, q => by
    simp only [ext]
    split_ifs with h
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, h⟩
      · rintro ⟨hl, -⟩; exact List.eq_nil_of_length_eq_zero hl
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨hl, hc⟩
      rw [List.eq_nil_of_length_eq_zero hl] at hc
      exact h hc
  | r + 1, x, q => by
    simp only [ext, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map, Bool.and_eq_true,
      decide_eq_true_eq, Engine.adm_iff]
    constructor
    · rintro ⟨y, ⟨-, hadm, -⟩, q', hq', rfl⟩
      rw [mem_ext n r y q'] at hq'
      exact ⟨by simp [hq'.1], ⟨by omega, by omega, by omega, by omega⟩, hq'.2⟩
    · intro ⟨hl, hc⟩
      match q, hl, hc with
      | y :: q', hl, ⟨hadm, hc'⟩ =>
        have hle := Ch_le n q' y hc'
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        refine ⟨y, ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, by rw [hl] at hle; exact hle⟩, q',
          (mem_ext n r y q').2 ⟨hl, hc'⟩, rfl⟩

theorem Ch_iff (n : ℕ) : ∀ (q : List ℕ) (x : ℕ),
    Ch n x q ↔ (∀ m < q.length, Adm (lab (x :: q) m) n (lab (x :: q) (m + 1))) ∧ lab (x :: q) q.length = 0
  | [], x => by simp [Ch, lab_cons_zero]
  | y :: q, x => by
    simp only [Ch, List.length_cons]
    rw [Ch_iff n q y]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun m hm => ?_, h3⟩
      rcases m with _ | m
      · exact h1
      · exact h2 m (by omega)
    · rintro ⟨h1, h3⟩
      exact ⟨h1 0 (by omega), fun m hm => h1 (m + 1) (by omega), h3⟩

theorem mem_paths (n L : ℕ) (p : List ℕ) : p ∈ paths n L ↔ AP n L p := by
  unfold paths AP
  simp only [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_ext] at hq
    obtain ⟨hl, hc⟩ := hq
    rw [Ch_iff] at hc
    refine ⟨by simp [hl], rfl, fun m hm => hc.1 m (by omega), by rw [← hl]; exact hc.2⟩
  · rintro ⟨hl, h0, hadm, hL⟩
    match p, hl, h0, hadm, hL with
    | x :: q, hl, h0, hadm, hL =>
      rw [lab_cons_zero] at h0
      subst h0
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      refine ⟨q, (mem_ext n L 0 q).2 ⟨hl, (Ch_iff n q 0).2 ⟨fun m hm => hadm m (by omega), by rw [hl]; exact hL⟩⟩,
        rfl⟩

theorem ext_nodup (n : ℕ) : ∀ r x, (ext n x r).Nodup
  | 0, x => by simp only [ext]; split_ifs <;> simp
  | r + 1, x => by
    simp only [ext]
    rw [List.nodup_flatMap]
    refine ⟨fun y _ => (ext_nodup n r y).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range.filter _)
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨q, -, rfl⟩ ⟨q', -, h⟩
    exact hab (List.cons_eq_cons.1 h).1.symm

theorem paths_nodup (n L : ℕ) : (paths n L).Nodup :=
  (ext_nodup n L 0).map (fun a b h => by simpa using h)

/-! ### Labels of `set`, insert, delete -/

theorem lab_eq (p : List ℕ) (i : ℕ) : lab p i = (p[i]?).getD 0 := List.getD_eq_getElem?_getD

theorem lab_set {p : List ℕ} {j : ℕ} (hj : j < p.length) (y i : ℕ) :
    lab (p.set j y) i = if i = j then y else lab p i := by
  rw [lab_eq, lab_eq, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hj]
  · simp [h, Ne.symm h]

theorem update_lab {p : List ℕ} {j : ℕ} (hj : j < p.length) (y : ℕ) :
    Function.update (lab p) j y = lab (p.set j y) := by
  funext i
  rw [lab_set hj, Function.update_apply]

theorem ext_lab {p q : List ℕ} (hl : p.length = q.length) (h : ∀ i < p.length, lab p i = lab q i) : p = q := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < p.length
  · have := h i hi
    rw [lab_eq, lab_eq] at this
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at this ⊢
    simpa using this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem set_lab_self {p : List ℕ} {j : ℕ} (hj : j < p.length) (y : ℕ) : (p.set j y).set j (lab p j) = p := by
  refine ext_lab (by simp) fun i _ => ?_
  rw [lab_set (by simpa using hj), lab_set hj]
  by_cases h : i = j <;> simp [h]

/-- Insert the labels `y, c m` after index `m` (a cabled cup after cable `m`). -/
def insPath (m y : ℕ) (p : List ℕ) : List ℕ := p.take (m + 1) ++ y :: lab p m :: p.drop (m + 1)

/-- Delete the labels at indices `m + 1, m + 2`. -/
def delPath (m : ℕ) (p : List ℕ) : List ℕ := p.take (m + 1) ++ p.drop (m + 3)

theorem length_insPath {m : ℕ} {p : List ℕ} (hm : m < p.length) (y : ℕ) :
    (insPath m y p).length = p.length + 2 := by
  simp [insPath, List.length_take, List.length_drop]; omega

theorem length_delPath {m : ℕ} {p : List ℕ} (hm : m + 3 ≤ p.length) : (delPath m p).length + 2 = p.length := by
  simp [delPath, List.length_take, List.length_drop]; omega

theorem lab_insPath {m : ℕ} {p : List ℕ} (hm : m < p.length) (y i : ℕ) :
    lab (insPath m y p) i =
      if i ≤ m then lab p i else if i = m + 1 then y else if i = m + 2 then lab p m else lab p (i - 2) := by
  have ht : (p.take (m + 1)).length = m + 1 := by simp [List.length_take]; omega
  rw [lab_eq, insPath]
  by_cases h1 : i ≤ m
  · rw [if_pos h1, List.getElem?_append_left (by omega), List.getElem?_take, if_pos (by omega), lab_eq]
  · rw [if_neg h1, List.getElem?_append_right (by omega), ht]
    obtain ⟨k, rfl⟩ : ∃ k, i = m + 1 + k := ⟨i - (m + 1), by omega⟩
    rw [show m + 1 + k - (m + 1) = k by omega]
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [if_neg (by omega), if_neg (by omega), List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_drop, lab_eq, show m + 1 + (k + 1 + 1) - 2 = m + 1 + k by omega]

theorem lab_delPath {m : ℕ} {p : List ℕ} (hm : m + 3 ≤ p.length) (i : ℕ) :
    lab (delPath m p) i = if i ≤ m then lab p i else lab p (i + 2) := by
  have ht : (p.take (m + 1)).length = m + 1 := by simp [List.length_take]; omega
  rw [lab_eq, delPath]
  by_cases h1 : i ≤ m
  · rw [if_pos h1, List.getElem?_append_left (by omega), List.getElem?_take, if_pos (by omega), lab_eq]
  · rw [if_neg h1, List.getElem?_append_right (by omega), ht, List.getElem?_drop, lab_eq]
    congr 2; omega

theorem delPath_insPath {m : ℕ} {p : List ℕ} (hm : m < p.length) (y : ℕ) : delPath m (insPath m y p) = p := by
  have hl := length_insPath hm y
  refine ext_lab (by have := length_delPath (m := m) (p := insPath m y p) (by omega); omega) fun i _ => ?_
  rw [lab_delPath (by omega), lab_insPath hm, lab_insPath hm]
  split_ifs <;> first | rfl | omega

theorem insPath_delPath {m : ℕ} {p : List ℕ} (hm : m + 3 ≤ p.length) (h2 : lab p (m + 2) = lab p m) :
    insPath m (lab p (m + 1)) (delPath m p) = p := by
  have hl := length_delPath hm
  refine ext_lab (by rw [length_insPath (by omega)]; omega) fun i hi => ?_
  rw [length_insPath (by omega)] at hi
  rw [lab_insPath (by omega)]
  simp only [lab_delPath hm]
  by_cases a : i ≤ m
  · rw [if_pos a, if_pos a]
  · by_cases b : i = m + 1
    · subst b; rw [if_neg a, if_pos rfl]
    · by_cases c : i = m + 2
      · subst c; rw [if_neg a, if_neg b, if_pos rfl, if_pos le_rfl, h2]
      · rw [if_neg a, if_neg b, if_neg c, if_neg (by omega)]
        congr 1; omega

/-- The inserted path's label function. -/
def insF (m y : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ m then c i else if i = m + 1 then y else if i = m + 2 then c m else c (i - 2)

theorem lab_insPath' {m : ℕ} {p : List ℕ} (hm : m < p.length) (y : ℕ) :
    lab (insPath m y p) = insF m y (lab p) := by
  funext i; rw [lab_insPath hm]; rfl

theorem insF_le {m y : ℕ} {c : ℕ → ℕ} {i : ℕ} (h : i ≤ m) : insF m y c i = c i := by simp [insF, h]
theorem insF_one (m y : ℕ) (c : ℕ → ℕ) : insF m y c (m + 1) = y := by simp [insF]
theorem insF_two (m y : ℕ) (c : ℕ → ℕ) : insF m y c (m + 2) = c m := by simp [insF]
theorem insF_gt {m y : ℕ} {c : ℕ → ℕ} {i : ℕ} (h : m + 3 ≤ i) : insF m y c i = c (i - 2) := by
  simp only [insF]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ### Admissibility of the new paths -/

section Adm
variable {n L : ℕ}

theorem AP.lab_le {p : List ℕ} (h : AP n L p) : ∀ i ≤ L, lab p i ≤ i * n := by
  intro i
  induction i with
  | zero => intro _; rw [h.2.1]; simp
  | succ i ih =>
    intro hi
    have := h.2.2.1 i (by omega)
    have := ih (by omega)
    rw [Nat.succ_mul]; omega

theorem AP.lab_le' {p : List ℕ} (h : AP n L p) : ∀ i ≤ L, lab p i ≤ (L - i) * n := by
  have key : ∀ k ≤ L, lab p (L - k) ≤ k * n := by
    intro k
    induction k with
    | zero => intro _; simp [h.2.2.2]
    | succ k ih =>
      intro hk
      have := h.2.2.1 (L - (k + 1)) (by omega)
      rw [show L - (k + 1) + 1 = L - k by omega] at this
      have := ih (by omega)
      rw [Nat.succ_mul]; omega
  intro i hi
  have := key (L - i) (by omega)
  rwa [show L - (L - i) = i by omega] at this

theorem AP.set {p : List ℕ} (h : AP n L p) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ L) {y : ℕ}
    (hy : y ∈ chY (lab p (j - 1)) n (lab p (j + 1))) : AP n L (p.set j y) := by
  obtain ⟨hl, h0, hadm, hL⟩ := h
  have hj : j < p.length := by omega
  rw [Plat.mem_chY] at hy
  refine ⟨by simp [hl], ?_, fun m hm => ?_, ?_⟩
  · rw [lab_set hj, if_neg (by omega), h0]
  · rw [lab_set hj, lab_set hj]
    by_cases h1 : m = j
    · subst h1; rw [if_pos rfl, if_neg (by omega)]; exact hy.2
    · by_cases h2 : m + 1 = j
      · rw [if_neg h1, if_pos h2]
        have : m = j - 1 := by omega
        subst this; exact hy.1
      · rw [if_neg h1, if_neg h2]; exact hadm m hm
  · rw [lab_set hj, if_neg (by omega), hL]

theorem AP.mem_chY {p : List ℕ} (h : AP n L p) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ L) :
    lab p j ∈ chY (lab p (j - 1)) n (lab p (j + 1)) := by
  rw [Plat.mem_chY]
  have h1 := h.2.2.1 (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at h1
  exact ⟨h1, h.2.2.1 j (by omega)⟩

theorem AP.insPath {p : List ℕ} (h : AP n L p) {m : ℕ} (hm : m ≤ L) {y : ℕ}
    (hy : y ∈ chY (lab p m) n (lab p m)) : AP n (L + 2) (insPath m y p) := by
  obtain ⟨hl, h0, hadm, hL⟩ := h
  have hm' : m < p.length := by omega
  rw [Plat.mem_chY] at hy
  rw [AP, lab_insPath' hm']
  refine ⟨by rw [length_insPath hm']; omega, by rw [insF_le (by omega), h0], fun i hi => ?_, ?_⟩
  · by_cases a : i + 1 ≤ m
    · rw [insF_le (by omega), insF_le a]; exact hadm i (by omega)
    · by_cases b : i = m
      · subst b; rw [insF_le le_rfl, insF_one]; exact hy.1
      · by_cases c : i = m + 1
        · subst c; rw [insF_one, insF_two]; exact hy.2
        · by_cases d : i = m + 2
          · subst d; rw [insF_two, insF_gt (by omega), show m + 2 + 1 - 2 = m + 1 by omega]
            exact hadm m (by omega)
          · rw [insF_gt (by omega), insF_gt (by omega), show i + 1 - 2 = (i - 2) + 1 by omega]
            exact hadm (i - 2) (by omega)
  · by_cases hmL : m = L
    · subst hmL; rw [insF_two, hL]
    · rw [insF_gt (by omega), show L + 2 - 2 = L by omega, hL]

theorem AP.delPath {p : List ℕ} (h : AP n (L + 2) p) {m : ℕ} (hm : m ≤ L) (h2 : lab p (m + 2) = lab p m) :
    AP n L (delPath m p) ∧ lab p (m + 1) ∈ chY (lab p m) n (lab p m) := by
  obtain ⟨hl, h0, hadm, hL⟩ := h
  have hm3 : m + 3 ≤ p.length := by omega
  refine ⟨⟨by have := length_delPath hm3; omega, by rw [lab_delPath hm3, if_pos (by omega), h0],
    fun i hi => ?_, ?_⟩, ?_⟩
  · rw [lab_delPath hm3, lab_delPath hm3]
    by_cases a : i + 1 ≤ m
    · rw [if_pos (by omega), if_pos a]; exact hadm i (by omega)
    · by_cases b : i = m
      · subst b; rw [if_pos le_rfl, if_neg (by omega), ← h2]; exact hadm (i + 2) (by omega)
      · rw [if_neg (by omega), if_neg (by omega), show i + 1 + 2 = i + 2 + 1 by omega]
        exact hadm (i + 2) (by omega)
  · rw [lab_delPath hm3]
    by_cases hmL : L ≤ m
    · have : m = L := by omega
      subst this; rw [if_pos le_rfl, ← h2]; exact hL
    · rw [if_neg (by omega)]; exact hL
  · rw [Plat.mem_chY]
    exact ⟨hadm m (by omega), by rw [← h2]; exact hadm (m + 1) (by omega)⟩

end Adm

/-! ### The engine -/

section Engine
variable {K : Type*} [Field K]

/-- A state tabulated on paths. -/
abbrev Table (K : Type*) := Std.HashMap (List ℕ) K

/-- Tabulate a state on a list of paths. -/
def tab (S : List (List ℕ)) (V : List ℕ → K) : Table K := Std.HashMap.ofList (S.map fun p => (p, V p))

/-- Read a table (`0` when absent). -/
def look (t : Table K) (p : List ℕ) : K := t.getD p 0

/-- A table reads back its function on the paths it was built on. -/
theorem look_tab {S : List (List ℕ)} (hS : S.Nodup) (V : List ℕ → K) {p : List ℕ} (hp : p ∈ S) :
    look (tab S V) p = V p :=
  Std.HashMap.getD_ofList_of_mem (beq_self_eq_true p)
    (List.pairwise_map.2 (hS.imp fun h => by simpa using h)) (List.mem_map.2 ⟨p, hp, rfl⟩)

/-- `wE[e] = θ(x,e,z) θ(n,n,e) / Δ_e`. -/
def wE (A : K) (x n z e : ℕ) : K := Engine.theta A x e z * Engine.theta A n n e / Engine.loop A e

/-- `Dy[y] = Δ_y / (θ(x,n,y) θ(y,n,z))`. -/
def dY (A : K) (x n z y : ℕ) : K := Engine.loop A y / (Engine.theta A x n y * Engine.theta A y n z)

/-- `generator_block` at labels: `R[y, y'] = ∑_e F[y,e] tw_e wE_e F[y',e] Dy[y']`, `F = recouple` (direct). -/
def blk (A : K) (x n z : ℕ) (pos : Bool) (y y' : ℕ) : K :=
  ((chE x n z).map fun e => Engine.recouple A x n y n z e * Engine.twist A n n e pos * wE A x n z e *
    Engine.recouple A x n y' n z e * dY A x n z y').sum

/-- `cup_amplitudes`: `A(x, y) = F[y, 0] w0 Dy` with `F = family(x, x)`. -/
def cupAmp (A : K) (n x y : ℕ) : K := wE A x n x 0 * Engine.recouple A x n y n x 0 * dY A x n x y

/-- One letter `±j` on a state (a function on paths, read back from its table on `S`). -/
def letterStep (A : K) (n : ℕ) (S : List (List ℕ)) (V : List ℕ → K) (l : ℤ) : List ℕ → K :=
  let t := tab S V
  fun p => ((chY (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1))).map fun y =>
    look t (p.set l.natAbs y) *
      blk A (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1)) (decide (0 < l)) y (lab p l.natAbs)).sum

/-- The cup vector of an insertion plan (head = first cup peeled, after cable `m`). -/
def cupVec (A : K) (n : ℕ) : List ℕ → List ℕ → K
  | [], p => if p = [0] then 1 else 0
  | m :: plan, p =>
    if lab p (m + 2) = lab p m then cupAmp A n (lab p m) (lab p (m + 1)) * cupVec A n plan (delPath m p) else 0

/-- The Kauffman–Lins norm of a comb path: `∏_{m<L} θ(c m, n, c (m+1)) / Δ_{c (m+1)}` (the Python's
`Δ_n ∏_{k=1}^{L-2} θ/Δ`: the first factor is `1` and the last `Δ_n`). -/
def metric (A : K) (n L : ℕ) (p : List ℕ) : K :=
  ((List.range L).map fun m => Engine.theta A (lab p m) n (lab p (m + 1)) / Engine.loop A (lab p (m + 1))).prod

/-- The block entries one letter needs: `(c (j−1), c (j+1), y, c j)` for every path and every channel `y`, without
repeats. -/
def blkKeys (n : ℕ) (S : List (List ℕ)) (j : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (S.flatMap fun p => (chY (lab p (j - 1)) n (lab p (j + 1))).map fun y =>
    (lab p (j - 1), lab p (j + 1), y, lab p j)).dedup

/-- The blocks of one letter, computed once per entry (the Python caches `generator_block` per `(x, z, sign)`). -/
def blkTab (A : K) (n : ℕ) (S : List (List ℕ)) (l : ℤ) : Std.HashMap (ℕ × ℕ × ℕ × ℕ) K :=
  Std.HashMap.ofList ((blkKeys n S l.natAbs).map fun q => (q, blk A q.1 n q.2.1 (decide (0 < l)) q.2.2.1 q.2.2.2))

/-- One letter on a tabulated state `t`, with its blocks `B` read from a table. -/
def stepWith (n : ℕ) (S : List (List ℕ)) (t : Table K) (l : ℤ) (B : Std.HashMap (ℕ × ℕ × ℕ × ℕ) K) : Table K :=
  tab S fun p => ((chY (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1))).map fun y =>
    look t (p.set l.natAbs y) * B.getD (lab p (l.natAbs - 1), lab p (l.natAbs + 1), y, lab p l.natAbs) 0).sum

/-- One letter on a tabulated state (what the engine stores between letters): the blocks are tabulated first and
passed as an argument, so that they are computed once per letter. -/
def stepT (A : K) (n : ℕ) (S : List (List ℕ)) (t : Table K) (l : ℤ) : Table K := stepWith n S t l (blkTab A n S l)

/-- **The plat engine's closure** on `L` cables: bottom cups, the word (the state tabulated on the admissible
paths after every letter), top caps. -/
def closureP (A : K) (n L : ℕ) (bot top : List ℕ) (w : List ℤ) : K :=
  let S := paths n L
  let t := w.foldl (stepT A n S) (tab S (cupVec A n bot))
  (S.map fun p => cupVec A n top p * metric A n L p * look t p).sum

omit [Field K] in
theorem tab_congr {S : List (List ℕ)} {V V' : List ℕ → K} (h : ∀ p ∈ S, V p = V' p) : tab S V = tab S V' := by
  unfold tab
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]

/-- The block table reads back `blk` at every entry a path of `S` needs. -/
theorem blkTab_getD (A : K) (n : ℕ) {S : List (List ℕ)} (l : ℤ) {p : List ℕ} (hp : p ∈ S) {y : ℕ}
    (hy : y ∈ chY (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1))) :
    (blkTab A n S l).getD (lab p (l.natAbs - 1), lab p (l.natAbs + 1), y, lab p l.natAbs) 0 =
      blk A (lab p (l.natAbs - 1)) n (lab p (l.natAbs + 1)) (decide (0 < l)) y (lab p l.natAbs) := by
  unfold blkTab
  refine Std.HashMap.getD_ofList_of_mem (beq_self_eq_true _)
    (List.pairwise_map.2 ((List.nodup_dedup _).imp fun h => by simpa using h)) (List.mem_map.2 ⟨_, ?_, rfl⟩)
  rw [blkKeys, List.mem_dedup, List.mem_flatMap]
  exact ⟨p, hp, List.mem_map.2 ⟨y, hy, rfl⟩⟩

/-- A letter on the table of `V` is the table of `letterStep` of `V`. -/
theorem stepT_tab (A : K) (n : ℕ) (S : List (List ℕ)) (V : List ℕ → K) (l : ℤ) :
    stepT A n S (tab S V) l = tab S (letterStep A n S V l) := by
  unfold stepT stepWith letterStep
  refine tab_congr fun p hp => ?_
  congr 1
  exact List.map_congr_left fun y hy => by rw [blkTab_getD A n l hp hy]

theorem foldl_stepT (A : K) (n : ℕ) (S : List (List ℕ)) :
    ∀ (w : List ℤ) (V : List ℕ → K), w.foldl (stepT A n S) (tab S V) = tab S (w.foldl (letterStep A n S) V)
  | [], _ => rfl
  | l :: w, V => by
    rw [List.foldl_cons, List.foldl_cons, stepT_tab, foldl_stepT A n S w]

/-- The closure with the state read as a function (the form the proofs use). -/
theorem closureP_eq (A : K) (n L : ℕ) (bot top : List ℕ) (w : List ℤ) :
    closureP A n L bot top w = ((paths n L).map fun p =>
      cupVec A n top p * metric A n L p * (w.foldl (letterStep A n (paths n L)) (cupVec A n bot)) p).sum := by
  simp only [closureP, foldl_stepT]
  congr 1
  exact List.map_congr_left fun p hp => by rw [look_tab (paths_nodup n L) _ hp]

/-! ### The engine on a plat -/

namespace EngineP

/-- The closure of a plat: `closureP` on its `2b` cables with the plans of its pairings. -/
def closure (A : K) (P : Plat) (n : ℕ) : K :=
  closureP A n (2 * P.b) (cupPlan (2 * P.b) P.bot) (cupPlan (2 * P.b) P.top) P.word

/-- `J_K(N)/[N]` at the point, `N = n + 1`: the closure, times the framing factor `A^{-wr n(n+2)}` (`wr` the plat
writhe) and the sign `(-1)^{n(wr+1)}`, divided by `[N]` — `Engine.jones` with the plat's writhe. -/
def jones (A : K) (P : Plat) (n : ℕ) : K :=
  let wr := platWrithe P
  let J := closure A P n * A ^ (-(wr * n * (n + 2)))
  let J := if ((n : ℤ) * (wr + 1)) % 2 = 0 then J else -J
  J / Engine.qint A (n + 1)

/-- On a Markov closure the engine runs the nested plans. -/
theorem closure_ofBraid (A : K) (m : ℕ) (w : List ℤ) (n : ℕ) :
    closure A (ofBraid m w) n = closureP A n (2 * m) (nestedPlan m) (nestedPlan m) w := by
  simp [closure, ofBraid, cupPlan_nested]

/-- **On a Markov closure** the normalisation is `Engine.jones`'s, with the exponent sum as the writhe. -/
theorem jones_ofBraid (A : K) (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    jones A (ofBraid (k + 1) w) n =
      (if ((n : ℤ) * (Engine.writhe w + 1)) % 2 = 0 then
          closureP A n (2 * (k + 1)) (nestedPlan (k + 1)) (nestedPlan (k + 1)) w *
            A ^ (-(Engine.writhe w * n * (n + 2)))
        else -(closureP A n (2 * (k + 1)) (nestedPlan (k + 1)) (nestedPlan (k + 1)) w *
            A ^ (-(Engine.writhe w * n * (n + 2))))) / Engine.qint A (n + 1) := by
  simp only [jones, platWrithe_ofBraid k w hv, closure_ofBraid]

end EngineP

/-- The largest `k` with `[k]` among the plat engine's divisors on `2b` cables of colour `n`: `b·n + 1` (see the
module docstring). -/
def platGenOrder (b n : ℕ) : ℕ := b * n + 1

/-- The plat engine's genericity condition at `A`: `[1], …, [b·n + 1] ≠ 0`. -/
def EngineGenericP (A : K) (b n : ℕ) : Prop := ∀ k, 1 ≤ k → k ≤ platGenOrder b n → Engine.qint A k ≠ 0

/-- Nonvanishing up to any order `L ≥ b·n + 1` gives `EngineGenericP`. -/
theorem EngineGenericP.of_le {A : K} {b n L : ℕ} (hL : platGenOrder b n ≤ L)
    (h : ∀ k, 1 ≤ k → k ≤ L → Engine.qint A k ≠ 0) : EngineGenericP A b n :=
  fun k hk hkn => h k hk (hkn.trans hL)

/-- On three strands (the nested 6-plat of a 3-braid) the order is the 3-strand engine's `3n + 1`. -/
theorem platGenOrder_three (n : ℕ) : platGenOrder 3 n = 3 * n + 1 := rfl

/-- Every label of an admissible path is at most `b·n`, the bound behind `platGenOrder`. -/
theorem AP.lab_le_bn {n b : ℕ} {p : List ℕ} (h : AP n (2 * b) p) (i : ℕ) : lab p i ≤ b * n := by
  by_cases hi : i ≤ 2 * b
  · by_cases hb : i ≤ b
    · exact (h.lab_le i hi).trans (Nat.mul_le_mul_right n hb)
    · exact (h.lab_le' i hi).trans (Nat.mul_le_mul_right n (by omega))
  · have hl := h.1
    rw [lab_eq, List.getElem?_eq_none (by omega)]; simp

end Engine

end JonesRec.Engine.Plat

#print axioms JonesRec.Engine.Plat.mem_paths
#print axioms JonesRec.Engine.Plat.paths_nodup
#print axioms JonesRec.Engine.Plat.look_tab
#print axioms JonesRec.Engine.Plat.stepT_tab
#print axioms JonesRec.Engine.Plat.closureP_eq
#print axioms JonesRec.Engine.Plat.EngineP.closure_ofBraid
#print axioms JonesRec.Engine.Plat.EngineP.jones_ofBraid
#print axioms JonesRec.Engine.Plat.AP.lab_le_bn
