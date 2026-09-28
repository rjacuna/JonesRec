import JonesRec.JonesWenzl

/-!
# The Temperley–Lieb category: the interface

Layers 2 and 3 of the recoupling plan (trivalent vertices and the local moves; the explicit theta and tetrahedral
nets) are diagram computations. They are written against this interface, a **Temperley–Lieb category** presented by
its planar generators at positions; layer 1 supplies two models of it: the m-strands-to-n-strands (tensor) model,
`Tensor.lean`, in which strands are tensor factors of `K²` and morphisms are the diagram maps between tensor
powers, and the non-crossing matchings model, `Match.lean`, in which morphisms are the free module on
non-crossing perfect matchings and stacking replaces each closed loop by `δ`.

Objects are numbers of strands. `cup n i : Hom n (n + 2)` inserts a cup at position `i` (its ends become strands
`i + 1, i + 2` of the `n + 2`), `cap n i : Hom (n + 2) n` joins strands `i + 1, i + 2`; `wr` adds a strand on the
right; `tr n` is the closure of an `n`-strand endomorphism. The relations are the planar isotopies — the two zigzags,
the loop, far commutation of generators with disjoint supports — and the Markov property of the closure. Nothing
here says the presentation is complete; that is not needed. The `n`-strand algebra `End n = Hom n n` satisfies the
Temperley–Lieb relations (`tl n : JW.TL`), so the Jones–Wenzl theory of `JonesWenzl.lean` applies to it, as do
its shifted copies (`tlShift`) on any block of consecutive strands.
-/

namespace JonesRec
namespace TLC

universe u

/-- A Temperley–Lieb category, by positional generators and relations. -/
structure TLCat (K : Type*) [Field K] where
  /-- Morphisms from `n` strands to `m` strands. -/
  Hom : ℕ → ℕ → Type u
  [acg : ∀ n m, AddCommGroup (Hom n m)]
  [mod : ∀ n m, Module K (Hom n m)]
  /-- Composition, `comp x y = x ∘ y`. -/
  comp : ∀ {n m k : ℕ}, Hom m k → Hom n m → Hom n k
  id : ∀ n, Hom n n
  /-- Add one strand on the right. -/
  wr : ∀ {n m : ℕ}, Hom n m → Hom (n + 1) (m + 1)
  /-- A cup inserted at position `i ≤ n`. -/
  cup : ∀ n : ℕ, ℕ → Hom n (n + 2)
  /-- A cap joining strands `i + 1, i + 2`, `i ≤ n`. -/
  cap : ∀ n : ℕ, ℕ → Hom (n + 2) n
  /-- The value of a closed loop. -/
  δ : K
  /-- The closure of an endomorphism. -/
  tr : ∀ n, Hom n n →ₗ[K] K
  comp_assoc : ∀ {n m k l} (x : Hom k l) (y : Hom m k) (z : Hom n m), comp (comp x y) z = comp x (comp y z)
  id_comp : ∀ {n m} (x : Hom n m), comp (id m) x = x
  comp_id : ∀ {n m} (x : Hom n m), comp x (id n) = x
  comp_add_left : ∀ {n m k} (x y : Hom m k) (z : Hom n m), comp (x + y) z = comp x z + comp y z
  comp_add_right : ∀ {n m k} (x : Hom m k) (y z : Hom n m), comp x (y + z) = comp x y + comp x z
  comp_smul_left : ∀ {n m k} (c : K) (x : Hom m k) (z : Hom n m), comp (c • x) z = c • comp x z
  comp_smul_right : ∀ {n m k} (c : K) (x : Hom m k) (z : Hom n m), comp x (c • z) = c • comp x z
  wr_comp : ∀ {n m k} (x : Hom m k) (y : Hom n m), wr (comp x y) = comp (wr x) (wr y)
  wr_id : ∀ n, wr (id n) = id (n + 1)
  wr_add : ∀ {n m} (x y : Hom n m), wr (x + y) = wr x + wr y
  wr_smul : ∀ {n m} (c : K) (x : Hom n m), wr (c • x) = c • wr x
  /-- Adding a strand on the right commutes with a cup at a position `i ≤ n`. (Not at `i = n + 1`: `wr` keeps the
  last strand straight, while `cup (n + 1) (n + 1)` bends it.) -/
  wr_cup : ∀ n i, i ≤ n → wr (cup n i) = cup (n + 1) i
  wr_cap : ∀ n i, i ≤ n → wr (cap n i) = cap (n + 1) i
  /-- A cap on a cup is a loop. -/
  loop : ∀ n i, i ≤ n → comp (cap n i) (cup n i) = δ • id n
  /-- The zigzag: a cup at `i + 1` then a cap at `i` is straight. -/
  zig : ∀ n i, i ≤ n → comp (cap (n + 1) i) (cup (n + 1) (i + 1)) = id (n + 1)
  /-- The other zigzag: a cup at `i` then a cap at `i + 1`. -/
  zag : ∀ n i, i ≤ n → comp (cap (n + 1) (i + 1)) (cup (n + 1) i) = id (n + 1)
  cap_cap : ∀ n i k, i + k ≤ n → comp (cap n i) (cap (n + 2) (i + 2 + k)) = comp (cap n (i + k)) (cap (n + 2) i)
  cup_cup : ∀ n i k, i + k ≤ n → comp (cup (n + 2) (i + 2 + k)) (cup n i) = comp (cup (n + 2) i) (cup n (i + k))
  cap_cup : ∀ n i k, i + k ≤ n → comp (cap (n + 2) (i + 2 + k)) (cup (n + 2) i) = comp (cup n i) (cap n (i + k))
  cup_cap : ∀ n i k, i + k ≤ n → comp (cap (n + 2) i) (cup (n + 2) (i + 2 + k)) = comp (cup n (i + k)) (cap n i)
  tr_comp : ∀ {n m} (x : Hom m n) (y : Hom n m), tr n (comp x y) = tr m (comp y x)
  tr_zero : tr 0 (id 0) = 1
  /-- Closing an added strand multiplies by the loop value. -/
  tr_wr : ∀ n (x : Hom n n), tr (n + 1) (wr x) = δ * tr n x
  /-- Closing an added strand through a cap–cup on the last two strands closes the last strand of `x`. -/
  tr_wr_e : ∀ n (x : Hom (n + 1) (n + 1)),
    tr (n + 2) (comp (wr x) (comp (cup n n) (cap n n))) = tr (n + 1) x

attribute [instance] TLCat.acg TLCat.mod

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- The `n`-strand algebra. -/
abbrev End (n : ℕ) := T.Hom n n

instance (n : ℕ) : Ring (T.End n) :=
  { (inferInstance : AddCommGroup (T.Hom n n)) with
    mul := T.comp
    one := T.id n
    mul_assoc := fun x y z => T.comp_assoc x y z
    one_mul := fun x => T.id_comp x
    mul_one := fun x => T.comp_id x
    left_distrib := fun x y z => T.comp_add_right x y z
    right_distrib := fun x y z => T.comp_add_left x y z
    zero_mul := fun x => by
      show T.comp 0 x = 0
      simpa using T.comp_smul_left (0 : K) x x
    mul_zero := fun x => by
      show T.comp x 0 = 0
      simpa using T.comp_smul_right (0 : K) x x }

theorem mul_def {n : ℕ} (x y : T.End n) : x * y = T.comp x y := rfl
theorem one_def (n : ℕ) : (1 : T.End n) = T.id n := rfl

instance (n : ℕ) : Algebra K (T.End n) :=
  Algebra.ofModule (fun c x y => T.comp_smul_left c x y) (fun c x y => T.comp_smul_right c x y)

/-- `e n i`, the cap–cup on strands `i, i + 1` of `n`: `cup ∘ cap` at position `i - 1`. -/
noncomputable def e : ∀ n : ℕ, ℕ → T.End n
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, i => if 1 ≤ i ∧ i ≤ n + 1 then T.comp (T.cup n (i - 1)) (T.cap n (i - 1)) else 0

theorem e_succ (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n + 1) :
    T.e (n + 2) i = T.comp (T.cup n (i - 1)) (T.cap n (i - 1)) := by
  simp [e, h1, h2]

theorem e_eq (n i : ℕ) (h : i ≤ n) : T.e (n + 2) (i + 1) = T.comp (T.cup n i) (T.cap n i) := by
  rw [e_succ T n (i + 1) (by omega) (by omega)]; rfl

/-! ### The Temperley–Lieb relations, from the planar ones -/

theorem e_sq (n i : ℕ) (h : i ≤ n) : T.e (n + 2) (i + 1) * T.e (n + 2) (i + 1) = T.δ • T.e (n + 2) (i + 1) := by
  rw [e_eq T n i h, mul_def, T.comp_assoc, ← T.comp_assoc (T.cap n i), T.loop n i h, T.comp_smul_left, T.id_comp,
    T.comp_smul_right]

theorem e_up (n i : ℕ) (h : i ≤ n) :
    T.e (n + 3) (i + 1) * T.e (n + 3) (i + 2) * T.e (n + 3) (i + 1) = T.e (n + 3) (i + 1) := by
  rw [e_eq T (n + 1) i (by omega), e_eq T (n + 1) (i + 1) (by omega), mul_def, mul_def]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.cap (n + 1) i) (T.cup (n + 1) (i + 1)), T.zig n i h, T.id_comp,
    ← T.comp_assoc (T.cap (n + 1) (i + 1)) (T.cup (n + 1) i), T.zag n i h, T.id_comp]

theorem e_down (n i : ℕ) (h : i ≤ n) :
    T.e (n + 3) (i + 2) * T.e (n + 3) (i + 1) * T.e (n + 3) (i + 2) = T.e (n + 3) (i + 2) := by
  rw [e_eq T (n + 1) i (by omega), e_eq T (n + 1) (i + 1) (by omega), mul_def, mul_def]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.cap (n + 1) (i + 1)) (T.cup (n + 1) i), T.zag n i h, T.id_comp,
    ← T.comp_assoc (T.cap (n + 1) i) (T.cup (n + 1) (i + 1)), T.zig n i h, T.id_comp]

theorem e_far (n i k : ℕ) (h : i + k ≤ n) :
    T.e (n + 4) (i + 1) * T.e (n + 4) (i + 3 + k) = T.e (n + 4) (i + 3 + k) * T.e (n + 4) (i + 1) := by
  rw [e_eq T (n + 2) i (by omega), show i + 3 + k = (i + 2 + k) + 1 by ring, e_eq T (n + 2) (i + 2 + k) (by omega),
    mul_def, mul_def]
  simp only [T.comp_assoc]
  -- left: `cup_i (cap_i cup_j) cap_j = cup_i cup'_{i+k} (cap'_i cap_j) = (cup_i cup'_{i+k}) cap'_{i+k} cap_i`
  rw [← T.comp_assoc (T.cap (n + 2) i) (T.cup (n + 2) (i + 2 + k)), T.cup_cap n i k h, T.comp_assoc,
    T.cap_cap n i k h, ← T.comp_assoc (T.cup (n + 2) i), ← T.cup_cup n i k h,
    -- right: `cup_j (cap_j cup_i) cap_i = cup_j (cup'_i cap'_{i+k}) cap_i`
    ← T.comp_assoc (T.cap (n + 2) (i + 2 + k)) (T.cup (n + 2) i), T.cap_cup n i k h]
  simp only [T.comp_assoc]

/-- The `n`-strand algebra as a Temperley–Lieb structure, so that `JonesWenzl.lean` applies to it. -/
noncomputable def tl (n : ℕ) : JW.TL K (T.End n) where
  N := n
  δ := T.δ
  e := T.e n
  sq := by
    intro i h1 h2
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact T.e_sq n' i' (by omega)
  up := by
    intro i h1 h2
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact T.e_up n' i' (by omega)
  down := by
    intro i h1 h2
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact T.e_down n' i' (by omega)
  far := by
    intro i j h1 h2 h3
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = i' + 3 + k := ⟨j - (i' + 3), by omega⟩
    exact T.e_far n' i' k (by omega)

/-- The block of `len` strands starting after strand `k`, as a Temperley–Lieb structure on the same algebra:
its `e i` is `e (k + i)`. -/
noncomputable def tlShift (n k : ℕ) : JW.TL K (T.End n) where
  N := n - k
  δ := T.δ
  e := fun i => T.e n (k + i)
  sq := fun i h1 h2 => (T.tl n).sq (k + i) (by omega) (by show k + i < n; omega)
  up := fun i h1 h2 => (T.tl n).up (k + i) (by omega) (by show k + i + 1 < n; omega)
  down := fun i h1 h2 => (T.tl n).down (k + i) (by omega) (by show k + i + 1 < n; omega)
  far := fun i j h1 h2 h3 => (T.tl n).far (k + i) (k + j) (by omega) (by omega) (by show k + j < n; omega)

@[simp] theorem tl_e (n i : ℕ) : (T.tl n).e i = T.e n i := rfl
@[simp] theorem tl_N (n : ℕ) : (T.tl n).N = n := rfl
@[simp] theorem tl_δ (n : ℕ) : (T.tl n).δ = T.δ := rfl
@[simp] theorem tlShift_e (n k i : ℕ) : (T.tlShift n k).e i = T.e n (k + i) := rfl
@[simp] theorem tlShift_N (n k : ℕ) : (T.tlShift n k).N = n - k := rfl
@[simp] theorem tlShift_δ (n k : ℕ) : (T.tlShift n k).δ = T.δ := rfl

/-- The Jones–Wenzl idempotent on the first `m` strands of `n`. -/
noncomputable abbrev f (n m : ℕ) : T.End n := JW.f (T.tl n) m

/-- The Jones–Wenzl idempotent on the `m` strands after strand `k`. -/
noncomputable abbrev fsh (n k m : ℕ) : T.End n := JW.f (T.tlShift n k) m

/-! ### The closure is a Markov trace -/

theorem wr_zero (n m : ℕ) : T.wr (0 : T.Hom n m) = 0 := by simpa using T.wr_smul (0 : K) (0 : T.Hom n m)

theorem wr_e (n i : ℕ) (h : i < n) : T.wr (T.e n i) = T.e (n + 1) i := by
  match n with
  | 0 => omega
  | 1 =>
    have hi : i = 0 := by omega
    subst hi
    simp only [e, T.wr_zero]
    rfl
  | n + 2 =>
    simp only [e]
    split_ifs with h1 h2
    · rw [T.wr_comp, T.wr_cup n (i - 1) (by omega), T.wr_cap n (i - 1) (by omega)]
    · omega
    · omega
    · exact T.wr_zero _ _

theorem wr_mul (n : ℕ) (x y : T.End n) : T.wr (x * y) = T.wr x * T.wr y := T.wr_comp x y

theorem wr_one (n : ℕ) : T.wr (1 : T.End n) = 1 := T.wr_id n

/-- `wr` as an algebra map `End n → End (n + 1)`. -/
noncomputable def wrAlg (n : ℕ) : T.End n →ₐ[K] T.End (n + 1) where
  toFun := T.wr
  map_one' := T.wr_one n
  map_mul' := T.wr_mul n
  map_zero' := T.wr_zero n n
  map_add' := T.wr_add
  commutes' := fun c => by
    show T.wr (c • (1 : T.End n)) = c • (1 : T.End (n + 1))
    rw [T.wr_smul, T.wr_one]

theorem wr_word (n : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, i < n) :
    T.wr (JW.word (T.tl n) l) = JW.word (T.tl (n + 1)) l := by
  induction l with
  | nil => simp [JW.word, T.wr_one]
  | cons i l ih =>
    rw [JW.word_cons, JW.word_cons, T.wr_mul, ih (fun j hj => hl j (List.mem_cons_of_mem i hj)), tl_e, tl_e,
      T.wr_e n i (hl i List.mem_cons_self)]

/-- Words in the first `m` strands of `n + 1` come from `n` strands. -/
theorem mem_A_wr {n m : ℕ} (hm : m ≤ n) {x : T.End (n + 1)} (hx : x ∈ JW.A (T.tl (n + 1)) m) :
    ∃ y ∈ JW.A (T.tl n) m, T.wr y = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨JW.word (T.tl n) l, Submodule.subset_span ⟨l, hl, rfl⟩,
      T.wr_word n l fun i hi => lt_of_lt_of_le (hl i hi).2 hm⟩
  | zero => exact ⟨0, Submodule.zero_mem _, T.wr_zero _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, Submodule.add_mem _ ha hb, T.wr_add a b⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨c • a, Submodule.smul_mem _ c ha, T.wr_smul c a⟩

/-- The Markov property of the closure on the algebra of the first `m` strands. -/
theorem tr_markov (n : ℕ) : ∀ m, 1 ≤ m → m < n → ∀ x ∈ JW.A (T.tl n) m,
    T.δ * T.tr n (x * T.e n m) = T.tr n x := by
  induction n with
  | zero => intro m _ h; omega
  | succ n ih =>
    intro m h1 h2 x hx
    obtain ⟨y, hy, rfl⟩ := T.mem_A_wr (by omega) hx
    rcases Nat.lt_or_ge m n with hlt | hge
    · rw [← T.wr_e n m hlt, ← T.wr_mul, T.tr_wr, T.tr_wr, ← ih m h1 hlt y hy]
    · have hm : m = n := by omega
      subst hm
      obtain ⟨n', rfl⟩ : ∃ n', m = n' + 1 := ⟨m - 1, by omega⟩
      rw [mul_def, e_eq T n' n' le_rfl, T.tr_wr_e n' y, T.tr_wr]

/-- The normalised closure `δ^{-n} tr` is a Markov trace on the `n`-strand algebra. -/
noncomputable def markov (n : ℕ) (hδ : T.δ ≠ 0) : JW.Markov (T.tl n) where
  τ := (T.δ ^ n)⁻¹ • T.tr n
  one := by
    show (T.δ ^ n)⁻¹ * T.tr n 1 = 1
    have : T.tr n 1 = T.δ ^ n := by
      induction n with
      | zero => rw [pow_zero]; exact T.tr_zero
      | succ n ih => rw [← T.wr_one, T.tr_wr, ih, pow_succ, mul_comm]
    rw [this, inv_mul_cancel₀ (pow_ne_zero _ hδ)]
  cyc := fun x y => by
    show (T.δ ^ n)⁻¹ * T.tr n (x * y) = (T.δ ^ n)⁻¹ * T.tr n (y * x)
    rw [mul_def, mul_def, T.tr_comp]
  markov := fun m h1 h2 x hx => by
    show T.δ * ((T.δ ^ n)⁻¹ * T.tr n (x * (T.tl n).e m)) = (T.δ ^ n)⁻¹ * T.tr n x
    rw [tl_e, ← T.tr_markov n m h1 h2 x hx]; ring

/-- **The closure of a Jones–Wenzl idempotent is its loop value.** -/
theorem tr_f (n m : ℕ) (hδ : T.δ ≠ 0) (hm : m ≤ n) (hΔ : JW.Good (T.tl n) m) :
    T.tr n (T.f n m) = T.δ ^ (n - m) * JW.Δ T.δ m := by
  have h := JW.trace_f (T.tl n) (T.markov n hδ) m hm hΔ
  simp only [markov, LinearMap.smul_apply, smul_eq_mul, tl_δ] at h
  rw [← h, show T.δ ^ n = T.δ ^ (n - m) * T.δ ^ m by rw [← pow_add, Nat.sub_add_cancel hm]]
  have hne : T.δ ^ (n - m) * T.δ ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hδ) (pow_ne_zero _ hδ)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end TLCat
end TLC
end JonesRec
