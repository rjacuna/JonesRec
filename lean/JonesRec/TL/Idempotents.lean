import JonesRec.TL.JWExt
import JonesRec.TL.Planar

/-!
# Jones–Wenzl idempotents in the Temperley–Lieb category

The theta net of layer 3(a) puts Jones–Wenzl idempotents on blocks of strands of a `TLCat` (`f N a` on the
first `a` strands, `fsh N k b` on the `b` strands after strand `k`) and moves caps and cups past them. This file
collects what is needed about them, all derived from the naturality of the Wenzl recursion (`JW.f_rel`) and the
ideal-inclusion lemma (`JW.f_sub_one_mem_of_map`) of `JWExt.lean`, and the positional lemmas of `Planar.lean`:

* **intertwining**: a cap or cup at `i ≥ a` slides past `f a` (`cap_f`, `f_cup`), and one at `i ≤ k` slides
  past the block after strand `k + 2`, which becomes the block after strand `k` (`cap_fsh`, `fsh_cup`);
* **commutation**: `f a` and a cap–cup `e i` commute with a block idempotent to their right (`f_comm_fsh`,
  `e_comm_fsh`), so `f_a ⊗ f_b` is well defined;
* **absorption**: `f c` absorbs any block idempotent inside its strands (`f_mul_fsh`), and a block idempotent
  absorbs any block inside it (`fsh_mul_fsh`); a cap or cup on two strands of an idempotent kills it
  (`cap_f_eq_zero`, `f_cup_eq_zero`);
* **`ff N a b = f_a ⊗ f_b`**: idempotent (`ff_idem`, `ff_comp_ff`), it moves past the cup or cap at position `a`
  as `G = f_a ⊗ 1 ⊗ 1 ⊗ f_b` (`cup_ff`, `ff_cap`), and `F = f_{a+1} ⊗ f_{b+1}` swallows `G` on either side
  (`ff_mul_G`, `G_mul_ff`). These give the absorption `V (m + 1) = F ∘ cup₀ ∘ V m` of the vertex.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### Caps and cups past the idempotents -/

/-- A cap intertwines the idempotents of two structures whose generators it intertwines. -/
theorem cap_rel_f (N i : ℕ) (T₁ : JW.TL K (T.End (N + 2))) (T₂ : JW.TL K (T.End N)) (hδ : T₁.δ = T₂.δ) (a : ℕ)
    (he : ∀ j, 1 ≤ j → j < a → T.comp (T.cap N i) (T₁.e j) = T.comp (T₂.e j) (T.cap N i)) :
    T.comp (T.cap N i) (JW.f T₁ a) = T.comp (JW.f T₂ a) (T.cap N i) := by
  refine JW.f_rel T₁ T₂ hδ (fun x x' => T.comp (T.cap N i) x = T.comp x' (T.cap N i)) ?_ ?_ ?_ a he
  · show T.comp (T.cap N i) (T.id (N + 2)) = T.comp (T.id N) (T.cap N i)
    rw [T.comp_id, T.id_comp]
  · intro x x' y y' hx hy
    show T.comp (T.cap N i) (T.comp x y) = T.comp (T.comp x' y') (T.cap N i)
    rw [← T.comp_assoc, hx, T.comp_assoc, hy, ← T.comp_assoc]
  · intro c x x' y y' hx hy
    show T.comp (T.cap N i) (x - c • y) = T.comp (x' - c • y') (T.cap N i)
    rw [T.comp_sub_right, T.comp_sub_left, T.comp_smul_right, T.comp_smul_left, hx, hy]

/-- A cup intertwines the idempotents of two structures whose generators it intertwines. -/
theorem cup_rel_f (N i : ℕ) (T₁ : JW.TL K (T.End (N + 2))) (T₂ : JW.TL K (T.End N)) (hδ : T₁.δ = T₂.δ) (a : ℕ)
    (he : ∀ j, 1 ≤ j → j < a → T.comp (T₁.e j) (T.cup N i) = T.comp (T.cup N i) (T₂.e j)) :
    T.comp (JW.f T₁ a) (T.cup N i) = T.comp (T.cup N i) (JW.f T₂ a) := by
  refine JW.f_rel T₁ T₂ hδ (fun x x' => T.comp x (T.cup N i) = T.comp (T.cup N i) x') ?_ ?_ ?_ a he
  · show T.comp (T.id (N + 2)) (T.cup N i) = T.comp (T.cup N i) (T.id N)
    rw [T.comp_id, T.id_comp]
  · intro x x' y y' hx hy
    show T.comp (T.comp x y) (T.cup N i) = T.comp (T.cup N i) (T.comp x' y')
    rw [T.comp_assoc, hy, ← T.comp_assoc, hx, T.comp_assoc]
  · intro c x x' y y' hx hy
    show T.comp (x - c • y) (T.cup N i) = T.comp (T.cup N i) (x' - c • y')
    rw [T.comp_sub_right, T.comp_sub_left, T.comp_smul_right, T.comp_smul_left, hx, hy]

/-- **A cap at `i ≥ a` slides past the Jones–Wenzl idempotent on the first `a` strands.** -/
theorem cap_f (N i a : ℕ) (ha : a ≤ i) (hi : i ≤ N) :
    T.comp (T.cap N i) (T.f (N + 2) a) = T.comp (T.f N a) (T.cap N i) := by
  refine T.cap_rel_f N i (T.tl (N + 2)) (T.tl N) rfl a fun j hj1 hj2 => ?_
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = j' + 2 + k := ⟨i - (j' + 2), by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  exact T.cap_e_far_left N' j' k (by omega)

/-- A cup at `i ≥ a` slides past the Jones–Wenzl idempotent on the first `a` strands. -/
theorem f_cup (N i a : ℕ) (ha : a ≤ i) (hi : i ≤ N) :
    T.comp (T.f (N + 2) a) (T.cup N i) = T.comp (T.cup N i) (T.f N a) := by
  refine T.cup_rel_f N i (T.tl (N + 2)) (T.tl N) rfl a fun j hj1 hj2 => ?_
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = j' + 2 + k := ⟨i - (j' + 2), by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  exact T.cup_e_far_left N' j' k (by omega)

/-- **A cap at `i ≤ k` slides past the block idempotent on strands `k + 3 … k + 2 + b`**, which becomes the one
on strands `k + 1 … k + b`. -/
theorem cap_fsh (N i k b : ℕ) (hik : i ≤ k) (hkb : k + b ≤ N) :
    T.comp (T.cap N i) (T.fsh (N + 2) (k + 2) b) = T.comp (T.fsh N k b) (T.cap N i) := by
  refine T.cap_rel_f N i (T.tlShift (N + 2) (k + 2)) (T.tlShift N k) rfl b fun j hj1 hj2 => ?_
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  have h := T.cap_e_far_right N' i (k + j - i - 1) (by omega)
  rw [show i + 3 + (k + j - i - 1) = k + 2 + j by omega, show i + 1 + (k + j - i - 1) = k + j by omega] at h
  exact h

/-- A cup at `i ≤ k` slides past the block idempotent on strands `k + 3 … k + 2 + b`. -/
theorem fsh_cup (N i k b : ℕ) (hik : i ≤ k) (hkb : k + b ≤ N) :
    T.comp (T.fsh (N + 2) (k + 2) b) (T.cup N i) = T.comp (T.cup N i) (T.fsh N k b) := by
  refine T.cup_rel_f N i (T.tlShift (N + 2) (k + 2)) (T.tlShift N k) rfl b fun j hj1 hj2 => ?_
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  have h := T.cup_e_far_right N' i (k + j - i - 1) (by omega)
  rw [show i + 3 + (k + j - i - 1) = k + 2 + j by omega, show i + 1 + (k + j - i - 1) = k + j by omega] at h
  exact h

/-! ### Commutation with a block idempotent to the right -/

/-- `f a` commutes with a block idempotent to its right (`f_a ⊗ f_b` is well defined). -/
theorem f_comm_fsh (N a k b : ℕ) (hak : a ≤ k) (hkb : k + b ≤ N) :
    T.f N a * T.fsh N k b = T.fsh N k b * T.f N a := by
  refine JW.f_rel (T.tlShift N k) (T.tlShift N k) rfl (fun x _ => T.f N a * x = x * T.f N a) ?_ ?_ ?_ b ?_
  · simp
  · intro x x' y y' hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  · intro c x x' y y' hx hy
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy]
  · intro j hj1 hj2
    exact JW.f_comm (T.tl N) a (k + j) (by omega) (by show k + j < N; omega)

/-- A cap–cup to the left of a block commutes with the block idempotent. -/
theorem e_comm_fsh (N i k b : ℕ) (hik : i + 1 ≤ k) (hkb : k + b ≤ N) :
    T.e N i * T.fsh N k b = T.fsh N k b * T.e N i := by
  match i with
  | 0 => rw [T.e_zero]; simp
  | i + 1 =>
    refine JW.f_rel (T.tlShift N k) (T.tlShift N k) rfl
      (fun x _ => T.e N (i + 1) * x = x * T.e N (i + 1)) ?_ ?_ ?_ b ?_
    · simp
    · intro x x' y y' hx hy
      rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    · intro c x x' y y' hx hy
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy]
    · intro j hj1 hj2
      exact (T.tl N).far (i + 1) (k + j) (by omega) (by omega) (by show k + j < N; omega)

/-! ### Absorption of a block idempotent -/

/-- The block ideal after strand `k` on `m` strands is inside the ideal on the first `c ≥ k + m` strands. -/
theorem I_tlShift_le (N k m c : ℕ) (h : k + m ≤ c) : JW.I (T.tlShift N k) m ≤ JW.I (T.tl N) c :=
  JW.I_le_of_map (T.tlShift N k) (T.tl N) (fun i => k + i) m c (fun i h1 h2 => ⟨by omega, by omega⟩)
    (fun i _ _ => rfl)

theorem fsh_sub_one_mem (N k m c : ℕ) (h : k + m ≤ c) : T.fsh N k m - 1 ∈ JW.I (T.tl N) c :=
  T.I_tlShift_le N k m c h (JW.f_sub_one_mem _ m)

/-- **`f c` absorbs any block idempotent inside its strands.** -/
theorem f_mul_fsh (N k m c : ℕ) (h : k + m ≤ c) (hc : c ≤ N) (hΔ : JW.Good (T.tl N) c) :
    T.f N c * T.fsh N k m = T.f N c ∧ T.fsh N k m * T.f N c = T.f N c := by
  have h := JW.I_mul_f (T.tl N) hc hΔ (T.fsh_sub_one_mem N k m c h)
  constructor
  · have := h.2; rwa [mul_sub, mul_one, sub_eq_zero] at this
  · have := h.1; rwa [sub_mul, one_mul, sub_eq_zero] at this

/-- A block idempotent absorbs any block idempotent inside its strands. -/
theorem fsh_mul_fsh (N k c k' m : ℕ) (hk : k ≤ k') (h : k' + m ≤ k + c) (hc : k + c ≤ N)
    (hΔ : JW.Good (T.tl N) c) :
    T.fsh N k c * T.fsh N k' m = T.fsh N k c ∧ T.fsh N k' m * T.fsh N k c = T.fsh N k c := by
  have hI : T.fsh N k' m - 1 ∈ JW.I (T.tlShift N k) c :=
    JW.f_sub_one_mem_of_map (T.tlShift N k') (T.tlShift N k) (fun i => k' - k + i) m c
      (fun i h1 h2 => ⟨by omega, by omega⟩)
      (fun i _ _ => by show T.e N (k' + i) = T.e N (k + (k' - k + i)); congr 1; omega)
  have h := JW.I_mul_f (T.tlShift N k) (by show c ≤ N - k; omega) hΔ hI
  constructor
  · have := h.2; rwa [mul_sub, mul_one, sub_eq_zero] at this
  · have := h.1; rwa [sub_mul, one_mul, sub_eq_zero] at this

/-! ### Annihilation by a cap or cup -/

/-- **A cap on two strands of a Jones–Wenzl idempotent kills it.** -/
theorem cap_f_eq_zero (N i m : ℕ) (hδ : T.δ ≠ 0) (hi : i + 2 ≤ m) (hm : m ≤ N + 2) (hiN : i ≤ N)
    (hΔ : JW.Good (T.tl (N + 2)) m) : T.comp (T.cap N i) (T.f (N + 2) m) = 0 := by
  have h := JW.e_mul_f (T.tl (N + 2)) m hm hΔ (i := i + 1) (by omega) (by omega)
  rw [tl_e, mul_def] at h
  rw [T.cap_eq_smul_cap_e N i hiN hδ, T.comp_smul_left, T.comp_assoc, h, T.comp_zero, smul_zero]

/-- A cup on two strands of a Jones–Wenzl idempotent kills it. -/
theorem f_cup_eq_zero (N i m : ℕ) (hδ : T.δ ≠ 0) (hi : i + 2 ≤ m) (hm : m ≤ N + 2) (hiN : i ≤ N)
    (hΔ : JW.Good (T.tl (N + 2)) m) : T.comp (T.f (N + 2) m) (T.cup N i) = 0 := by
  have h := JW.f_mul_e (T.tl (N + 2)) m hm hΔ (i := i + 1) (by omega) (by omega)
  rw [tl_e, mul_def] at h
  rw [T.cup_eq_smul_e_cup N i hiN hδ, T.comp_smul_right, ← T.comp_assoc, h, T.zero_comp, smul_zero]

/-! ### `f_a ⊗ f_b` -/

/-- `f_a ⊗ f_b` on `N` strands: the product of the two block idempotents. -/
noncomputable abbrev ff (N a b : ℕ) : T.End N := T.f N a * T.fsh N a b

/-- `f_a ⊗ f_b` is idempotent. -/
theorem ff_idem (N a b : ℕ) (hab : a + b ≤ N) (hΔa : JW.Good (T.tl N) a) (hΔb : JW.Good (T.tl N) b) :
    T.ff N a b * T.ff N a b = T.ff N a b := by
  have h1 := JW.idem (T.tl N) a (by show a ≤ N; omega) hΔa
  have h2 := JW.idem (T.tlShift N a) b (by show b ≤ N - a; omega) hΔb
  rw [ff, mul_assoc, ← mul_assoc (T.fsh N a b), ← T.f_comm_fsh N a a b le_rfl hab, mul_assoc, ← mul_assoc,
    ← mul_assoc]
  rw [h1, mul_assoc, h2]

theorem ff_comp_ff (N a b : ℕ) (hab : a + b ≤ N) (hΔa : JW.Good (T.tl N) a) (hΔb : JW.Good (T.tl N) b)
    {k : ℕ} (X : T.Hom k N) : T.comp (T.ff N a b) (T.comp (T.ff N a b) X) = T.comp (T.ff N a b) X := by
  rw [← T.comp_assoc, ← T.mul_def, T.ff_idem N a b hab hΔa hΔb]

/-- `cup₀ ∘ (f_a ⊗ f_b) = (f_a ⊗ 1 ⊗ 1 ⊗ f_b) ∘ cup₀`. -/
theorem cup_ff (N a b : ℕ) (hab : a + b ≤ N) :
    T.comp (T.cup N a) (T.ff N a b) = T.comp (T.f (N + 2) a * T.fsh (N + 2) (a + 2) b) (T.cup N a) := by
  rw [ff, T.mul_def, T.mul_def, ← T.comp_assoc, ← T.f_cup N a a le_rfl (by omega), T.comp_assoc,
    ← T.fsh_cup N a a b le_rfl hab, T.comp_assoc]

/-- `(f_a ⊗ f_b) ∘ cap₀ = cap₀ ∘ (f_a ⊗ 1 ⊗ 1 ⊗ f_b)`. -/
theorem ff_cap (N a b : ℕ) (hab : a + b ≤ N) :
    T.comp (T.ff N a b) (T.cap N a) = T.comp (T.cap N a) (T.f (N + 2) a * T.fsh (N + 2) (a + 2) b) := by
  rw [ff, T.mul_def, T.mul_def, T.comp_assoc, ← T.cap_fsh N a a b le_rfl hab, ← T.comp_assoc,
    ← T.cap_f N a a le_rfl (by omega), T.comp_assoc]

/-- `F ∘ G = F`: `f_{a+1} ⊗ f_{b+1}` swallows `f_a ⊗ 1 ⊗ 1 ⊗ f_b`. -/
theorem ff_mul_G (N a b : ℕ) (hab : a + b ≤ N) (hΔa : JW.Good (T.tl (N + 2)) (a + 1))
    (hΔb : JW.Good (T.tl (N + 2)) (b + 1)) :
    T.ff (N + 2) (a + 1) (b + 1) * (T.f (N + 2) a * T.fsh (N + 2) (a + 2) b) = T.ff (N + 2) (a + 1) (b + 1) := by
  rw [ff, mul_assoc, ← mul_assoc (T.fsh (N + 2) (a + 1) (b + 1)),
    ← T.f_comm_fsh (N + 2) a (a + 1) (b + 1) (by omega) (by omega), mul_assoc,
    (T.fsh_mul_fsh (N + 2) (a + 1) (b + 1) (a + 2) b (by omega) (by omega) (by omega) hΔb).1,
    ← mul_assoc, (JW.absorb (T.tl (N + 2)) (m := a) (n := a + 1) (by omega) (by show a + 1 ≤ N + 2; omega) hΔa).1]

/-- `G ∘ F = F`. -/
theorem G_mul_ff (N a b : ℕ) (hab : a + b ≤ N) (hΔa : JW.Good (T.tl (N + 2)) (a + 1))
    (hΔb : JW.Good (T.tl (N + 2)) (b + 1)) :
    (T.f (N + 2) a * T.fsh (N + 2) (a + 2) b) * T.ff (N + 2) (a + 1) (b + 1) = T.ff (N + 2) (a + 1) (b + 1) := by
  rw [ff, mul_assoc, ← mul_assoc (T.fsh (N + 2) (a + 2) b),
    ← T.f_comm_fsh (N + 2) (a + 1) (a + 2) b (by omega) (by omega), mul_assoc,
    (T.fsh_mul_fsh (N + 2) (a + 1) (b + 1) (a + 2) b (by omega) (by omega) (by omega) hΔb).2,
    ← mul_assoc, (JW.absorb (T.tl (N + 2)) (m := a) (n := a + 1) (by omega) (by show a + 1 ≤ N + 2; omega) hΔa).2]

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms (or fewer).
#print axioms JonesRec.TLC.TLCat.cap_f
#print axioms JonesRec.TLC.TLCat.fsh_mul_fsh
#print axioms JonesRec.TLC.TLCat.ff_mul_G
