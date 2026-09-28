import JonesRec.TL.Fusion
import JonesRec.TL.ShiftL

/-!
# Interchange laws (N4 glue)

`wrn j x = x ⊗ id_j` (adding `j` straight strands on the right) and its linear-map form `wrnL`; left
composition as a linear map `compL`. Idempotents are stable under adding strands: `wr_f`, `wr_fsh`, `wrn_f`,
`wrn_fsh'`, `wrn_ff`.

The two interchange laws used by the fusion-tree spanning arguments:
* **(I1)** `wrn_fsh` : a generated `u`, tensored with `j` strands, commutes with the block idempotent on those
  strands. Proved via (E) `wr2_e_word`/`wr2_e_gen` (two added strands, literal indices) and (E′) `wrn_e_gen`
  (induction on `j`), then `JW.f_rel`.
* **(I2)** `f_gen_shiftL` : the idempotent on the first `x` strands commutes with maps generated in `shiftL x`
  (`Word` induction, then span induction); `word_shiftL`/`gen_shiftL` : generated in `shiftL k` ⇒ generated in `T`.

Also: absorption of block idempotents by a labelled vertex (`f_Vg`, `fsh_Vg`) and the cast API `eqH`
(`eqH_self`, `eqH_comp_eqH`, `eqH_mem_gen`, `eqH_f`, `eqH_fsh`, `eqH_conj3`).
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

section Glue

/-- `wrn j x = x ⊗ id_j`: `j` straight strands added on the right. -/
def wrn {a b : ℕ} : (j : ℕ) → T.Hom a b → T.Hom (a + j) (b + j)
  | 0, x => x
  | j + 1, x => T.wr (wrn j x)

theorem wrn_comp {a b c : ℕ} (j : ℕ) (x : T.Hom b c) (y : T.Hom a b) :
    T.wrn j (T.comp x y) = T.comp (T.wrn j x) (T.wrn j y) := by
  induction j with
  | zero => rfl
  | succ j ih => show T.wr _ = T.comp (T.wr _) (T.wr _); rw [ih, T.wr_comp]

theorem wrn_id (a j : ℕ) : T.wrn j (T.id a) = T.id (a + j) := by
  induction j with
  | zero => rfl
  | succ j ih => show T.wr _ = _; rw [ih]; exact T.wr_id _

theorem wr_f (a m : ℕ) (hm : m ≤ a) : T.wr (T.f a m) = T.f (a + 1) m :=
  JW.f_rel (T.tl a) (T.tl (a + 1)) rfl (fun x y => T.wrAlg a x = y) (map_one _)
    (fun x x' y y' hx hy => by simp only [map_mul, hx, hy])
    (fun c x x' y y' hx hy => by simp only [map_sub, map_smul, hx, hy]) m
    (fun j _ hj => T.wr_e a j (by omega))

theorem wr_fsh (a k m : ℕ) (hkm : k + m ≤ a) : T.wr (T.fsh a k m) = T.fsh (a + 1) k m :=
  JW.f_rel (T.tlShift a k) (T.tlShift (a + 1) k) rfl (fun x y => T.wrAlg a x = y) (map_one _)
    (fun x x' y y' hx hy => by simp only [map_mul, hx, hy])
    (fun c x x' y y' hx hy => by simp only [map_sub, map_smul, hx, hy]) m
    (fun j _ hj => T.wr_e a (k + j) (by omega))

theorem wrn_f (a m j : ℕ) (hm : m ≤ a) : T.wrn j (T.f a m) = T.f (a + j) m := by
  induction j with
  | zero => rfl
  | succ j ih => show T.wr _ = _; rw [ih]; exact T.wr_f (a + j) m (le_trans hm (Nat.le_add_right a j))

/-- (E) a generated map, with two strands added on the right, commutes with the cap-cup on those two strands. -/
theorem wr2_e_word {a b : ℕ} {u : T.Hom a b} (hu : T.Word a b u) :
    T.comp (T.wr (T.wr u)) (T.e (a + 2) (a + 1)) = T.comp (T.e (b + 2) (b + 1)) (T.wr (T.wr u)) := by
  induction hu with
  | id => rw [T.wr_id, T.wr_id, T.comp_id, T.id_comp]
  | @cup m i hi x hx ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    rw [T.wr_comp, T.wr_comp, T.wr_cup _ _ hi, T.wr_cup _ _ (by omega), T.comp_assoc, ih, ← T.comp_assoc,
      ← T.comp_assoc]
    congr 1
    have h := T.cup_e_far_right (i + k) i k le_rfl
    rw [show i + 3 + k = i + k + 3 by omega, show i + 1 + k = i + k + 1 by omega] at h
    exact h.symm
  | @cap m i hi x hx ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    rw [T.wr_comp, T.wr_comp, T.wr_cap _ _ hi, T.wr_cap _ _ (by omega), T.comp_assoc, ih, ← T.comp_assoc,
      ← T.comp_assoc]
    congr 1
    have h := T.cap_e_far_right (i + k) i k le_rfl
    rw [show i + 3 + k = i + k + 3 by omega, show i + 1 + k = i + k + 1 by omega] at h
    exact h

theorem wr2_e_gen {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    T.comp (T.wr (T.wr u)) (T.e (a + 2) (a + 1)) = T.comp (T.e (b + 2) (b + 1)) (T.wr (T.wr u)) := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact T.wr2_e_word hx
  | zero => rw [T.wr_zero, T.wr_zero, T.zero_comp, T.comp_zero]
  | add x y _ _ hx hy => rw [T.wr_add, T.wr_add, T.comp_add_left, T.comp_add_right, hx, hy]
  | smul c x _ hx => rw [T.wr_smul, T.wr_smul, T.comp_smul_left, T.comp_smul_right, hx]

theorem wrn_mem_gen {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) (j : ℕ) : T.wrn j u ∈ T.Gen (a + j) (b + j) := by
  induction j with
  | zero => exact hu
  | succ j ih => exact T.gen_wr ih

/-- (E') `wrn j u` intertwines the cap-cups among the `j` added strands. -/
theorem wrn_e_gen {a b : ℕ} {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    ∀ j i, 1 ≤ i → i < j →
      T.comp (T.wrn j u) (T.e (a + j) (a + i)) = T.comp (T.e (b + j) (b + i)) (T.wrn j u) := by
  intro j
  induction j with
  | zero => intro i _ h; omega
  | succ j ih =>
    intro i hi hij
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
    · show T.comp (T.wr (T.wrn j u)) (T.e (a + j + 1) (a + i)) = T.comp (T.e (b + j + 1) (b + i)) (T.wr (T.wrn j u))
      rw [← T.wr_e _ _ (by omega), ← T.wr_e _ _ (by omega), ← T.wr_comp, ← T.wr_comp, ih i hi h]
    · subst h
      obtain ⟨j', rfl⟩ : ∃ j', i = j' + 1 := ⟨i - 1, by omega⟩
      exact T.wr2_e_gen (T.wrn_mem_gen hu j')

/-- (I1) interchange: a generated `u`, tensored with `j` strands, commutes with the block idempotent on them. -/
theorem wrn_fsh {a b : ℕ} (j : ℕ) {u : T.Hom a b} (hu : u ∈ T.Gen a b) :
    T.comp (T.wrn j u) (T.fsh (a + j) a j) = T.comp (T.fsh (b + j) b j) (T.wrn j u) :=
  JW.f_rel (T.tlShift (a + j) a) (T.tlShift (b + j) b) rfl
    (fun x y => T.comp (T.wrn j u) x = T.comp y (T.wrn j u))
    (by show T.comp _ (T.id _) = T.comp (T.id _) _; rw [T.comp_id, T.id_comp])
    (fun x x' y y' hx hy => by
      show T.comp _ (T.comp x y) = T.comp (T.comp x' y') _
      rw [← T.comp_assoc, hx, T.comp_assoc, hy, T.comp_assoc])
    (fun c x x' y y' hx hy => by
      show T.comp _ (x - c • y) = T.comp (x' - c • y') _
      rw [T.comp_sub_right, T.comp_sub_left, T.comp_smul_right, T.comp_smul_left, hx, hy])
    j (fun i hi hij => T.wrn_e_gen hu j i hi hij)

theorem word_shiftL (k : ℕ) (hδ : T.δ ≠ 0) {n m : ℕ} {x : (T.shiftL k hδ).Hom n m}
    (hx : (T.shiftL k hδ).Word n m x) : (x : T.Hom (k + n) (k + m)) ∈ T.Gen (k + n) (k + m) := by
  induction hx with
  | id => exact T.id_mem_gen _
  | @cup m i hi x hx ih => exact T.gen_comp (T.cup_mem_gen (k + m) (k + i) (by omega)) ih
  | @cap m i hi x hx ih => exact T.gen_comp (T.cap_mem_gen (k + m) (k + i) (by omega)) ih

theorem gen_shiftL (k : ℕ) (hδ : T.δ ≠ 0) {n m : ℕ} {x : (T.shiftL k hδ).Hom n m}
    (hx : x ∈ (T.shiftL k hδ).Gen n m) : (x : T.Hom (k + n) (k + m)) ∈ T.Gen (k + n) (k + m) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact T.word_shiftL k hδ hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

/-- (I2) the idempotent on the first `x` strands commutes with maps generated in `shiftL x`. -/
theorem f_word_shiftL (x : ℕ) (hδ : T.δ ≠ 0) {a b : ℕ} {u : (T.shiftL x hδ).Hom a b}
    (hu : (T.shiftL x hδ).Word a b u) : T.comp (T.f (x + b) x) u = T.comp u (T.f (x + a) x) := by
  induction hu with
  | id => show T.comp _ (T.id (x + a)) = T.comp (T.id (x + a)) _; rw [T.comp_id, T.id_comp]
  | @cup m i hi y hy ih =>
    show T.comp (T.f (x + m + 2) x) (T.comp (T.cup (x + m) (x + i)) y)
      = T.comp (T.comp (T.cup (x + m) (x + i)) y) (T.f (x + a) x)
    rw [← T.comp_assoc, T.f_cup (x + m) (x + i) x (by omega) (by omega), T.comp_assoc, ih, T.comp_assoc]
  | @cap m i hi y hy ih =>
    show T.comp (T.f (x + m) x) (T.comp (T.cap (x + m) (x + i)) y)
      = T.comp (T.comp (T.cap (x + m) (x + i)) y) (T.f (x + a) x)
    have ih' : T.comp (T.f (x + m + 2) x) y = T.comp y (T.f (x + a) x) := ih
    rw [← T.comp_assoc, ← T.cap_f (x + m) (x + i) x (by omega) (by omega), T.comp_assoc, ih', T.comp_assoc]

theorem f_gen_shiftL (x : ℕ) (hδ : T.δ ≠ 0) {a b : ℕ} {u : (T.shiftL x hδ).Hom a b}
    (hu : u ∈ (T.shiftL x hδ).Gen a b) : T.comp (T.f (x + b) x) u = T.comp u (T.f (x + a) x) := by
  induction hu using Submodule.span_induction with
  | mem y hy => exact T.f_word_shiftL x hδ hy
  | zero => exact (T.comp_zero _).trans (T.zero_comp _).symm
  | add y z _ _ hy hz =>
    exact (T.comp_add_right _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans (T.comp_add_left _ _ _).symm)
  | smul c y _ hy =>
    exact (T.comp_smul_right _ _ _).trans ((congrArg (c • ·) hy).trans (T.comp_smul_left _ _ _).symm)

end Glue

/-! ## Linearity of `wrn`, idempotents under `wrn` -/

theorem wrn_smul {a b : ℕ} (j : ℕ) (c : K) (x : T.Hom a b) : T.wrn j (c • x) = c • T.wrn j x := by
  induction j with
  | zero => rfl
  | succ j ih => show T.wr _ = c • T.wr _; rw [ih, T.wr_smul]

theorem wrn_zero {a b : ℕ} (j : ℕ) : T.wrn j (0 : T.Hom a b) = 0 := by
  simpa using T.wrn_smul j (0 : K) (0 : T.Hom a b)

theorem wrn_add {a b : ℕ} (j : ℕ) (x y : T.Hom a b) : T.wrn j (x + y) = T.wrn j x + T.wrn j y := by
  induction j with
  | zero => rfl
  | succ j ih => show T.wr _ = T.wr _ + T.wr _; rw [ih, T.wr_add]

/-- `wrn j` as a linear map. -/
noncomputable def wrnL {a b : ℕ} (j : ℕ) : T.Hom a b →ₗ[K] T.Hom (a + j) (b + j) where
  toFun := T.wrn j
  map_add' := T.wrn_add j
  map_smul' := T.wrn_smul j

/-- Left composition `x ↦ P ∘ x` as a linear map. -/
noncomputable def compL {n m k : ℕ} (P : T.Hom m k) : T.Hom n m →ₗ[K] T.Hom n k where
  toFun x := T.comp P x
  map_add' x y := T.comp_add_right P x y
  map_smul' c x := T.comp_smul_right c P x

theorem wrn_fsh' (a k m j : ℕ) (h : k + m ≤ a) : T.wrn j (T.fsh a k m) = T.fsh (a + j) k m := by
  induction j with
  | zero => rfl
  | succ j ih => show T.wr _ = _; rw [ih]; exact T.wr_fsh (a + j) k m (le_trans h (Nat.le_add_right a j))

theorem wrn_ff (a x y j : ℕ) (h : x + y ≤ a) : T.wrn j (T.ff a x y) = T.ff (a + j) x y := by
  show T.wrn j (T.comp _ _) = T.comp _ _
  rw [T.wrn_comp, T.wrn_f _ _ _ (by omega), T.wrn_fsh' _ _ _ _ h]

/-! ## Absorption of block idempotents by a labelled vertex -/

/-- absorption of the left block idempotent by a labelled vertex -/
theorem f_Vg (a b c : ℕ) (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0) :
    T.comp (T.f (a + b) a) (T.Vg a b c) = T.Vg a b c := by
  have hff : T.f (a + b) a * T.ff (a + b) a b = T.ff (a + b) a b := by
    rw [ff, ← mul_assoc, JW.idem (T.tl (a + b)) a (by show a ≤ a + b; omega) (fun k hk => hΔ k (by omega))]
  have h : T.comp (T.ff (a + b) a b) (T.Vg a b c) = T.Vg a b c := T.ff_VgM hΔ
  have hff' : T.comp (T.f (a + b) a) (T.ff (a + b) a b) = T.ff (a + b) a b := hff
  calc T.comp (T.f (a + b) a) (T.Vg a b c)
      = T.comp (T.f (a + b) a) (T.comp (T.ff (a + b) a b) (T.Vg a b c)) := by rw [h]
    _ = T.comp (T.ff (a + b) a b) (T.Vg a b c) := by rw [← T.comp_assoc, hff']
    _ = T.Vg a b c := h

/-- absorption of the right block idempotent by a labelled vertex -/
theorem fsh_Vg (a b c : ℕ) (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0) :
    T.comp (T.fsh (a + b) a b) (T.Vg a b c) = T.Vg a b c := by
  have hff : T.fsh (a + b) a b * T.ff (a + b) a b = T.ff (a + b) a b := by
    rw [ff, ← mul_assoc, ← T.f_comm_fsh (a + b) a a b le_rfl le_rfl, mul_assoc,
      JW.idem (T.tlShift (a + b) a) b (by show b ≤ a + b - a; omega) (fun k hk => hΔ k (by omega))]
  have h : T.comp (T.ff (a + b) a b) (T.Vg a b c) = T.Vg a b c := T.ff_VgM hΔ
  have hff' : T.comp (T.fsh (a + b) a b) (T.ff (a + b) a b) = T.ff (a + b) a b := hff
  calc T.comp (T.fsh (a + b) a b) (T.Vg a b c)
      = T.comp (T.fsh (a + b) a b) (T.comp (T.ff (a + b) a b) (T.Vg a b c)) := by rw [h]
    _ = T.comp (T.ff (a + b) a b) (T.Vg a b c) := by rw [← T.comp_assoc, hff']
    _ = T.Vg a b c := h

/-! ## The cast `eqH` -/

/-- The identity cast along an equality of strand counts. -/
def eqH {n n' : ℕ} (h : n = n') : T.Hom n n' := h ▸ T.id n

theorem eqH_self {n : ℕ} (h : n = n) : T.eqH h = T.id n := rfl

theorem eqH_comp_eqH {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') :
    T.comp (T.eqH h') (T.eqH h) = T.eqH (h.trans h') := by
  subst h h'; exact T.id_comp _

theorem eqH_mem_gen {n n' : ℕ} (h : n = n') : T.eqH h ∈ T.Gen n n' := by
  subst h; exact T.id_mem_gen _

theorem eqH_f {N N' : ℕ} (h : N = N') (a : ℕ) : T.comp (T.eqH h) (T.f N a) = T.comp (T.f N' a) (T.eqH h) := by
  subst h; show T.comp (T.id N) _ = T.comp _ (T.id N); rw [T.id_comp, T.comp_id]

theorem eqH_fsh {N N' : ℕ} (h : N = N') (k m : ℕ) :
    T.comp (T.eqH h) (T.fsh N k m) = T.comp (T.fsh N' k m) (T.eqH h) := by
  subst h; show T.comp (T.id N) _ = T.comp _ (T.id N); rw [T.id_comp, T.comp_id]

theorem eqH_conj3 {N N' : ℕ} (h : N = N') {z : ℕ} (a k₁ m₁ k₂ m₂ : ℕ) (Z : T.Hom z N) :
    T.comp (T.eqH h.symm) (T.comp (T.f N' a) (T.comp (T.fsh N' k₁ m₁) (T.comp (T.fsh N' k₂ m₂) (T.comp (T.eqH h) Z))))
      = T.comp (T.f N a) (T.comp (T.fsh N k₁ m₁) (T.comp (T.fsh N k₂ m₂) Z)) := by
  subst h
  show T.comp (T.id N) (T.comp _ (T.comp _ (T.comp _ (T.comp (T.id N) Z)))) = _
  simp only [T.id_comp]

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.wrn_fsh
#print axioms JonesRec.TLC.TLCat.f_gen_shiftL
#print axioms JonesRec.TLC.TLCat.gen_shiftL
#print axioms JonesRec.TLC.TLCat.wrn_ff
#print axioms JonesRec.TLC.TLCat.f_Vg
#print axioms JonesRec.TLC.TLCat.fsh_Vg
#print axioms JonesRec.TLC.TLCat.eqH_conj3
