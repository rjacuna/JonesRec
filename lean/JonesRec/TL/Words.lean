import JonesRec.TL.Bubble

/-!
# Words: generated morphisms and the normal form (N1)

`Word` (generators composed on the left), `Gen := span Word`, closure under `comp`/`wr`, the
cup/cap words `CupW`/`CapW`, the normal form `NFs = span (cups ∘ caps)`, cap sliding (`slide`),
and `gen_le_NFs`: every generated morphism is a combination of `cups ∘ caps`. Also the memberships
`e`, `JW.word`, `JW.A`, `cupsN`, `capsN`, `V`, `Vs` in `Gen`.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- Positional words: generators composed on the left. -/
inductive Word : ∀ n m : ℕ, T.Hom n m → Prop
  | id (n : ℕ) : Word n n (T.id n)
  | cup {n m : ℕ} (i : ℕ) (hi : i ≤ m) {x : T.Hom n m} : Word n m x → Word n (m + 2) (T.comp (T.cup m i) x)
  | cap {n m : ℕ} (i : ℕ) (hi : i ≤ m) {x : T.Hom n (m + 2)} : Word n (m + 2) x →
      Word n m (T.comp (T.cap m i) x)

/-- The generated morphisms. -/
def Gen (n m : ℕ) : Submodule K (T.Hom n m) := Submodule.span K {x | T.Word n m x}

/-- Cup words (cups composed on the left). -/
inductive CupW : ∀ n m : ℕ, T.Hom n m → Prop
  | id (n : ℕ) : CupW n n (T.id n)
  | cup {n m : ℕ} (i : ℕ) (hi : i ≤ m) {x : T.Hom n m} : CupW n m x → CupW n (m + 2) (T.comp (T.cup m i) x)

/-- Cap words (caps composed on the RIGHT: the head of the word is applied first). -/
inductive CapW : ∀ n m : ℕ, T.Hom n m → Prop
  | id (n : ℕ) : CapW n n (T.id n)
  | cap {m k : ℕ} (i : ℕ) (hi : i ≤ m) {x : T.Hom m k} : CapW m k x → CapW (m + 2) k (T.comp x (T.cap m i))

/-- Normal words `U ∘ D`: all caps first, then all cups; the middle object is existential (no casts). -/
def NF (n m : ℕ) : Set (T.Hom n m) :=
  {x | ∃ (l : ℕ) (U : T.Hom l m) (D : T.Hom n l), T.CupW l m U ∧ T.CapW n l D ∧ x = T.comp U D}

def NFs (n m : ℕ) : Submodule K (T.Hom n m) := Submodule.span K (T.NF n m)

/-- A cap, as a generator predicate: lets the cup word keep a free target in the sliding induction. -/
inductive IsCapG : ∀ M m : ℕ, T.Hom M m → Prop
  | mk (m j : ℕ) (hj : j ≤ m) : IsCapG (m + 2) m (T.cap m j)

/-! ### Closure of words -/

theorem Word.comp' {m k : ℕ} {x : T.Hom m k} (hx : T.Word m k x) :
    ∀ {n : ℕ} {y : T.Hom n m}, T.Word n m y → T.Word n k (T.comp x y) := by
  induction hx with
  | id => intro n y hy; rw [T.id_comp]; exact hy
  | cup i hi _ ih => intro n y hy; rw [T.comp_assoc]; exact Word.cup i hi (ih hy)
  | cap i hi _ ih => intro n y hy; rw [T.comp_assoc]; exact Word.cap i hi (ih hy)

theorem Word.wr' {n m : ℕ} {x : T.Hom n m} (hx : T.Word n m x) : T.Word (n + 1) (m + 1) (T.wr x) := by
  induction hx with
  | id => rw [T.wr_id]; exact Word.id _
  | cup i hi _ ih => rw [T.wr_comp, T.wr_cup _ i hi]; exact Word.cup i (by omega) ih
  | cap i hi _ ih => rw [T.wr_comp, T.wr_cap _ i hi]; exact Word.cap i (by omega) ih

theorem gen_comp {n m k : ℕ} {x : T.Hom m k} {y : T.Hom n m} (hx : x ∈ T.Gen m k) (hy : y ∈ T.Gen n m) :
    T.comp x y ∈ T.Gen n k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (Word.comp' T hx hy)
    | zero => rw [T.comp_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [T.comp_add_right]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [T.comp_smul_right]; exact Submodule.smul_mem _ c hy
  | zero => rw [T.zero_comp]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [T.comp_add_left]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [T.comp_smul_left]; exact Submodule.smul_mem _ c hx

theorem gen_wr {n m : ℕ} {x : T.Hom n m} (hx : x ∈ T.Gen n m) : T.wr x ∈ T.Gen (n + 1) (m + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Word.wr' T hx)
  | zero => rw [T.wr_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [T.wr_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [T.wr_smul]; exact Submodule.smul_mem _ c hx

theorem id_mem_gen (n : ℕ) : T.id n ∈ T.Gen n n := Submodule.subset_span (Word.id n)

theorem cup_mem_gen (n i : ℕ) (hi : i ≤ n) : T.cup n i ∈ T.Gen n (n + 2) := by
  have := Word.cup (T := T) i hi (Word.id n); rw [T.comp_id] at this; exact Submodule.subset_span this

theorem cap_mem_gen (n i : ℕ) (hi : i ≤ n) : T.cap n i ∈ T.Gen (n + 2) n := by
  have := Word.cap (T := T) i hi (Word.id (n + 2)); rw [T.comp_id] at this; exact Submodule.subset_span this

/-! ### Normal words -/

theorem CapW.comp' {m k : ℕ} {D : T.Hom m k} (hD : T.CapW m k D) :
    ∀ {j : ℕ} {D' : T.Hom k j}, T.CapW k j D' → T.CapW m j (T.comp D' D) := by
  induction hD with
  | id => intro j D' h; rw [T.comp_id]; exact h
  | cap i hi _ ih => intro j D' h; rw [← T.comp_assoc]; exact CapW.cap i hi (ih h)

theorem cupW_mem {n m : ℕ} {U : T.Hom n m} (hU : T.CupW n m U) : U ∈ T.NFs n m :=
  Submodule.subset_span ⟨n, U, T.id n, hU, CapW.id n, (T.comp_id U).symm⟩

theorem cup_NFs {n m : ℕ} (i : ℕ) (hi : i ≤ m) {x : T.Hom n m} (hx : x ∈ T.NFs n m) :
    T.comp (T.cup m i) x ∈ T.NFs n (m + 2) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, U, D, hU, hD, rfl⟩ := hx
    exact Submodule.subset_span ⟨l, _, D, CupW.cup i hi hU, hD, (T.comp_assoc _ _ _).symm⟩
  | zero => rw [T.comp_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [T.comp_add_right]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [T.comp_smul_right]; exact Submodule.smul_mem _ c hx

theorem NFs_capW {n k m : ℕ} {D : T.Hom n k} (hD : T.CapW n k D) {x : T.Hom k m} (hx : x ∈ T.NFs k m) :
    T.comp x D ∈ T.NFs n m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, U, D', hU, hD', rfl⟩ := hx
    exact Submodule.subset_span ⟨l, U, _, hU, CapW.comp' T hD hD', T.comp_assoc _ _ _⟩
  | zero => rw [T.zero_comp]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [T.comp_add_left]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [T.comp_smul_left]; exact Submodule.smul_mem _ c hx

/-! ### The zigzags with a free strand count -/

theorem zig' (N i : ℕ) (h : i + 1 ≤ N) : T.comp (T.cap N i) (T.cup N (i + 1)) = T.id N := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  exact T.zig N' i (by omega)

theorem zag' (N i : ℕ) (h : i + 1 ≤ N) : T.comp (T.cap N (i + 1)) (T.cup N i) = T.id N := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  exact T.zag N' i (by omega)

/-! ### THE STEP: a cap slides through a cup word -/

theorem slide {n M : ℕ} {U : T.Hom n M} (hU : T.CupW n M U) :
    ∀ {m : ℕ} {g : T.Hom M m}, T.IsCapG M m g → T.comp g U ∈ T.NFs n m := by
  induction hU with
  | id =>
    intro m g hg
    rw [T.comp_id]
    cases hg with
    | mk m j hj =>
      refine Submodule.subset_span ⟨m, T.id m, T.cap m j, CupW.id m, ?_, (T.id_comp _).symm⟩
      have := CapW.cap (T := T) j hj (CapW.id m); rwa [T.id_comp] at this
  | @cup M₀ i hi U₀ hU₀ ih =>
    intro m g hg
    cases hg with
    | mk _ j hj =>
      rw [← T.comp_assoc]
      obtain h | h | h | h | h : j = i ∨ j = i + 1 ∨ i = j + 1 ∨ i + 2 ≤ j ∨ j + 2 ≤ i := by omega
      · subst h
        rw [T.loop _ j hj, T.comp_smul_left, T.id_comp]
        exact Submodule.smul_mem _ _ (T.cupW_mem hU₀)
      · subst h
        rw [T.zag' _ i hj, T.id_comp]; exact T.cupW_mem hU₀
      · subst h
        rw [T.zig' _ j hi, T.id_comp]; exact T.cupW_mem hU₀
      · obtain ⟨k, rfl⟩ : ∃ k, j = i + 2 + k := ⟨j - (i + 2), by omega⟩
        obtain ⟨M', rfl⟩ : ∃ M', M₀ = M' + 2 := ⟨M₀ - 2, by omega⟩
        rw [T.cap_cup M' i k (by omega), T.comp_assoc]
        exact T.cup_NFs i (by omega) (ih (IsCapG.mk M' (i + k) (by omega)))
      · obtain ⟨k, rfl⟩ : ∃ k, i = j + 2 + k := ⟨i - (j + 2), by omega⟩
        obtain ⟨M', rfl⟩ : ∃ M', M₀ = M' + 2 := ⟨M₀ - 2, by omega⟩
        rw [T.cup_cap M' j k (by omega), T.comp_assoc]
        exact T.cup_NFs (j + k) (by omega) (ih (IsCapG.mk M' j (by omega)))

theorem cap_NFs {n m : ℕ} (i : ℕ) (hi : i ≤ m) {x : T.Hom n (m + 2)} (hx : x ∈ T.NFs n (m + 2)) :
    T.comp (T.cap m i) x ∈ T.NFs n m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, U, D, hU, hD, rfl⟩ := hx
    rw [← T.comp_assoc]
    exact T.NFs_capW hD (T.slide hU (IsCapG.mk m i hi))
  | zero => rw [T.comp_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [T.comp_add_right]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [T.comp_smul_right]; exact Submodule.smul_mem _ c hx

/-- **The normal form**: every generated morphism is a combination of `cups ∘ caps`. -/
theorem gen_le_NFs (n m : ℕ) : T.Gen n m ≤ T.NFs n m := by
  refine Submodule.span_le.2 fun x hx => ?_
  induction hx with
  | id => exact T.cupW_mem (CupW.id _)
  | cup i hi _ ih => exact T.cup_NFs i hi ih
  | cap i hi _ ih => exact T.cap_NFs i hi ih


/-! ## Everything layer 2 builds is generated -/

theorem e_mem_gen (n i : ℕ) : T.e n i ∈ T.Gen n n := by
  match n with
  | 0 => exact Submodule.zero_mem _
  | 1 => exact Submodule.zero_mem _
  | n + 2 =>
    simp only [e]
    split_ifs with h
    · exact T.gen_comp (T.cup_mem_gen n (i - 1) (by omega)) (T.cap_mem_gen n (i - 1) (by omega))
    · exact Submodule.zero_mem _

theorem word_mem_gen (n : ℕ) (l : List ℕ) : JW.word (T.tl n) l ∈ T.Gen n n := by
  induction l with
  | nil => rw [JW.word_nil]; exact T.id_mem_gen n
  | cons i l ih => rw [JW.word_cons, tl_e, T.mul_def]; exact T.gen_comp (T.e_mem_gen n i) ih

theorem A_le_gen (n : ℕ) : JW.A (T.tl n) n ≤ T.Gen n n :=
  Submodule.span_le.2 fun _ ⟨l, _, hx⟩ => hx ▸ T.word_mem_gen n l

theorem cupsN_mem_gen (n p : ℕ) : ∀ m, T.cupsN n p m ∈ T.Gen (n + p) (n + p + 2 * m)
  | 0 => T.id_mem_gen _
  | m + 1 => T.gen_comp (T.cup_mem_gen _ _ (by omega)) (cupsN_mem_gen n p m)

theorem V_mem_gen (m n p : ℕ) : T.V m n p ∈ T.Gen (n + p) (n + p + 2 * m) :=
  T.gen_comp (T.A_le_gen _ (T.ff_mem_A _ _ _ (by omega)))
    (T.gen_comp (T.cupsN_mem_gen n p m) (T.A_le_gen _ (T.f_mem_A _ _ le_rfl)))

theorem capsN_mem_gen (n p : ℕ) : ∀ m, T.capsN n p m ∈ T.Gen (n + p + 2 * m) (n + p)
  | 0 => T.id_mem_gen _
  | m + 1 => T.gen_comp (capsN_mem_gen n p m) (T.cap_mem_gen (n + p + 2 * m) (p + m) (by omega))

theorem Vs_mem_gen (m n p : ℕ) : T.Vs m n p ∈ T.Gen (n + p + 2 * m) (n + p) :=
  T.gen_comp (T.A_le_gen _ (T.f_mem_A _ _ le_rfl))
    (T.gen_comp (T.capsN_mem_gen n p m) (T.A_le_gen _ (T.ff_mem_A _ _ _ (by omega))))

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.gen_comp
#print axioms JonesRec.TLC.TLCat.gen_wr
#print axioms JonesRec.TLC.TLCat.slide
#print axioms JonesRec.TLC.TLCat.gen_le_NFs
#print axioms JonesRec.TLC.TLCat.A_le_gen
#print axioms JonesRec.TLC.TLCat.V_mem_gen
#print axioms JonesRec.TLC.TLCat.Vs_mem_gen
