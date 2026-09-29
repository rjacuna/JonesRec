import JonesRec.TL.Complete.Ev
import JonesRec.TL.Fun
import JonesRec.TL.Schur

/-!
# Completeness, part 2: `matchCat δ` is the initial Temperley–Lieb category with loop value `δ`

For every `TLCat` `T` with `T.δ = δ` there is exactly one TL-functor `matchCat δ → T` (`matchCat_initial`), and
there is none when `T.δ ≠ δ` (`nonempty_fun_iff`, since a TL-functor forces equal loop values, `TLFun.δ_eq`).

* **Existence** (`lift`). A diagram `d` goes to the value of any loop-free derivation of it (`evD`; all agree,
  `Ev.unique`), extended linearly. Composition is kept because stacking two evaluated diagrams gives
  `δ ^ nloops` times an evaluated diagram (`Ev.stack`), which is `matchCat`'s own stacking rule
  (`compD_single`); identity, cups and caps are one-step derivations; `wr` is `Ev.wr`.
* **Uniqueness** (`lift_unique`). The generators span `matchCat δ` (`gen_eq_top`), and two TL-functors agree on
  generated morphisms (`TLFun.eq_of_gen`). `funUnique` packages both halves as `Unique`.
* **The closure is determined, not data.** `Hom 0 0` of `matchCat δ` is `K • id 0` (`matchCat_hom00`), so every
  TL-functor out of it keeps `tr` (`map_tr`, from `TLFun.map_tr_of_hom00`). Independently of any model,
  `trace_eq_on_gen`: on generated morphisms, a family of linear functionals that is cyclic, multiplies by `δ` under
  `wr` and takes `id 0` to `1` is `tr`. Its proof (strong induction on `n` through the normal form `U ∘ D` of
  `gen_le_NFs`, cycled to `D ∘ U` on fewer strands) never uses `tr_wr_e`, which is therefore redundant on
  generated morphisms.

The functor is onto the generated part of `T` (`TLFun.surjective` when `T` is generated); it is not injective in
general, and faithfulness is a property of the model, not of the presentation.

**Sources.** From this project: `TLFun`, `TLFun.eq_of_gen`, `TLFun.δ_eq`, `TLFun.map_tr_of_hom00` (`TL/Fun.lean`);
`Gen`, `CupW`, `CapW`, `gen_le_NFs` (`TL/Words.lean`); `CupW.le`, `CupW.eq_id`, `CapW.eq_id` (`TL/Schur.lean`);
`matchCat`, `NCDiag`, `gen_eq_top` (`TL/Match.lean`); `compD`, `cupD`, `capD`, `wrD`, `did` (`Match/DiagCat.lean`);
`Ev` and its lemmas (`TL/Complete/Ev.lean`).
-/

namespace JonesRec.TLC

universe u

/-! ### The closure on generated morphisms -/

namespace TLCat
variable {K : Type*} [Field K] {S : TLCat.{u} K}

theorem CupW.mem_gen {n m : ℕ} {U : S.Hom n m} (h : S.CupW n m U) : U ∈ S.Gen n m := by
  induction h with
  | id => exact S.id_mem_gen _
  | cup i hi _ ih => exact S.gen_comp (S.cup_mem_gen _ i hi) ih

theorem CapW.mem_gen {n m : ℕ} {D : S.Hom n m} (h : S.CapW n m D) : D ∈ S.Gen n m := by
  induction h with
  | id => exact S.id_mem_gen _
  | cap i hi _ ih => exact S.gen_comp ih (S.cap_mem_gen _ i hi)

/-- **The closure is determined on generated morphisms**: a family of linear functionals `τ n` on `S.Hom n n` that
is cyclic, satisfies `τ (wr x) = δ τ x` and `τ 0 (id 0) = 1` agrees with `S.tr` on `S.Gen n n`. By strong induction
on `n`: a normal word `U ∘ D` through `l` strands cycles to `D ∘ U` on `l` strands, which is generated; when
`l = n` both words are the identity. `tr_wr_e` is not used. -/
theorem trace_eq_on_gen (τ : ∀ n, S.Hom n n →ₗ[K] K)
    (hcyc : ∀ {n m : ℕ} (x : S.Hom m n) (y : S.Hom n m), τ n (S.comp x y) = τ m (S.comp y x))
    (hwr : ∀ n (x : S.Hom n n), τ (n + 1) (S.wr x) = S.δ * τ n x) (h0 : τ 0 (S.id 0) = 1) :
    ∀ n, ∀ x ∈ S.Gen n n, τ n x = S.tr n x := by
  have hid : ∀ n, τ n (S.id n) = S.tr n (S.id n) := by
    intro n
    induction n with
    | zero => rw [h0, S.tr_zero]
    | succ n ih => rw [← S.wr_id, hwr, S.tr_wr, ih]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro x hx
  have hx' := S.gen_le_NFs n n hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, U, D, hU, hD, rfl⟩ := hx
    rw [hcyc, S.tr_comp]
    rcases lt_or_eq_of_le (CupW.le S hU) with hl | rfl
    · exact IH l hl _ (S.gen_comp hD.mem_gen hU.mem_gen)
    · rw [CupW.eq_id S hU, CapW.eq_id S hD, S.id_comp]; exact hid l
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

end TLCat

namespace Match
variable {K : Type*} [Field K]

/-! ### Existence -/

section lift
variable (T : TLCat.{u} K)

/-- The value in `T` of a diagram: that of any loop-free derivation (all agree, `Ev.unique`). -/
noncomputable def evD {n m : ℕ} (d : NCDiag n m) : T.Hom n m := Classical.choose (ev_exists T d.2)

theorem evD_spec {n m : ℕ} (d : NCDiag n m) : Ev T n m d.1 (evD T d) := Classical.choose_spec (ev_exists T d.2)

theorem evD_eq {n m : ℕ} (d : NCDiag n m) {x : T.Hom n m} (h : Ev T n m d.1 x) : evD T d = x :=
  (evD_spec T d).unique h

/-- The linear extension of `evD`. -/
noncomputable def liftF (n m : ℕ) : (NCDiag n m →₀ K) →ₗ[K] T.Hom n m :=
  Finsupp.linearCombination K (evD T (n := n) (m := m))

theorem liftF_single {n m : ℕ} (d : NCDiag n m) (c : K) :
    liftF T n m (Finsupp.single d c) = c • evD T d :=
  Finsupp.linearCombination_single K c d

variable {T} {δ : K}

theorem liftF_comp (hT : T.δ = δ) {n m k : ℕ} (x : NCDiag m k →₀ K) (y : NCDiag n m →₀ K) :
    liftF T n k (compD admissible_nc δ x y) = T.comp (liftF T m k x) (liftF T n m y) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, TLCat.zero_comp]
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, T.comp_add_left]
  | single d c =>
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, TLCat.comp_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, T.comp_add_right]
    | single e c' =>
      obtain ⟨z, hz, ez⟩ := (evD_spec T d).stack (evD_spec T e)
      rw [compD_single, liftF_single, liftF_single, liftF_single, T.comp_smul_left, T.comp_smul_right, ez,
        smul_smul, smul_smul, evD_eq T (dcomp admissible_nc d e) hz, hT]

theorem liftF_id (n : ℕ) : liftF T n n (Finsupp.single (did admissible_nc n) 1) = T.id n := by
  rw [liftF_single, one_smul]; exact evD_eq T _ (Ev.id n)

theorem liftF_cup (n i : ℕ) (hi : i ≤ n) : liftF T n (n + 2) (cupD admissible_nc n i) = T.cup n i := by
  rw [cupD_of_le admissible_nc n i hi, liftF_single, one_smul]
  have h := Ev.cup (T := T) i hi (Ev.id n)
  rw [comp_idP, T.comp_id] at h
  exact evD_eq T _ h

theorem liftF_cap (n i : ℕ) (hi : i ≤ n) : liftF T (n + 2) n (capD admissible_nc n i) = T.cap n i := by
  rw [capD_of_le admissible_nc n i hi, liftF_single, one_smul]
  have h := Ev.capB (T := T) i hi (Ev.id n)
  rw [idP_comp, T.id_comp] at h
  exact evD_eq T _ h

theorem liftF_wr {n m : ℕ} (x : NCDiag n m →₀ K) :
    liftF T (n + 1) (m + 1) (wrD admissible_nc x) = T.wr (liftF T n m x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, T.wr_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, T.wr_add]
  | single d c =>
    rw [wrD_single, liftF_single, liftF_single, T.wr_smul]
    congr 1
    exact evD_eq T _ (evD_spec T d).wr

/-- **Existence**: the TL-functor out of the matchings model into any `TLCat` with the same loop value. A diagram
goes to the value of any of its loop-free derivations. -/
noncomputable def lift (hT : T.δ = δ) : TLFun (matchCat δ) T where
  F := liftF T
  map_comp x y := liftF_comp hT x y
  map_id n := liftF_id n
  map_cup n i hi := liftF_cup n i hi
  map_cap n i hi := liftF_cap n i hi
  map_wr x := liftF_wr x

/-- The image of a basis diagram is the value of any loop-free derivation of it. -/
theorem lift_single (hT : T.δ = δ) {n m : ℕ} (d : NCDiag n m) {x : T.Hom n m} (hx : Ev T n m d.1 x) :
    (lift hT).F n m (Finsupp.single d 1) = x := by
  show liftF T n m (Finsupp.single d 1) = x
  rw [liftF_single, one_smul]; exact evD_eq T d hx

end lift

/-! ### Uniqueness and initiality -/

section initial
variable {T : TLCat.{u} K} {δ : K}

/-- **Uniqueness**: every TL-functor out of `matchCat δ` is `lift`. -/
theorem lift_unique (hT : T.δ = δ) (Φ : TLFun (matchCat δ) T) : Φ = lift hT :=
  TLFun.eq_of_gen (gen_eq_top δ) Φ (lift hT)

/-- The TL-functors `matchCat δ → T`, for `T.δ = δ`, form a one-point type. -/
@[reducible] noncomputable def funUnique (hT : T.δ = δ) : Unique (TLFun (matchCat δ) T) where
  default := lift hT
  uniq Φ := lift_unique hT Φ

variable (δ) (T) in
/-- **Completeness (initiality)**: for every `TLCat` with loop value `δ` there is exactly one TL-functor out of
`matchCat δ`. -/
theorem matchCat_initial (hT : T.δ = δ) : ∃! _Φ : TLFun (matchCat δ) T, True :=
  ⟨lift hT, trivial, fun Ψ _ => lift_unique hT Ψ⟩

variable (δ) (T) in
/-- Initiality, sharp form: a TL-functor `matchCat δ → T` exists iff `T.δ = δ` (and it is then unique). -/
theorem nonempty_fun_iff : Nonempty (TLFun (matchCat δ) T) ↔ T.δ = δ :=
  ⟨fun ⟨Φ⟩ => (TLFun.δ_eq Φ).symm, fun h => ⟨lift h⟩⟩

end initial

/-! ### The closure is preserved -/

theorem ncdiag00_eq (d : NCDiag 0 0) : d = did admissible_nc 0 := by
  apply Subtype.ext
  ext u v
  rcases u with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (Nat.not_lt_zero _)

/-- `Hom 0 0` of `matchCat δ` is `K • id 0`: the only diagram with no boundary point is the empty one. -/
theorem matchCat_hom00 (δ : K) (x : (matchCat δ).Hom 0 0) :
    x = (matchCat δ).tr 0 x • (matchCat δ).id 0 := by
  let y : NCDiag 0 0 →₀ K := x
  have hx : x = y (did admissible_nc 0) • (matchCat δ).id 0 := by
    show y = y (did admissible_nc 0) • Finsupp.single (did admissible_nc 0) (1 : K)
    ext d
    rw [ncdiag00_eq d]
    simp
  have htr : (matchCat δ).tr 0 x = y (did admissible_nc 0) := by
    conv_lhs => rw [hx]
    rw [map_smul, (matchCat δ).tr_zero, smul_eq_mul, mul_one]
  rw [htr]; exact hx

/-- **A TL-functor out of `matchCat δ` keeps the closure**: `tr` is determined, it is not part of the functor
data. -/
theorem map_tr {δ : K} {T : TLCat.{u} K} (Φ : TLFun (matchCat δ) T) {n : ℕ} (x : (matchCat δ).Hom n n) :
    T.tr n (Φ.F n n x) = (matchCat δ).tr n x :=
  Φ.map_tr_of_hom00 (matchCat_hom00 δ) x

end Match

end JonesRec.TLC
