import JonesRec.TL.KLJonesM
import JonesRec.TL.Words
import JonesRec.TL.TetLemma2s
import JonesRec.TL.Dagger

/-!
# Strict functors and strict isomorphisms of Temperley–Lieb categories

A **TL-functor** `Φ : TLFun T T'` is the identity on objects and a family of linear maps
`Φ.F n m : T.Hom n m →ₗ[K] T'.Hom n m` keeping composition, identities, the positional cups and caps (in the range
`i ≤ n` that `Cat.lean` constrains) and `wr`.  The closure `tr` is not part of the data, and neither is the loop
value: the loop value is always forced, and the closure is kept whenever `Hom 0 0` is `K • id 0`, as it is out of
`matchCat`.

* **The loop value** (`δ_eq`): a TL-functor exists only between categories with the same `δ`.  Apply `Φ` to
  `cap ∘ cup = δ • id 0` and close with `tr_zero`.
* **The closure** (`map_tr_of_hom00`): when every `x : T.Hom 0 0` is `T.tr 0 x • T.id 0`, `Φ` keeps `tr`.  By
  `tr_wr_e` and `tr_comp`, the closure on `n + 1` strands is the closure on `n` strands of the last strand closed by
  a cap and a cup, which `Φ` keeps; at `0` strands use the hypothesis and `tr_zero`.
* **Generated morphisms.**  Two TL-functors agree on positional words (`eq_on_word`), hence everywhere when `T` is
  generated (`eq_of_gen`); every word of `T'` is in the range of `Φ` (`word_mem_range`), hence `Φ` is onto when `T'`
  is generated (`surjective`).
* **Constructions.**  `TLFun.id`, `TLFun.comp`, the opposite `TLFun.op : TLFun T.opCat T'.opCat`, and a dagger as a
  TL-functor `Dagger.toFun : TLFun T T.opCat`; extensionality `TLFun.ext`.
* **The `m`-strand invariant.**  `Φ` keeps the letters and the cabled braid (`map_e`, `map_X`, `map_sOver`,
  `map_Xab`, `map_crossM`, `map_cableM`), the shifted Jones–Wenzl idempotents (`map_JWf`, `map_fsh`) and the
  projector `PoutM` (`map_PoutM`); so a closure-preserving `Φ` keeps `klJonesM` (`klJonesM_eq`), with no genericity
  hypothesis.
* **Strict isomorphisms** (`TLIso`): a TL-functor with an inverse TL-functor.  `TLIso.homEquiv` is the linear
  equivalence on each `Hom`; `TLIso.ofBijective` builds one from a TL-functor bijective on every `Hom` (the inverse
  keeps the structure by injectivity of `Φ`); `TLIso.ext`: an isomorphism is determined by its forward functor.

**Sources.**  Mathlib supplies `LinearMap`, `LinearEquiv.ofBijective` and `Submodule.span_induction`.  From this
project: `TLCat` (`TL/Cat.lean`), `Word`, `Gen` (`TL/Words.lean`), `opCat` (`TL/TetLemma2s.lean`), `Dagger`
(`TL/Dagger.lean`), `X`, `sOver`, `Xab` (`TL/Crossing.lean`, `TL/Braid.lean`), `crossM`, `cableM`, `PcM`, `PoutM`,
`klJonesM` (`TL/KLJonesM.lean`).
-/

namespace JonesRec.TLC
universe u v w

/-! ### Strict functors -/

/-- A strict functor of Temperley–Lieb categories: linear on each `Hom`, and it keeps composition, identities,
the positional cups and caps and `wr`.  The loop values are then equal (`TLFun.δ_eq`). -/
structure TLFun {K : Type*} [Field K] (T : TLCat.{u} K) (T' : TLCat.{v} K) where
  F : ∀ n m, T.Hom n m →ₗ[K] T'.Hom n m
  map_comp : ∀ {n m k : ℕ} (x : T.Hom m k) (y : T.Hom n m), F n k (T.comp x y) = T'.comp (F m k x) (F n m y)
  map_id : ∀ n, F n n (T.id n) = T'.id n
  map_cup : ∀ n i, i ≤ n → F n (n + 2) (T.cup n i) = T'.cup n i
  map_cap : ∀ n i, i ≤ n → F (n + 2) n (T.cap n i) = T'.cap n i
  map_wr : ∀ {n m : ℕ} (x : T.Hom n m), F (n + 1) (m + 1) (T.wr x) = T'.wr (F n m x)

namespace TLFun
variable {K : Type*} [Field K] {T : TLCat.{u} K} {T' : TLCat.{v} K} (Φ : TLFun T T')

theorem map_mul {n : ℕ} (x y : T.End n) : Φ.F n n (x * y) = Φ.F n n x * Φ.F n n y := Φ.map_comp x y

theorem map_one (n : ℕ) : Φ.F n n (1 : T.End n) = 1 := Φ.map_id n

theorem map_e : ∀ n i, Φ.F n n (T.e n i) = T'.e n i
  | 0, _ => map_zero _
  | 1, _ => map_zero _
  | n + 2, i => by
    show Φ.F _ _ (if 1 ≤ i ∧ i ≤ n + 1 then T.comp (T.cup n (i - 1)) (T.cap n (i - 1)) else 0) =
      (if 1 ≤ i ∧ i ≤ n + 1 then T'.comp (T'.cup n (i - 1)) (T'.cap n (i - 1)) else 0)
    split_ifs with h
    · rw [Φ.map_comp, Φ.map_cup _ _ (by omega), Φ.map_cap _ _ (by omega)]
    · exact map_zero _

theorem map_X (B : K) (n i : ℕ) : Φ.F n n (T.X B n i) = T'.X B n i := by
  rw [TLCat.X, TLCat.X, map_add, map_smul, map_smul, Φ.map_one, Φ.map_e]

theorem map_sOver (B : K) (n k : ℕ) : ∀ b, Φ.F n n (T.sOver B n k b) = T'.sOver B n k b
  | 0 => Φ.map_one n
  | b + 1 => by rw [TLCat.sOver, TLCat.sOver, Φ.map_mul, Φ.map_X, map_sOver B n k b]

theorem map_Xab (B : K) (n k b : ℕ) : ∀ a, Φ.F n n (T.Xab B n k a b) = T'.Xab B n k a b
  | 0 => Φ.map_one n
  | a + 1 => by rw [TLCat.Xab_succ, TLCat.Xab_succ, Φ.map_mul, map_Xab B n k b a, Φ.map_sOver]

theorem map_crossM (A : K) (n k : ℕ) (l : ℤ) : Φ.F _ _ (T.crossM A n k l) = T'.crossM A n k l := by
  unfold TLCat.crossM; exact Φ.map_Xab _ _ _ _ _

theorem map_cableM (A : K) (n k : ℕ) : ∀ w, Φ.F _ _ (T.cableM A n k w) = T'.cableM A n k w
  | [] => Φ.map_one _
  | l :: w => by rw [TLCat.cableM, TLCat.cableM, Φ.map_mul, map_cableM A n k w, Φ.map_crossM]

/-! ### Extensionality, identity, composition, opposite -/

@[ext]
theorem ext {Φ Ψ : TLFun T T'} (h : ∀ n m x, Φ.F n m x = Ψ.F n m x) : Φ = Ψ := by
  obtain ⟨F, _, _, _, _, _⟩ := Φ
  obtain ⟨G, _, _, _, _, _⟩ := Ψ
  have : F = G := by
    funext n m; exact LinearMap.ext (h n m)
  subst this; rfl

/-- The identity TL-functor. -/
protected def id (T : TLCat.{u} K) : TLFun T T where
  F _ _ := LinearMap.id
  map_comp _ _ := rfl
  map_id _ := rfl
  map_cup _ _ _ := rfl
  map_cap _ _ _ := rfl
  map_wr _ := rfl

@[simp] theorem id_F (T : TLCat.{u} K) (n m : ℕ) (x : T.Hom n m) : (TLFun.id T).F n m x = x := rfl

/-- Composition of TL-functors. -/
protected def comp {T'' : TLCat.{w} K} (Ψ : TLFun T' T'') (Φ : TLFun T T') : TLFun T T'' where
  F n m := (Ψ.F n m).comp (Φ.F n m)
  map_comp x y := by simp [Φ.map_comp, Ψ.map_comp]
  map_id n := by simp [Φ.map_id, Ψ.map_id]
  map_cup n i h := by simp [Φ.map_cup n i h, Ψ.map_cup n i h]
  map_cap n i h := by simp [Φ.map_cap n i h, Ψ.map_cap n i h]
  map_wr x := by simp [Φ.map_wr, Ψ.map_wr]

@[simp] theorem comp_F {T'' : TLCat.{w} K} (Ψ : TLFun T' T'') (n m : ℕ) (x : T.Hom n m) :
    (Ψ.comp Φ).F n m x = Ψ.F n m (Φ.F n m x) := rfl

/-- The opposite of a TL-functor. -/
def op : TLFun T.opCat T'.opCat where
  F n m := Φ.F m n
  map_comp x y := Φ.map_comp y x
  map_id n := Φ.map_id n
  map_cup n i h := Φ.map_cap n i h
  map_cap n i h := Φ.map_cup n i h
  map_wr x := Φ.map_wr x

/-! ### The loop value and the closure are forced -/

/-- **A TL-functor forces equal loop values**: apply it to `cap ∘ cup = δ • id 0` and close with `tr_zero`. -/
theorem δ_eq (Φ : TLFun T T') : T.δ = T'.δ := by
  have h := congrArg (Φ.F 0 0) (T.loop 0 0 le_rfl)
  rw [Φ.map_comp, Φ.map_cap 0 0 le_rfl, Φ.map_cup 0 0 le_rfl, T'.loop 0 0 le_rfl, map_smul, Φ.map_id] at h
  have := congrArg (T'.tr 0) h
  rw [map_smul, map_smul, T'.tr_zero] at this
  simpa using this.symm

omit Φ in
/-- Closing the last strand by a cap and a cup on the right keeps the closure (`tr_wr_e`, `tr_comp`). -/
private theorem tr_succ_eq {S : TLCat.{w} K} (n : ℕ) (Z : S.Hom (n + 1) (n + 1)) :
    S.tr (n + 1) Z = S.tr n (S.comp (S.comp (S.cap n n) (S.wr Z)) (S.cup n n)) := by
  rw [← S.tr_wr_e n Z, ← S.comp_assoc, S.tr_comp, S.comp_assoc]

/-- **The closure is preserved** when every `x : T.Hom 0 0` is `T.tr 0 x • T.id 0`: on `n + 1` strands the closure
is the closure on `n` strands of the last strand closed by a cap and a cup (`tr_wr_e`, `tr_comp`). -/
theorem map_tr_of_hom00 (h0 : ∀ x : T.Hom 0 0, x = T.tr 0 x • T.id 0) :
    ∀ {n : ℕ} (x : T.Hom n n), T'.tr n (Φ.F n n x) = T.tr n x
  | 0, x => by
    conv_lhs => rw [h0 x]
    rw [map_smul, Φ.map_id, map_smul, T'.tr_zero, smul_eq_mul, mul_one]
  | n + 1, x => by
    rw [tr_succ_eq, tr_succ_eq, ← map_tr_of_hom00 h0, Φ.map_comp, Φ.map_comp, Φ.map_cap _ _ le_rfl,
      Φ.map_cup _ _ le_rfl, Φ.map_wr]

/-! ### Generated morphisms -/

/-- Two TL-functors agree on positional words. -/
theorem eq_on_word (Φ Ψ : TLFun T T') {n m : ℕ} {x : T.Hom n m} (hx : T.Word n m x) : Φ.F n m x = Ψ.F n m x := by
  induction hx with
  | id => rw [Φ.map_id, Ψ.map_id]
  | cup i hi _ ih => rw [Φ.map_comp, Ψ.map_comp, Φ.map_cup _ _ hi, Ψ.map_cup _ _ hi, ih]
  | cap i hi _ ih => rw [Φ.map_comp, Ψ.map_comp, Φ.map_cap _ _ hi, Ψ.map_cap _ _ hi, ih]

/-- Two TL-functors agree on generated morphisms. -/
theorem eq_on_gen (Φ Ψ : TLFun T T') {n m : ℕ} {x : T.Hom n m} (hx : x ∈ T.Gen n m) :
    Φ.F n m x = Ψ.F n m x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact eq_on_word Φ Ψ hx
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- **Uniqueness on a generated category**: there is at most one TL-functor out of it. -/
theorem eq_of_gen (hT : ∀ n m, T.Gen n m = ⊤) (Φ Ψ : TLFun T T') : Φ = Ψ :=
  TLFun.ext fun n m x => eq_on_gen Φ Ψ (by rw [hT]; trivial)

/-- Every positional word of the target is the image of the same word of the source. -/
theorem word_mem_range {n m : ℕ} {y : T'.Hom n m} (hy : T'.Word n m y) : y ∈ LinearMap.range (Φ.F n m) := by
  induction hy with
  | id => exact ⟨T.id _, Φ.map_id _⟩
  | cup i hi _ ih =>
    obtain ⟨x, rfl⟩ := ih
    exact ⟨T.comp (T.cup _ i) x, by rw [Φ.map_comp, Φ.map_cup _ _ hi]⟩
  | cap i hi _ ih =>
    obtain ⟨x, rfl⟩ := ih
    exact ⟨T.comp (T.cap _ i) x, by rw [Φ.map_comp, Φ.map_cap _ _ hi]⟩

/-- The generated morphisms of the target are in the range. -/
theorem gen_le_range (n m : ℕ) : T'.Gen n m ≤ LinearMap.range (Φ.F n m) :=
  Submodule.span_le.2 fun _ hy => Φ.word_mem_range hy

/-- **Onto a generated category**, every TL-functor is surjective on every `Hom`. -/
theorem surjective (hgen : ∀ n m, T'.Gen n m = ⊤) (n m : ℕ) : Function.Surjective (Φ.F n m) := by
  intro y
  have hy : y ∈ LinearMap.range (Φ.F n m) := Φ.gen_le_range n m (by rw [hgen]; trivial)
  exact hy

/-! ### The `m`-strand invariant -/

theorem map_JWf {n : ℕ} (S : JW.TL K (T.End n)) (S' : JW.TL K (T'.End n)) (hδ : S.δ = S'.δ)
    (he : ∀ i, Φ.F n n (S.e i) = S'.e i) : ∀ m, Φ.F n n (JW.f S m) = JW.f S' m
  | 0 => Φ.map_one n
  | 1 => Φ.map_one n
  | m + 2 => by
    rw [JW.f_add_two, JW.f_add_two, map_sub, map_smul, Φ.map_mul, Φ.map_mul, he, map_JWf S S' hδ he (m + 1), hδ]

theorem map_fsh (n k m : ℕ) : Φ.F n n (T.fsh n k m) = T'.fsh n k m :=
  Φ.map_JWf _ _ Φ.δ_eq (fun i => Φ.map_e n (k + i)) m

theorem map_PoutM (n k : ℕ) : Φ.F _ _ (T.PoutM n k) = T'.PoutM n k := by
  unfold TLCat.PoutM TLCat.prodPcM
  induction (List.finRange (k + 1)) with
  | nil => exact Φ.map_one _
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Φ.map_mul, ih]
    unfold TLCat.PcM; rw [Φ.map_fsh]

/-- **Model independence of `klJonesM`** along a TL-functor out of a category whose `Hom 0 0` is `K • id 0`: no
genericity hypothesis. -/
theorem klJonesM_eq (Φ : TLFun T T') (h0 : ∀ x : T.Hom 0 0, x = T.tr 0 x • T.id 0) (A : K) (n k : ℕ)
    (w : List ℤ) : T'.klJonesM A n k w = T.klJonesM A n k w := by
  unfold TLCat.klJonesM
  rw [← Φ.map_tr_of_hom00 h0, Φ.map_mul, Φ.map_PoutM, Φ.map_cableM, Φ.δ_eq]

end TLFun

/-- A dagger is a TL-functor to the opposite category. -/
def TLCat.Dagger.toFun {K : Type*} [Field K] {T : TLCat.{u} K} (D : TLCat.Dagger T) : TLFun T T.opCat where
  F _ _ := D.dag
  map_comp x y := D.dag_comp x y
  map_id n := D.dag_id n
  map_cup n i h := D.dag_cup n i h
  map_cap n i h := D.dag_cap n i h
  map_wr x := D.dag_wr x

/-! ### Strict isomorphisms -/

/-- **A strict isomorphism of Temperley–Lieb categories**: the identity on objects, and mutually inverse
TL-functors.  (An isomorphism of categories, not merely an equivalence.) -/
structure TLIso {K : Type*} [Field K] (T : TLCat.{u} K) (T' : TLCat.{v} K) where
  hom : TLFun T T'
  inv : TLFun T' T
  inv_hom : ∀ n m (x : T.Hom n m), inv.F n m (hom.F n m x) = x
  hom_inv : ∀ n m (y : T'.Hom n m), hom.F n m (inv.F n m y) = y

namespace TLIso
variable {K : Type*} [Field K] {T : TLCat.{u} K} {T' : TLCat.{v} K} (e : TLIso T T')

/-- The linear equivalence on each `Hom`. -/
def homEquiv (n m : ℕ) : T.Hom n m ≃ₗ[K] T'.Hom n m :=
  { e.hom.F n m with
    invFun := e.inv.F n m
    left_inv := e.inv_hom n m
    right_inv := e.hom_inv n m }

@[simp] theorem homEquiv_apply (n m : ℕ) (x : T.Hom n m) : e.homEquiv n m x = e.hom.F n m x := rfl

@[simp] theorem homEquiv_symm_apply (n m : ℕ) (y : T'.Hom n m) : (e.homEquiv n m).symm y = e.inv.F n m y := rfl

theorem bijective (n m : ℕ) : Function.Bijective (e.hom.F n m) := (e.homEquiv n m).bijective

/-- The identity isomorphism. -/
protected def refl (T : TLCat.{u} K) : TLIso T T where
  hom := TLFun.id T
  inv := TLFun.id T
  inv_hom _ _ _ := rfl
  hom_inv _ _ _ := rfl

/-- The inverse isomorphism. -/
protected def symm : TLIso T' T where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

/-- Composition of isomorphisms. -/
protected def trans {T'' : TLCat.{w} K} (e' : TLIso T' T'') : TLIso T T'' where
  hom := e'.hom.comp e.hom
  inv := e.inv.comp e'.inv
  inv_hom n m x := by simp [e'.inv_hom, e.inv_hom]
  hom_inv n m y := by simp [e'.hom_inv, e.hom_inv]

/-- **An isomorphism is determined by its forward functor.** -/
theorem ext {e e' : TLIso T T'} (h : e.hom = e'.hom) : e = e' := by
  have hinv : e.inv = e'.inv := TLFun.ext fun n m y => by
    have h1 : e'.hom.F n m (e.inv.F n m y) = y := by rw [← h]; exact e.hom_inv n m y
    rw [← e'.inv_hom n m (e.inv.F n m y), h1]
  obtain ⟨_, _, _, _⟩ := e
  obtain ⟨_, _, _, _⟩ := e'
  subst h hinv; rfl

section ofBijective
variable (Φ : TLFun T T') (h : ∀ n m, Function.Bijective (Φ.F n m))

omit e in
private theorem apply_symm (n m : ℕ) (y : T'.Hom n m) :
    Φ.F n m ((LinearEquiv.ofBijective (Φ.F n m) (h n m)).symm y) = y :=
  (LinearEquiv.ofBijective (Φ.F n m) (h n m)).apply_symm_apply y

omit e in
/-- The inverse of a TL-functor bijective on every `Hom` keeps the structure (by injectivity of `Φ`). -/
noncomputable def invOfBijective : TLFun T' T where
  F n m := (LinearEquiv.ofBijective (Φ.F n m) (h n m)).symm.toLinearMap
  map_comp x y := (h _ _).1 (by simp only [LinearEquiv.coe_coe, Φ.map_comp, apply_symm])
  map_id n := (h _ _).1 (by simp only [LinearEquiv.coe_coe, Φ.map_id, apply_symm])
  map_cup n i hi := (h _ _).1 (by simp only [LinearEquiv.coe_coe, Φ.map_cup n i hi, apply_symm])
  map_cap n i hi := (h _ _).1 (by simp only [LinearEquiv.coe_coe, Φ.map_cap n i hi, apply_symm])
  map_wr x := (h _ _).1 (by simp only [LinearEquiv.coe_coe, Φ.map_wr, apply_symm])

omit e in
/-- **A TL-functor bijective on every `Hom` is a strict isomorphism.** -/
noncomputable def ofBijective : TLIso T T' where
  hom := Φ
  inv := invOfBijective Φ h
  inv_hom n m x := (LinearEquiv.ofBijective (Φ.F n m) (h n m)).symm_apply_apply x
  hom_inv n m y := (LinearEquiv.ofBijective (Φ.F n m) (h n m)).apply_symm_apply y

omit e in
@[simp] theorem ofBijective_hom : (ofBijective Φ h).hom = Φ := rfl

end ofBijective

end TLIso

end JonesRec.TLC

#print axioms JonesRec.TLC.TLFun.δ_eq
#print axioms JonesRec.TLC.TLFun.map_tr_of_hom00
#print axioms JonesRec.TLC.TLFun.eq_of_gen
#print axioms JonesRec.TLC.TLFun.surjective
#print axioms JonesRec.TLC.TLFun.map_cableM
#print axioms JonesRec.TLC.TLFun.klJonesM_eq
#print axioms JonesRec.TLC.TLIso.ext
#print axioms JonesRec.TLC.TLIso.ofBijective
