import JonesRec.TL.Match.Lead
import JonesRec.TL.Tensor.Entry
import JonesRec.TL.TensorDagger
import JonesRec.TL.TensorGen
import JonesRec.TL.Complete

/-!
# Faithfulness of the tensor model, and the isomorphism with the non-crossing Temperley–Lieb category

For every field `K` and every `A ≠ 0` in `K` (roots of unity, `δ = 0` and every characteristic included), the
TL-functor `tensorLift A hA = lift rfl : matchCat (loopVal A) → tensorCat A hA` (`TL/Complete/Lift.lean`), with
`loopVal A = -(A² + A⁻²)`, is bijective on every `Hom`: the non-crossing matchings model is **isomorphic** to the
tensor model (`tensorIso`), as a strict isomorphism of Temperley–Lieb categories (identity on objects, inverse
TL-functor, `TLIso` of `TL/Fun.lean`).

* **Faithfulness** (`faithful`): every TL-functor `Φ : matchCat (loopVal A) → tensorCat A hA` (there is exactly
  one, `lift_unique`) is injective on every `Hom`.  Bend the top bits of a matrix entry `(y, x)` of `Hom n m`
  down to a labelling `bent x y` of the `n + m` boundary points.  The image of a diagram `p` satisfies `Good`: its
  support is opposite on the arcs of `p` (`Opp`), and its entry at the leading label `leadL p`
  (`TL/Match/Lead.lean`) is nonzero.  `Good` holds for the identity (`good_id`), survives a cup on top
  (`good_cup`, from the entrywise cup `Tensor.cupP_apply` and `U A a b ≠ 0 ↔ a ≠ b`) and the mirror image
  (`good_dual`, through the dagger `dagM` of `TL/TensorDagger.lean`), hence a cap underneath (`good_capB`), hence
  holds for every basis diagram (`good_of_lf`, along the loop-free derivations `LF` of `TL/Match/NC.lean`).  In a
  nonzero combination take a diagram `d` in the support with the least `key (leadL d)`: at the entry `leadL d` every
  other diagram of the support vanishes (`key_le`, `eq_of_key_eq`, `leadL_inj`), so the image is nonzero
  (`faithful_aux`).
* **The isomorphism** (`bijective`, `homEquiv`, `tensorIso`): surjectivity is `TLFun.surjective`, since the tensor
  model is generated (`Tensor.gen_eq_top`).  `tensorIso` keeps the closure both ways (`tensorIso_tr`,
  `tensorIso_inv_tr`, from `map_tr`), and it is the only isomorphism (`iso_unique`, `tensorIso_unique`).
* **Consequences.**  The images of the non-crossing matchings form a basis of every tensor `Hom`
  (`Tensor.diagBasis`); so there are finitely many non-crossing matchings (`finite_ncdiag`, from the basis at
  `A = 1` over `ℚ`) and `dim HomS A n m = #NCDiag n m` (`Tensor.finrank_HomS`).  **Matrices decide TL identities**
  (`tensor_eval_eq_iff`): an identity between expressions in the generators holds in the tensor model at one
  `A ≠ 0` iff it holds in every `TLCat` with loop value `loopVal A`.  In general, a generated `TLCat` on which the
  lift is injective is isomorphic to `matchCat δ` (`isoOfFaithful`).

The planarity of the matchings enters only through `leadL_inj`, and the loop value only through `tensorCat`; nothing
here needs `A` to be generic.  Whether `Nat.card (NCDiag n m)` is a Catalan number is not stated.

**Sources.**  Mathlib supplies `Module.Basis.map`, `Module.Finite.finite_basis`, `Module.finrank_eq_nat_card_basis`
and `LinearEquiv.ofBijective`.  From this project: `TLFun`, `TLIso`, `TLIso.ofBijective`, `TLFun.surjective`,
`TLFun.eq_of_gen` (`TL/Fun.lean`); `lift`, `lift_unique`, `map_tr` (`TL/Complete/Lift.lean`); `Expr`, `map_eval`,
`eval_eq_of_match` (`TL/Complete/Expr.lean`); `leadL`, `Opp`, `key`, `key_le`, `eq_of_key_eq`, `leadL_opp`,
`leadL_inj` (`TL/Match/Lead.lean`); `Tensor.cupP_apply`, `Tensor.U_ne_zero_iff` (`TL/Tensor/Entry.lean`); `dagM`,
`dagM_cupP` (`TL/TensorDagger.lean`); `Tensor.gen_eq_top` (`TL/TensorGen.lean`); `matchCat`, `diagBasis`,
`gen_eq_top` (`TL/Match.lean`); `dual`, `comp_cup`, `cupπ`, `skip_cover`, `pos_c0`, `pos_c1` (`TL/Match/*`).
-/

/-! ## Assembly: the support/leading-entry invariant, and injectivity -/

namespace JonesRec.TLC.Match
open Function Classical JonesRec.TLC.Tensor

variable {K : Type*} [Field K] (A : K)

/-- Bend the top bits: a matrix entry `(y, x)` of a map `n → m` as a label of the `n + m` boundary points. -/
def bent {n m : ℕ} (x : Fin n → Fin 2) (y : Fin m → Fin 2) : Fin n ⊕ Fin m → Fin 2 := Sum.elim x (fun j => 1 - y j)
/-- Unbend, bottom part: the bits of a labelling on the `n` bottom points. -/
def ubx {n m : ℕ} (ℓ : Fin n ⊕ Fin m → Fin 2) : Fin n → Fin 2 := fun j => ℓ (Sum.inl j)
/-- Unbend, top part: the bits of a labelling on the `m` top points, flipped back. -/
def uby {n m : ℕ} (ℓ : Fin n ⊕ Fin m → Fin 2) : Fin m → Fin 2 := fun j => 1 - ℓ (Sum.inr j)

/-- Unbending then bending is the identity on labellings. -/
theorem bent_ub {n m : ℕ} (ℓ : Fin n ⊕ Fin m → Fin 2) : bent (ubx ℓ) (uby ℓ) = ℓ := by
  funext u; rcases u with j | j
  · rfl
  · show 1 - (1 - ℓ (Sum.inr j)) = _; exact sub_sub_cancel _ _

/-- The invariant: the support is opposite on the arcs, and the leading entry is nonzero. -/
def Good {n m : ℕ} (N : M K n m) (p : Part (Fin n) (Fin m)) : Prop :=
  (∀ y x, N y x ≠ 0 → Opp p (bent x y)) ∧ N (uby (leadL p)) (ubx (leadL p)) ≠ 0

/-! ### The identity -/

/-- The identity matrix is `Good` for the identity matching: its support is the diagonal, and the leading label
is `0` everywhere. -/
theorem good_id (n : ℕ) : Good (1 : M K n n) (idP n) := by
  have hr : ∀ u w, idP n u w ↔ idL n u = idL n w := fun _ _ => Iff.rfl
  have hl : ∀ j : Fin n, leadL (idP n) (Sum.inl j) = 0 ∧ leadL (idP n) (Sum.inr j) = 1 := by
    intro j
    refine ⟨if_pos ⟨Sum.inr j, (hr _ _).2 rfl, by simp only [pos_inl, pos_inr]; omega⟩, if_neg ?_⟩
    rintro ⟨w, hw, hlt⟩
    rw [hr] at hw
    rcases w with w | w <;> simp only [idL, Sum.elim_inl, Sum.elim_inr, pos_inl, pos_inr] at hw hlt
    · have : (w : ℕ) = j := hw.symm; omega
    · have : (w : ℕ) = j := hw.symm; omega
  refine ⟨fun y x h u w huw hne => ?_, ?_⟩
  · have hyx : y = x := by by_contra c; exact h (Matrix.one_apply_ne c)
    subst hyx
    rw [hr] at huw
    have h01 : ∀ a : Fin 2, a ≠ 1 - a := by decide
    rcases u with a | a <;> rcases w with b | b <;>
      simp only [idL, Sum.elim_inl, Sum.elim_inr] at huw
    · exact absurd (congrArg Sum.inl (Fin.ext huw)).symm hne
    · have : a = b := Fin.ext huw
      subst this; exact h01 _
    · have : a = b := Fin.ext huw
      subst this; exact (h01 _).symm
    · exact absurd (congrArg Sum.inr (Fin.ext huw)).symm hne
  · have e1 : ubx (leadL (idP n)) = fun _ => 0 := funext fun j => (hl j).1
    have e2 : uby (leadL (idP n)) = fun _ => 0 := funext fun j => by
      show 1 - leadL (idP n) (Sum.inr j) = 0; rw [(hl j).2]; rfl
    rw [e1, e2, Matrix.one_apply_eq]; exact one_ne_zero

/-! ### A cup on top

The points of `comp (cupP n i) y` are those of `y`, through `skip n i` on top, plus the two new points `i`, `i + 1`
joined by an arc; `cupπ` sends them to `y`'s points and one extra point. -/
section cup
variable {a n : ℕ} (i : ℕ) (hi : i ≤ n) (y : Part (Fin a) (Fin n))
include hi

/-- The old points go to themselves under `cupπ`. -/
theorem cup_hπs (v : Fin a ⊕ Fin n) :
    cupπ n i hi (Sum.map id (skip n i) v : Fin a ⊕ Fin (n + 2)) = Sum.inl v := by
  rcases v with b | ⟨j, hj⟩
  · rfl
  · simp only [Sum.map_inr, skip]
    split_ifs with h
    · rw [cupπ_lt n i hi j (by omega) h]
    · rw [cupπ_ge n i hi (j + 2) (by omega) (by omega)]; rfl

/-- The two new points go to the extra point. -/
theorem cup_hπ0 : cupπ n i hi (Sum.inr ⟨i, by omega⟩ : Fin a ⊕ Fin (n + 2)) = Sum.inr () :=
  cupπ_mid n i hi i (by omega) (by omega)
theorem cup_hπ1 : cupπ n i hi (Sum.inr ⟨i + 1, by omega⟩ : Fin a ⊕ Fin (n + 2)) = Sum.inr () :=
  cupπ_mid n i hi (i + 1) (by omega) (by omega)

/-- The arcs of a cup on top. -/
theorem cup_rel (u w : Fin a ⊕ Fin (n + 2)) :
    comp (cupP n i) y u w ↔ addPt y (cupπ n i hi u) (cupπ n i hi w) := by
  rw [comp_cup n i hi]; exact Iff.rfl

/-- On the old points the leading label does not change. -/
theorem leadL_cup_skip (v : Fin a ⊕ Fin n) :
    leadL (comp (cupP n i) y) (Sum.map id (skip n i) v) = leadL y v := by
  unfold leadL
  congr 1
  apply propext
  constructor
  · rintro ⟨w, hw, hlt⟩
    rcases skip_cover i hi w with ⟨w', rfl⟩ | rfl | rfl
    · rw [cup_rel i hi, cup_hπs i hi, cup_hπs i hi, addPt_inl_inl] at hw
      exact ⟨w', hw, (pos_skip_lt_iff i hi v w').1 hlt⟩
    · rw [cup_rel i hi, cup_hπs i hi, cup_hπ0 i hi] at hw; exact absurd hw (addPt_inl_inr _ _ _)
    · rw [cup_rel i hi, cup_hπs i hi, cup_hπ1 i hi] at hw; exact absurd hw (addPt_inl_inr _ _ _)
  · rintro ⟨w, hw, hlt⟩
    refine ⟨Sum.map id (skip n i) w, ?_, (pos_skip_lt_iff i hi v w).2 hlt⟩
    rw [cup_rel i hi, cup_hπs i hi, cup_hπs i hi, addPt_inl_inl]; exact hw

/-- The new arc, in `pos` order (the top points are read right to left), opens at `i + 1` and closes at `i`. -/
theorem leadL_cup0 : leadL (comp (cupP n i) y) (Sum.inr ⟨i, by omega⟩) = 1 := by
  unfold leadL
  rw [if_neg]
  rintro ⟨w, hw, hlt⟩
  rw [pos_c0 i hi] at hlt
  rcases skip_cover i hi w with ⟨w', rfl⟩ | rfl | rfl
  · rw [cup_rel i hi, cup_hπs i hi, cup_hπ0 i hi] at hw; exact absurd hw (addPt_inr_inl _ _ _)
  · rw [pos_c0 i hi] at hlt; omega
  · rw [pos_c1 i hi] at hlt; omega

/-- See `leadL_cup0`. -/
theorem leadL_cup1 : leadL (comp (cupP n i) y) (Sum.inr ⟨i + 1, by omega⟩) = 0 := by
  unfold leadL
  rw [if_pos]
  refine ⟨Sum.inr ⟨i, by omega⟩, ?_, ?_⟩
  · rw [cup_rel i hi, cup_hπ0 i hi, cup_hπ1 i hi]
  · rw [pos_c0 i hi, pos_c1 i hi]; omega

omit hi in
/-- Bending commutes with restricting the top bits along `skip`. -/
theorem bent_skip (x : Fin a → Fin 2) (z : Fin (n + 2) → Fin 2) (v : Fin a ⊕ Fin n) :
    bent x z (Sum.map id (skip n i) v) = bent x (fun j => z (skip n i j)) v := by
  rcases v with v | v <;> rfl

/-- A cup on top of a matrix, entrywise (from `Tensor.cupP_apply`). -/
theorem cupP_mul_apply (N : M K a n) (z : Fin (n + 2) → Fin 2) (x : Fin a → Fin 2) :
    (Tensor.cupP A n i * N) z x = U A (z ⟨i, by omega⟩) (z ⟨i + 1, by omega⟩) * N (fun j => z (skip n i j)) x := by
  rw [Matrix.mul_apply]
  simp only [Tensor.cupP_apply A n i hi, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

/-- **`Good` survives a cup on top.** A nonzero entry has different bits on the new arc (`U_ne_zero_iff`) and a
nonzero entry of `N` elsewhere; the leading entry is `U A 0 1 = A` times that of `N`. -/
theorem good_cup (hA : A ≠ 0) {N : M K a n} (hN : Good N y) : Good (Tensor.cupP A n i * N) (comp (cupP n i) y) := by
  refine ⟨fun z x h u w huw hne => ?_, ?_⟩
  · rw [cupP_mul_apply A i hi] at h
    have hU : z ⟨i, by omega⟩ ≠ z ⟨i + 1, by omega⟩ := (U_ne_zero_iff A hA _ _).1 (left_ne_zero_of_mul h)
    have hO := hN.1 _ _ (right_ne_zero_of_mul h)
    rcases skip_cover i hi u with ⟨v, rfl⟩ | rfl | rfl <;>
      rcases skip_cover i hi w with ⟨v', rfl⟩ | rfl | rfl
    · rw [cup_rel i hi, cup_hπs i hi, cup_hπs i hi, addPt_inl_inl] at huw
      rw [bent_skip i, bent_skip i]
      exact hO v v' huw (fun e => hne (by rw [e]))
    · rw [cup_rel i hi, cup_hπs i hi, cup_hπ0 i hi] at huw; exact absurd huw (addPt_inl_inr _ _ _)
    · rw [cup_rel i hi, cup_hπs i hi, cup_hπ1 i hi] at huw; exact absurd huw (addPt_inl_inr _ _ _)
    · rw [cup_rel i hi, cup_hπs i hi, cup_hπ0 i hi] at huw; exact absurd huw (addPt_inr_inl _ _ _)
    · exact absurd rfl hne
    · show 1 - z _ ≠ 1 - z _; exact fun e => hU (sub_right_injective e)
    · rw [cup_rel i hi, cup_hπs i hi, cup_hπ1 i hi] at huw; exact absurd huw (addPt_inr_inl _ _ _)
    · show 1 - z _ ≠ 1 - z _; exact fun e => hU (sub_right_injective e).symm
    · exact absurd rfl hne
  · rw [cupP_mul_apply A i hi]
    have e0 : uby (leadL (comp (cupP n i) y)) ⟨i, by omega⟩ = 0 := by
      show 1 - _ = _; rw [leadL_cup0 i hi]; rfl
    have e1 : uby (leadL (comp (cupP n i) y)) ⟨i + 1, by omega⟩ = 1 := by
      show 1 - _ = _; rw [leadL_cup1 i hi]; rfl
    have ey : (fun j => uby (leadL (comp (cupP n i) y)) (skip n i j)) = uby (leadL y) := funext fun j => by
      show 1 - leadL _ (Sum.map id (skip n i) (Sum.inr j)) = _; rw [leadL_cup_skip i hi]; rfl
    have ex : ubx (leadL (comp (cupP n i) y)) = ubx (leadL y) := funext fun j => by
      show leadL _ (Sum.map id (skip n i) (Sum.inl j)) = _; rw [leadL_cup_skip i hi]; rfl
    rw [e0, e1, ey, ex]
    exact mul_ne_zero (by simp [U, hA]) hN.2
end cup

/-! ### The mirror image -/

/-- Mirroring a non-crossing matching reverses the `pos` order, hence flips the leading label. -/
theorem leadL_dual {n m : ℕ} {p : Part (Fin n) (Fin m)} (hp : IsNC p) (u : Fin m ⊕ Fin n) :
    leadL (dual p) u = 1 - leadL p (Sum.swap u) := by
  obtain ⟨σ, hσ, hσne, hσσ⟩ := hp.partnerFun
  have hσ' : ∀ u w, dual p u w ↔ w = u ∨ w = Sum.swap (σ (Sum.swap u)) := by
    intro u w
    show p (Sum.swap u) (Sum.swap w) ↔ _
    rw [hσ]
    constructor <;> rintro (h | h)
    · left; rw [← Sum.swap_swap w, h, Sum.swap_swap]
    · right; rw [← Sum.swap_swap w, h]
    · left; rw [h]
    · right; rw [h, Sum.swap_swap]
  rw [leadL_eq hσ', leadL_eq hσ]
  have h1 := pos_swap u
  have h2 := pos_swap (σ (Sum.swap u))
  have hne : pos (Sum.swap u) ≠ pos (σ (Sum.swap u)) := fun e => hσne _ (pos_inj e).symm
  by_cases h : pos u < pos (Sum.swap (σ (Sum.swap u)))
  · rw [if_pos h, if_neg (by omega)]; rfl
  · rw [if_neg h, if_pos (by omega)]; rfl

/-- **`Good` survives the mirror image**: the dagger `dagM` transposes and multiplies by the signs `sg`. -/
theorem good_dual {n m : ℕ} {N : M K n m} {p : Part (Fin n) (Fin m)} (hp : IsNC p) (hN : Good N p) :
    Good (dagM N) (dual p) := by
  refine ⟨fun g f h u w huw hne => ?_, ?_⟩
  · have h' : N f g ≠ 0 := right_ne_zero_of_mul h
    have hO := hN.1 f g h' (Sum.swap u) (Sum.swap w) huw (fun e => hne (by simpa using congrArg Sum.swap e))
    have key : ∀ v, bent f g v = 1 - bent g f (Sum.swap v) := by
      intro v; rcases v with j | j
      · show f j = 1 - (1 - f j); rw [sub_sub_cancel]
      · rfl
    rw [key, key]
    exact fun e => hO (sub_right_injective e)
  · have ex : ubx (leadL (dual p)) = uby (leadL p) := funext fun j => by
      show leadL (dual p) (Sum.inl j) = _; rw [leadL_dual hp]; rfl
    have ey : uby (leadL (dual p)) = ubx (leadL p) := funext fun j => by
      show 1 - leadL (dual p) (Sum.inr j) = _; rw [leadL_dual hp]; exact sub_sub_cancel _ _
    simp only [dagM, ex, ey]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hN.2
    · exact left_ne_zero_of_mul_eq_one (sg_mul_self _ _)
    · exact left_ne_zero_of_mul_eq_one (sg_mul_self _ _)

/-- A cap underneath, as the mirror of a cup on top. -/
theorem good_capB (hA : A ≠ 0) {a n : ℕ} (i : ℕ) (hi : i ≤ n) {p : Part (Fin n) (Fin a)} (hp : IsNC p)
    {N : M K n a} (hN : Good N p) : Good (N * Tensor.capP A n i) (comp p (capP n i)) := by
  have e1 : N * Tensor.capP A n i = dagM (Tensor.cupP A n i * dagM N) := by
    rw [dagM_mul, dagM_dagM, dagM_cupP]
  have e2 : comp p (capP n i) = dual (comp (cupP n i) (dual p)) := by
    rw [dual_comp, dual_dual, dual_cupP]
  rw [e1, e2]
  exact good_dual (hp.dual.cup_top i hi) (good_cup A i hi (dual p) hA (good_dual hp hN))

/-! ### Every basis diagram, through any strict TL functor to the tensor model -/

/-- The image of a diagram with a loop-free derivation is `Good`, by induction on the derivation. -/
theorem good_of_lf (hA : A ≠ 0) (Φ : TLFun (matchCat (loopVal A)) (tensorCat A hA)) {n m : ℕ}
    {p : Part (Fin n) (Fin m)} (hp : LF n m p) (hS : NC n m p) :
    Good (Φ.F n m (Finsupp.single ⟨p, hS⟩ 1)).1 p := by
  induction hp with
  | id n =>
    have e : (Finsupp.single (⟨idP n, hS⟩ : NCDiag n n) (1 : K)) = (matchCat (loopVal A)).id n := rfl
    rw [e, Φ.map_id]; exact good_id n
  | @cup n m i hi p hp ih =>
    have hq : NC n m p := hp.reach.isNC
    have e : (Finsupp.single (⟨comp (cupP m i) p, hS⟩ : NCDiag n (m + 2)) (1 : K)) =
        (matchCat (loopVal A)).comp ((matchCat (loopVal A)).cup m i) (Finsupp.single ⟨p, hq⟩ 1) := by
      show _ = compD admissible_nc (loopVal A) (cupD admissible_nc m i) _
      rw [cupD_of_le admissible_nc m i hi, compD_single, nloops_cup m i hi]; simp; rfl
    rw [e, Φ.map_comp, Φ.map_cup m i hi]
    exact good_cup A i hi p hA (ih hq)
  | @capB n m i hi p hp ih =>
    have hq : NC n m p := hp.reach.isNC
    have e : (Finsupp.single (⟨comp p (capP n i), hS⟩ : NCDiag (n + 2) m) (1 : K)) =
        (matchCat (loopVal A)).comp (Finsupp.single ⟨p, hq⟩ 1) ((matchCat (loopVal A)).cap n i) := by
      show _ = compD admissible_nc (loopVal A) _ (capD admissible_nc n i)
      rw [capD_of_le admissible_nc n i hi, compD_single, nloops_capB n i hi]; simp; rfl
    rw [e, Φ.map_comp, Φ.map_cap n i hi]
    exact good_capB A hA i hi hq (ih hq)

/-- The image of every basis diagram is `Good` (every non-crossing matching has a loop-free derivation,
`IsNC.lf`). -/
theorem good_single (hA : A ≠ 0) (Φ : TLFun (matchCat (loopVal A)) (tensorCat A hA)) {n m : ℕ}
    (d : NCDiag n m) : Good (Φ.F n m (Finsupp.single d 1)).1 d.1 :=
  good_of_lf A hA Φ (IsNC.lf _ n m rfl d.1 d.2) d.2

/-- The `(Y, X)` entry, as a linear functional on the tensor model's `Hom`. -/
def entryL (hA : A ≠ 0) {n m : ℕ} (Y : Fin m → Fin 2) (X : Fin n → Fin 2) :
    (tensorCat A hA).Hom n m →ₗ[K] K where
  toFun z := z.1 Y X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The kernel is zero: in a nonzero combination, the diagram of the support with the least key of its leading
label is the only one contributing to that entry. -/
theorem faithful_aux (hA : A ≠ 0) (Φ : TLFun (matchCat (loopVal A)) (tensorCat A hA)) {n m : ℕ}
    (x : (matchCat (loopVal A)).Hom n m) (hx : Φ.F n m x = 0) : x = 0 := by
  set b := diagBasis (loopVal A) n m
  set c := b.repr x
  by_contra hne
  have hc0 : c ≠ 0 := fun h => hne (b.repr.map_eq_zero_iff.1 h)
  have hsupp : c.support.Nonempty := Finsupp.support_nonempty_iff.2 hc0
  obtain ⟨d, hd, hmin⟩ := c.support.exists_min_image (fun d => key (leadL d.1)) hsupp
  set L := leadL d.1
  set ψ := (entryL A hA (uby L) (ubx L)).comp (Φ.F n m)
  have hb : ∀ d', b d' = Finsupp.single d' 1 := fun d' => rfl
  have hsum : ψ x = ∑ d' ∈ c.support, c d' * ψ (b d') := by
    conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, smul_eq_mul, c]
  have hψ : ψ x = 0 := by simp only [ψ, LinearMap.comp_apply, hx, map_zero]
  rw [hψ, Finset.sum_eq_single d] at hsum
  · refine mul_ne_zero (Finsupp.mem_support_iff.1 hd) ?_ hsum.symm
    rw [hb]; exact (good_single A hA Φ d).2
  · intro d' hd' hne'
    by_contra hc
    have hc' := right_ne_zero_of_mul hc
    rw [hb] at hc'
    have hO := (good_single A hA Φ d').1 _ _ hc'
    rw [bent_ub] at hO
    have h1 := key_le d'.2 hO
    have h2 := hmin d' hd'
    have hL := eq_of_key_eq d'.2 hO (by omega)
    exact hne' (Subtype.ext (leadL_inj d'.2 d.2 hL.symm))
  · intro h; exact absurd hd h

/-- **Faithfulness.** Any strict TL functor from the non-crossing matchings to the tensor model, with loop value
`δ = -(A² + A⁻²)`, is injective on every `Hom`, for every `A ≠ 0` (roots of unity and `δ = 0` included). -/
theorem faithful (hA : A ≠ 0) (Φ : TLFun (matchCat (loopVal A)) (tensorCat A hA)) (n m : ℕ) :
    Function.Injective (Φ.F n m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun x hx => faithful_aux A hA Φ x hx

end JonesRec.TLC.Match

/-! ## The isomorphism onto the tensor model -/

namespace JonesRec.TLC.Match
open JonesRec.TLC.Tensor
variable {K : Type*} [Field K] (A : K)

/-- **Bijectivity.** For every `A ≠ 0`, any TL-functor `matchCat (loopVal A) → tensorCat A hA` is bijective on every
`Hom`: injective by `faithful`, onto because the tensor model is generated (`Tensor.gen_eq_top`). -/
theorem bijective (hA : A ≠ 0) (Φ : TLFun (matchCat (loopVal A)) (tensorCat A hA)) (n m : ℕ) :
    Function.Bijective (Φ.F n m) :=
  ⟨faithful A hA Φ n m, Φ.surjective (Tensor.gen_eq_top A hA) n m⟩

/-- The same, as linear equivalences of `Hom` spaces. -/
noncomputable def homEquiv (hA : A ≠ 0) (Φ : TLFun (matchCat (loopVal A)) (tensorCat A hA)) (n m : ℕ) :
    (matchCat (loopVal A)).Hom n m ≃ₗ[K] (tensorCat A hA).Hom n m :=
  LinearEquiv.ofBijective (Φ.F n m) (bijective A hA Φ n m)

/-- The TL-functor from the non-crossing matchings to the tensor model: the `lift` of `TL/Complete/Lift.lean`
(the loop value of `tensorCat A hA` is `loopVal A` by definition). -/
noncomputable def tensorLift (hA : A ≠ 0) : TLFun (matchCat (loopVal A)) (tensorCat A hA) := lift rfl

/-- **The isomorphism.** For every `A ≠ 0`, the non-crossing Temperley–Lieb category with loop value
`loopVal A = -(A² + A⁻²)` is isomorphic to the tensor model, as a strict isomorphism of Temperley–Lieb categories
(identity on objects; `hom = tensorLift A hA`, `inv` its inverse TL-functor). -/
noncomputable def tensorIso (hA : A ≠ 0) : TLIso (matchCat (loopVal A)) (tensorCat A hA) :=
  TLIso.ofBijective (tensorLift A hA) (bijective A hA _)

@[simp] theorem tensorIso_hom (hA : A ≠ 0) : (tensorIso A hA).hom = tensorLift A hA := rfl

/-- The isomorphism keeps the closure: the quantum trace of the image of `x` is the closure of `x` in
`matchCat`. -/
theorem tensorIso_tr (hA : A ≠ 0) {n : ℕ} (x : (matchCat (loopVal A)).Hom n n) :
    (tensorCat A hA).tr n ((tensorIso A hA).hom.F n n x) = (matchCat (loopVal A)).tr n x :=
  map_tr _ x

/-- The inverse keeps the closure too. -/
theorem tensorIso_inv_tr (hA : A ≠ 0) {n : ℕ} (y : (tensorCat A hA).Hom n n) :
    (matchCat (loopVal A)).tr n ((tensorIso A hA).inv.F n n y) = (tensorCat A hA).tr n y := by
  conv_rhs => rw [← (tensorIso A hA).hom_inv n n y]
  rw [tensorIso_tr]

/-- An isomorphism out of `matchCat δ` is determined: its forward functor is the unique TL-functor. -/
theorem iso_unique {δ : K} {T : TLCat K} (e e' : TLIso (matchCat δ) T) : e = e' :=
  TLIso.ext (TLFun.eq_of_gen (gen_eq_top δ) _ _)

/-- `tensorIso` is the only isomorphism between the two categories. -/
theorem tensorIso_unique (hA : A ≠ 0) (e : TLIso (matchCat (loopVal A)) (tensorCat A hA)) : e = tensorIso A hA :=
  iso_unique e _

end JonesRec.TLC.Match

/-! ## Consequences: a basis of the tensor model, dimensions, and identities decided by matrices -/

namespace JonesRec.TLC.Tensor
open JonesRec.TLC.Match
variable {K : Type*} [Field K] (A : K)

/-- **The diagram basis of the tensor model**: the images of the non-crossing matchings form a basis of every
`Hom` of `tensorCat A hA`, for every `A ≠ 0`. -/
noncomputable def diagBasis (hA : A ≠ 0) (n m : ℕ) : Module.Basis (NCDiag n m) K ((tensorCat A hA).Hom n m) :=
  (Match.diagBasis (loopVal A) n m).map ((tensorIso A hA).homEquiv n m)

theorem diagBasis_apply (hA : A ≠ 0) {n m : ℕ} (d : NCDiag n m) :
    diagBasis A hA n m d = (tensorLift A hA).F n m (Finsupp.single d 1) := by
  rw [diagBasis, Module.Basis.map_apply]; rfl

end JonesRec.TLC.Tensor

namespace JonesRec.TLC.Match

/-- **There are finitely many non-crossing matchings** of `n + m` points: they index a basis of a subspace of the
finite-dimensional matrices `M ℚ n m` (`Tensor.diagBasis` at `A = 1`). -/
instance finite_ncdiag (n m : ℕ) : Finite (NCDiag n m) := by
  haveI : Module.Finite ℚ ((Tensor.tensorCat (1 : ℚ) one_ne_zero).Hom n m) :=
    (inferInstance : Module.Finite ℚ (Tensor.HomS (1 : ℚ) n m))
  exact Module.Finite.finite_basis (Tensor.diagBasis (1 : ℚ) one_ne_zero n m)

end JonesRec.TLC.Match

namespace JonesRec.TLC.Tensor
open JonesRec.TLC.Match
variable {K : Type*} [Field K] (A : K)

/-- **The dimension of the tensor model**: for every `A ≠ 0`, the span `HomS A n m` of the diagram maps
`(K²)^{⊗n} → (K²)^{⊗m}` has dimension the number of non-crossing matchings of `n + m` points. -/
theorem finrank_HomS (hA : A ≠ 0) (n m : ℕ) : Module.finrank K (HomS A n m) = Nat.card (NCDiag n m) :=
  Module.finrank_eq_nat_card_basis (diagBasis A hA n m)

end JonesRec.TLC.Tensor

namespace JonesRec.TLC.Match
open JonesRec.TLC.Tensor

section eval
universe u
variable {K : Type u} [Field K] (A : K)

/-- An identity between expressions holds in the tensor model iff it holds in `matchCat (loopVal A)`. -/
theorem tensor_eval_eq_iff_match (hA : A ≠ 0) {n m : ℕ} (e f : Expr K n m) :
    e.eval (tensorCat A hA) = f.eval (tensorCat A hA) ↔
      e.eval (matchCat (loopVal A)) = f.eval (matchCat (loopVal A)) := by
  rw [← map_eval (tensorLift A hA) e, ← map_eval (tensorLift A hA) f]
  exact (faithful A hA _ n m).eq_iff

/-- **Matrices decide Temperley–Lieb identities.**  For every `A ≠ 0`, an identity between expressions in the
positional generators holds in the tensor model iff it holds in every `TLCat` with loop value `loopVal A`
(the categories quantified over live in the universe of `K`, as `tensorCat` and `matchCat` do). -/
theorem tensor_eval_eq_iff (hA : A ≠ 0) {n m : ℕ} (e f : Expr K n m) :
    e.eval (tensorCat A hA) = f.eval (tensorCat A hA) ↔
      ∀ T : TLCat.{u} K, T.δ = loopVal A → e.eval T = f.eval T :=
  ⟨fun h T hT => eval_eq_of_match ((tensor_eval_eq_iff_match A hA e f).1 h) T hT, fun h => h _ rfl⟩

end eval

section ofFaithful
universe u
variable {K : Type*} [Field K]

/-- **An isomorphism from faithfulness.**  A generated `TLCat` with loop value `δ` on which the lift is injective is
isomorphic to `matchCat δ` (uniquely, `iso_unique`). -/
noncomputable def isoOfFaithful {δ : K} {T : TLCat.{u} K} (hT : T.δ = δ) (hgen : ∀ n m, T.Gen n m = ⊤)
    (hinj : ∀ n m, Function.Injective ((lift hT).F n m)) : TLIso (matchCat δ) T :=
  TLIso.ofBijective (lift hT) fun n m => ⟨hinj n m, (lift hT).surjective hgen n m⟩

@[simp] theorem isoOfFaithful_hom {δ : K} {T : TLCat.{u} K} (hT : T.δ = δ) (hgen : ∀ n m, T.Gen n m = ⊤)
    (hinj : ∀ n m, Function.Injective ((lift hT).F n m)) : (isoOfFaithful hT hgen hinj).hom = lift hT := rfl

end ofFaithful

/-! ### Sanity checks -/

/-- Characteristic `2`, `A = 1`, loop value `0`: the isomorphism exists there too. -/
noncomputable example : TLIso (matchCat (loopVal (1 : ZMod 2))) (tensorCat (1 : ZMod 2) one_ne_zero) :=
  tensorIso 1 one_ne_zero

example : loopVal (1 : ZMod 2) = 0 := by rw [loopVal, inv_one, one_pow]; decide

/-- The forward functor of the isomorphism is the lift. -/
example {K : Type*} [Field K] (A : K) (hA : A ≠ 0) : (tensorIso A hA).hom = lift (T := tensorCat A hA) rfl :=
  lift_unique _ _

/-- `zig` in any `TLCat` with loop value `δ`, derived from its instance in `matchCat δ` through
`eval_eq_iff`. -/
example {K : Type} [Field K] (δ : K) (T : TLCat.{0} K) (hT : T.δ = δ) :
    T.comp (T.cap 1 0) (T.cup 1 1) = T.id 1 :=
  (eval_eq_iff δ (Expr.comp (Expr.cap 1 0 (Nat.zero_le 1)) (Expr.cup 1 1 le_rfl)) (Expr.id 1)).2
    ((matchCat δ).zig 0 0 le_rfl) T hT

end JonesRec.TLC.Match

#print axioms JonesRec.TLC.Match.faithful
#print axioms JonesRec.TLC.Match.bijective
#print axioms JonesRec.TLC.Match.tensorIso
#print axioms JonesRec.TLC.Match.tensorIso_tr
#print axioms JonesRec.TLC.Match.tensorIso_inv_tr
#print axioms JonesRec.TLC.Match.tensorIso_unique
#print axioms JonesRec.TLC.Tensor.diagBasis
#print axioms JonesRec.TLC.Match.finite_ncdiag
#print axioms JonesRec.TLC.Tensor.finrank_HomS
#print axioms JonesRec.TLC.Match.tensor_eval_eq_iff
#print axioms JonesRec.TLC.Match.isoOfFaithful
