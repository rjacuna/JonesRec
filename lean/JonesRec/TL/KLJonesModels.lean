import JonesRec.TL.KLJones
import JonesRec.TL.MatchDagger
import JonesRec.TL.SixJTensor

/-!
# The Kauffman–Lins coloured Jones polynomial in the two models (plan §3.11, F11)

`jones_eq_klJones_of_qint` (`KLJones.lean`) holds for every Temperley–Lieb category with a dagger and loop
value `−(A²+A⁻²)`. Here it is instantiated in the two concrete models.

* **`jones_eq_klJones_match`**: in the non-crossing matchings model `Match.matchCat`. It is the category of
  non-crossing diagrams with loop value `δ` (`matchCat_comp_single`: stacking diagrams multiplies by `δ` per
  closed loop; `matchCat_tr_single`: the closure of a diagram is `δ ^ ncl`), so each crossing
  `X = A·1 + A⁻¹·e` is its Kauffman bracket skein expansion. The state-sum reading is proved here only for
  products of crossings (without Jones–Wenzl boxes): `matchCat_tr_prod_X` below.
* **`jones_eq_klJones_tensor`**: in the tensor model `Tensor.tensorCat`.
* Optional (U13), the state-sum reading for a product of crossings: `prod_X_expand` (any `T`) expands a product
  of elementary Kauffman crossings over states; in `matchCat` the state-`s` term is the explicit smoothing
  diagram `stateSmooth s` times `δ^k` (`wordSmooth_eq`), whose closure is `δ^(k + ncl)` (`matchCat_tr_diag`),
  so `tr (∏ X) = Σ_s B^{#A−#B} δ^{stateLoops s}` (`matchCat_tr_prod_X`), `stateLoops s` being the number of
  loops of the closed state-`s` smoothing.
-/

namespace JonesRec
namespace TLC

variable {K : Type*} [Field K] [DecidableEq K]

/-- **In the non-crossing matchings model.** `matchCat` is the category of non-crossing diagrams with loop value
`δ`, so each crossing is its Kauffman bracket skein expansion; the state-sum reading for products of crossings
is `Match.matchCat_tr_prod_X`. -/
theorem jones_eq_klJones_match (A : K) (hA : A ≠ 0) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0) (w : List ℤ) :
    Engine.jones A w n = (Match.matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJones A n w :=
  (Match.matchCat _).jones_eq_klJones_of_qint (Match.matchDagger _) A hA rfl n hq w

/-- **In the tensor model.** -/
theorem jones_eq_klJones_tensor (A : K) (hA : A ≠ 0) (n : ℕ)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0) (w : List ℤ) :
    Engine.jones A w n = (Tensor.tensorCat A hA).klJones A n w :=
  (Tensor.tensorCat A hA).jones_eq_klJones_of_qint (Tensor.tensorDagger A hA) A hA
    (Tensor.tensorCat_δ A hA) n hq w

end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.jones_eq_klJones_of_qint
#print axioms JonesRec.TLC.jones_eq_klJones_match
#print axioms JonesRec.TLC.jones_eq_klJones_tensor


/-! ### Optional U13: the state-sum reading in the matchings model -/

namespace JonesRec
namespace TLC
universe u

namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- **State expansion** of a product of elementary Kauffman crossings `X B N i = B • 1 + B⁻¹ • e N i`: a state
`s` picks, at each crossing, the `A`-smoothing `1` (`s i = true`, weight `B`) or the `B`-smoothing `e`
(`s i = false`, weight `B⁻¹`). -/
theorem prod_X_expand (B : K) (N : ℕ) : ∀ is : List ℕ,
    (is.map (T.X B N)).prod = ∑ s : Fin is.length → Bool,
      (∏ i, if s i then B else B⁻¹) •
        (List.ofFn fun i => if s i then (1 : T.End N) else T.e N (is.get i)).prod
  | [] => by simp
  | i :: is => by
    rw [List.map_cons, List.prod_cons, prod_X_expand B N is, Finset.mul_sum]
    refine Eq.trans ?_ ((Fin.consEquiv (fun _ : Fin (is.length + 1) => Bool)).sum_comp _)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons, if_true, if_false, Bool.false_eq_true, List.length_cons,
      List.get_cons_zero, X]
    simp only [add_mul, smul_mul_assoc, one_mul, mul_smul_comm]
    rw [smul_add, smul_smul, smul_smul, mul_comm _ B, mul_comm _ B⁻¹]
    rfl

end TLCat

namespace Match
variable {K : Type*} [Field K]

/-- The **smoothing diagram of a letter**: `none` is the identity (`A`-smoothing), `some i` is the cap–cup
diagram of `e N i` (`B`-smoothing, `1 ≤ i < N`), paired with the number of loops closed while stacking the cup
over the cap (namely `0`). Out of range it is the identity. -/
noncomputable def letterSmooth : ∀ N : ℕ, Option ℕ → NCDiag N N × ℕ
  | N, none => (did admissible_nc N, 0)
  | n + 2, some (i + 1) =>
    if h : i ≤ n then
      (dcomp admissible_nc ⟨cupP n i, admissible_nc.cup n i h⟩ ⟨capP n i, admissible_nc.cap n i h⟩,
        nloops (cupP n i) (capP n i))
    else (did admissible_nc (n + 2), 0)
  | N, _ => (did admissible_nc N, 0)

/-- The **smoothing diagram of a word of letters**: the stacked diagram, paired with the number of closed loops
created while stacking (each `dcomp` closes `nloops` loops). -/
noncomputable def wordSmooth (N : ℕ) : List (Option ℕ) → NCDiag N N × ℕ
  | [] => (did admissible_nc N, 0)
  | a :: l =>
    (dcomp admissible_nc (letterSmooth N a).1 (wordSmooth N l).1,
      (letterSmooth N a).2 + (wordSmooth N l).2 + nloops (letterSmooth N a).1.1 (wordSmooth N l).1.1)

/-- The endomorphism of a letter: `1` or `e N i`. -/
noncomputable def letterEnd (δ : K) (N : ℕ) : Option ℕ → (matchCat δ).End N
  | none => 1
  | some i => (matchCat δ).e N i

theorem letterEnd_eq (δ : K) (N : ℕ) (a : Option ℕ) (ha : ∀ i, a = some i → 1 ≤ i ∧ i < N) :
    letterEnd δ N a =
      (δ ^ (letterSmooth N a).2 • Finsupp.single (letterSmooth N a).1 1 : NCDiag N N →₀ K) := by
  rcases a with _ | i
  · have : letterSmooth N none = (did admissible_nc N, 0) := by
      rcases N with _ | _ | n <;> rfl
    rw [this]
    show (1 : (matchCat δ).End N) = (δ ^ 0 • Finsupp.single (did admissible_nc N) 1 : NCDiag N N →₀ K)
    rw [pow_zero, one_smul]; rfl
  · obtain ⟨h1, h2⟩ := ha i rfl
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h : i ≤ n := by omega
    show (matchCat δ).e (n + 2) (i + 1) = _
    rw [(matchCat δ).e_eq n i h]
    simp only [letterSmooth, dif_pos h]
    show compD admissible_nc δ (cupD admissible_nc n i) (capD admissible_nc n i) = _
    rw [cupD_of_le admissible_nc n i h, capD_of_le admissible_nc n i h, compD_single,
      Finsupp.smul_single, smul_eq_mul, one_mul, one_mul, mul_one]

theorem wordSmooth_eq (δ : K) (N : ℕ) : ∀ l : List (Option ℕ), (∀ a ∈ l, ∀ i, a = some i → 1 ≤ i ∧ i < N) →
    (l.map (letterEnd δ N)).prod =
      (δ ^ (wordSmooth N l).2 • Finsupp.single (wordSmooth N l).1 1 : NCDiag N N →₀ K)
  | [], _ => by
    show (1 : (matchCat δ).End N) = (δ ^ 0 • Finsupp.single (did admissible_nc N) 1 : NCDiag N N →₀ K)
    rw [pow_zero, one_smul]; rfl
  | a :: l, h => by
    rw [List.map_cons, List.prod_cons, letterEnd_eq δ N a (h a List.mem_cons_self),
      wordSmooth_eq δ N l fun b hb => h b (List.mem_cons_of_mem _ hb)]
    show compD admissible_nc δ _ _ = _
    simp only [wordSmooth, Finsupp.smul_single, smul_eq_mul, mul_one, compD_single]
    congr 1
    ring

/-- **The closure of a basis diagram times `δ^k`** is `δ^(k + ncl d)`: `k` loops already closed, plus the
`ncl d` loops of the closure of `d`. -/
theorem matchCat_tr_diag (δ : K) {n : ℕ} (d : NCDiag n n) (k : ℕ) :
    (matchCat δ).tr n (δ ^ k • Finsupp.single d 1 : NCDiag n n →₀ K) = δ ^ (k + ncl d.1) := by
  show trD δ n _ = _
  rw [map_smul, trD_single, smul_eq_mul, pow_add, one_mul]

/-- The smoothing of the product `∏ X_{is i}` in state `s`: the `A`-smoothing (identity) where `s i`, the
`B`-smoothing (`e_{is i}`) elsewhere. -/
noncomputable def stateSmooth (N : ℕ) (is : List ℕ) (s : Fin is.length → Bool) : NCDiag N N × ℕ :=
  wordSmooth N (List.ofFn fun i => if s i then none else some (is.get i))

/-- The number of loops of the closed smoothed diagram of state `s`: the loops closed while stacking the
smoothings, plus the loops `ncl` of the closure of the stacked diagram. -/
noncomputable def stateLoops (N : ℕ) (is : List ℕ) (s : Fin is.length → Bool) : ℕ :=
  (stateSmooth N is s).2 + ncl (stateSmooth N is s).1.1

/-- **The Kauffman bracket state sum in the matchings model**, for a product of elementary Kauffman crossings:
`tr (∏ X) = Σ_s B^{#A(s) − #B(s)} δ^{stateLoops s}`, where `stateLoops s` is the number of loops of the closure
of the state-`s` smoothing (`stateSmooth`, built by `dcomp` from the cup–cap diagrams). -/
theorem matchCat_tr_prod_X (δ B : K) (N : ℕ) (is : List ℕ) (his : ∀ i ∈ is, 1 ≤ i ∧ i < N) :
    (matchCat δ).tr N ((is.map ((matchCat δ).X B N)).prod) =
      ∑ s, (∏ i, if s i then B else B⁻¹) * δ ^ stateLoops N is s := by
  rw [TLCat.prod_X_expand, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw : (List.ofFn fun i => if s i then (1 : (matchCat δ).End N) else (matchCat δ).e N (is.get i)) =
      (List.ofFn fun i => if s i then none else some (is.get i)).map (letterEnd δ N) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply]
    split <;> rfl
  have hr : ∀ a ∈ (List.ofFn fun i => if s i then none else some (is.get i)), ∀ j, a = some j →
      1 ≤ j ∧ j < N := by
    intro a ha j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    split at hj
    · cases hj
    · cases hj; exact his _ (List.get_mem is i)
  rw [map_smul, hw, wordSmooth_eq δ N _ hr, matchCat_tr_diag, smul_eq_mul]
  rfl

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.prod_X_expand
#print axioms JonesRec.TLC.Match.matchCat_tr_diag
#print axioms JonesRec.TLC.Match.matchCat_tr_prod_X
