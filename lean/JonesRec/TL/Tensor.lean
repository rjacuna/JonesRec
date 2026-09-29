import JonesRec.TL.Cat
import JonesRec.TL.Tensor.Planar
import JonesRec.TL.Tensor.Hom
import JonesRec.TL.Tensor.Trace

/-!
# The tensor model of the Temperley–Lieb category (layer 1, "m strands to n strands")

`tensorCat A hA : TLCat K`, for any `A ≠ 0`: morphisms from `n` to `m` strands are the span of the diagram maps
`(K²)^{⊗n} → (K²)^{⊗m}`, composition is the matrix product, `wr` is `⊗ 1`, the cup and cap are the
Kauffman-bracket tensors, the loop value is `-(A² + A⁻²)` and the closure is the quantum trace. Every axiom is a
theorem of `2 × 2` arithmetic propagated by one sum decomposition (`sum_snoc`); the closure is cyclic because every
diagram map intertwines the pivotal weights. No basis theorem, no normal form and no faithfulness is used here.
Faithfulness is proved separately, in `TL/Faithful.lean`: for every `A ≠ 0`, roots of unity and `δ = 0` included, the
unique TL-functor from the non-crossing matchings model `matchCat (-(A² + A⁻²))` is bijective on every `Hom`, so the
model is isomorphic to the non-crossing Temperley–Lieb category (`tensorIso`). At a root of unity what degenerates is
the closure form (the Jones–Wenzl closures `Δ k` can vanish, so some idempotents stop existing), not the map from
diagrams. Neither fact is needed by `Cat.lean` or by the Jones–Wenzl theory.
-/

namespace JonesRec
namespace TLC
namespace Tensor

variable {K : Type*} [Field K] (A : K)

theorem inter_of_gen (hA : A ≠ 0) {n m : ℕ} {x : M K n m} (hx : Gen A n m x) : Inter A x := by
  induction hx with
  | id n => exact inter_one A n
  | cup n => exact inter_cupEnd A hA n
  | cap n => exact inter_capEnd A hA n
  | wr _ ih => exact inter_wrM A ih
  | comp _ _ ihx ihy => exact inter_mul A ihx ihy

theorem inter_of_mem (hA : A ≠ 0) {n m : ℕ} {x : M K n m} (hx : x ∈ HomS A n m) : Inter A x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact inter_of_gen A hA hx
  | zero => simp [Inter]
  | add x y _ _ hx hy => simp only [Inter] at *; rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
  | smul c x _ hx => simp only [Inter] at *; rw [Matrix.mul_smul, Matrix.smul_mul, hx]

/-- Cyclicity of the closure on the morphisms. -/
theorem qtr_comm (hA : A ≠ 0) {n m : ℕ} (x : M K m n) (y : M K n m) (hy : y ∈ HomS A n m) :
    qtr A n (x * y) = qtr A m (y * x) :=
  qtr_comm_of_inter A x y (inter_of_mem A hA hy)

/-- **The tensor model.** -/
noncomputable def tensorCat (hA : A ≠ 0) : TLCat K where
  Hom n m := HomS A n m
  comp x y := ⟨x.1 * y.1, mul_mem_HomS A x.2 y.2⟩
  id n := ⟨1, one_mem A n⟩
  wr x := ⟨wrM x.1, wrM_mem_HomS A x.2⟩
  cup n i := ⟨cupP A n i, cupP_mem A n i⟩
  cap n i := ⟨capP A n i, capP_mem A n i⟩
  δ := loopVal A
  tr n := (qtr A n).comp (HomS A n n).subtype
  comp_assoc x y z := Subtype.ext (Matrix.mul_assoc _ _ _)
  id_comp x := Subtype.ext (Matrix.one_mul _)
  comp_id x := Subtype.ext (Matrix.mul_one _)
  comp_add_left x y z := Subtype.ext (Matrix.add_mul _ _ _)
  comp_add_right x y z := Subtype.ext (Matrix.mul_add _ _ _)
  comp_smul_left c x z := Subtype.ext (Matrix.smul_mul _ _ _)
  comp_smul_right c x z := Subtype.ext (Matrix.mul_smul _ _ _)
  wr_comp x y := Subtype.ext (wrM_mul _ _)
  wr_id n := Subtype.ext (wrM_one n)
  wr_add x y := Subtype.ext (wrM_add _ _)
  wr_smul c x := Subtype.ext (wrM_smul _ _)
  wr_cup n i h := Subtype.ext (cupP_succ_of_le A n i h).symm
  wr_cap n i h := Subtype.ext (capP_succ_of_le A n i h).symm
  loop n i h := Subtype.ext (loop A n i h)
  zig n i h := Subtype.ext (zig A hA n i h)
  zag n i h := Subtype.ext (zag A hA n i h)
  cap_cap n i k h := Subtype.ext (cap_cap A n i k h)
  cup_cup n i k h := Subtype.ext (cup_cup A n i k h)
  cap_cup n i k h := Subtype.ext (cap_cup A n i k h)
  cup_cap n i k h := Subtype.ext (cup_cap A n i k h)
  tr_comp x y := qtr_comm A hA x.1 y.1 y.2
  tr_zero := qtr_zero_one A
  tr_wr n x := qtr_wrM A n x.1
  tr_wr_e n x := by
    show qtr A (n + 2) (wrM x.1 * (cupP A n n * capP A n n)) = qtr A (n + 1) x.1
    rw [cupP_self, capP_self]; exact qtr_wr_e A hA n x.1

/-- The loop value in the engine's variable, the form `JW.Δ_eq_loop` uses. -/
theorem loopVal_eq_zpow : loopVal A = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) := by
  rw [loopVal, zpow_neg, zpow_ofNat, inv_pow]

theorem tensorCat_δ (hA : A ≠ 0) : (tensorCat A hA).δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) := loopVal_eq_zpow A

theorem tensorCat_tr_apply (hA : A ≠ 0) (n : ℕ) (x : (tensorCat A hA).Hom n n) :
    (tensorCat A hA).tr n x = ∑ f, w A n f * x.1 f f := qtr_apply A n x.1

/-- The Jones–Wenzl theory of `Cat.lean` applies to the model as it stands. -/
example (hA : A ≠ 0) (n m : ℕ) (hδ : (tensorCat A hA).δ ≠ 0) (hm : m ≤ n) (hΔ : JW.Good ((tensorCat A hA).tl n) m) :
    (tensorCat A hA).tr n ((tensorCat A hA).f n m) = (tensorCat A hA).δ ^ (n - m) * JW.Δ (tensorCat A hA).δ m :=
  (tensorCat A hA).tr_f n m hδ hm hΔ

/-! ### The model is not degenerate -/

/-- The cup is not zero: its `(01, ∅)` entry is `A`. -/
theorem cupEnd_ne_zero (hA : A ≠ 0) (n : ℕ) : cupEnd A n ≠ 0 := by
  intro h
  have := congrFun (congrFun h (Fin.snoc (Fin.snoc (fun _ => 0) 0) 1)) (fun _ => 0)
  simp [cupEnd_snoc, U] at this
  exact hA this

/-- The cap–cup on two strands is not a scalar: its `(00, 00)` entry is `0` and its `(01, 01)` entry is `-A²`. -/
theorem e_two_not_scalar (hA : A ≠ 0) (c : K) : cupEnd A 0 * capEnd A 0 ≠ c • (1 : M K 2 2) := by
  intro h
  have h00 := congrFun (congrFun h (Fin.snoc (Fin.snoc (fun _ => 0) 0) 0)) (Fin.snoc (Fin.snoc (fun _ => 0) 0) 0)
  have h01 := congrFun (congrFun h (Fin.snoc (Fin.snoc (fun _ => 0) 0) 1)) (Fin.snoc (Fin.snoc (fun _ => 0) 0) 1)
  simp [cupEnd_mul_capEnd_snoc, U, C] at h00 h01
  rw [← h00] at h01
  exact hA (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination -h01))

end Tensor
end TLC
end JonesRec

#print axioms JonesRec.TLC.Tensor.tensorCat
#print axioms JonesRec.TLC.Tensor.e_two_not_scalar
