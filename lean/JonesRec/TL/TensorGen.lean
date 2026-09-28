import JonesRec.TL.Words
import JonesRec.TL.Tensor

/-!
# The tensor model is generated

In the tensor model `tensorCat A hA` every morphism is a linear combination of positional words:
`Tensor.gen_word` (the tensor-side generated morphisms `Tensor.Gen` land in `TLCat.Gen`) and
`Tensor.hom_mem_gen` (`HomS ⊆ Gen`), so `Gen = ⊤` in the tensor model (`Tensor.gen_eq_top`). In particular
the sandwich space `Vsand x n z` of `Trees.lean` is the full `range (sw x n z)` there (not stated in Lean).
-/

namespace JonesRec.TLC.Tensor
variable {K : Type*} [Field K] (A : K)

theorem gen_word (hA : A ≠ 0) {n m : ℕ} {x : M K n m} (hx : Gen A n m x) :
    ∀ h : x ∈ HomS A n m, (⟨x, h⟩ : (tensorCat A hA).Hom n m) ∈ (tensorCat A hA).Gen n m := by
  induction hx with
  | id n => intro h; exact (tensorCat A hA).id_mem_gen n
  | cup n =>
    intro h
    have e : (⟨cupEnd A n, h⟩ : (tensorCat A hA).Hom n (n + 2)) = (tensorCat A hA).cup n n :=
      Subtype.ext (cupP_self A n).symm
    rw [e]; exact (tensorCat A hA).cup_mem_gen n n le_rfl
  | cap n =>
    intro h
    have e : (⟨capEnd A n, h⟩ : (tensorCat A hA).Hom (n + 2) n) = (tensorCat A hA).cap n n :=
      Subtype.ext (capP_self A n).symm
    rw [e]; exact (tensorCat A hA).cap_mem_gen n n le_rfl
  | wr hx ih => intro h; exact (tensorCat A hA).gen_wr (ih (Submodule.subset_span hx))
  | comp hx hy ihx ihy =>
    intro h; exact (tensorCat A hA).gen_comp (ihx (Submodule.subset_span hx)) (ihy (Submodule.subset_span hy))

/-- **`HomS ⊆ generated`**: in the tensor model every morphism is a combination of positional words. -/
theorem hom_mem_gen (hA : A ≠ 0) {n m : ℕ} (x : (tensorCat A hA).Hom n m) : x ∈ (tensorCat A hA).Gen n m := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x hx => exact gen_word A hA hx _
  | zero => exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih => exact Submodule.smul_mem _ c ih

/-- **The tensor model is generated**: `Gen = ⊤`. -/
theorem gen_eq_top (hA : A ≠ 0) (n m : ℕ) : (tensorCat A hA).Gen n m = ⊤ :=
  eq_top_iff.2 fun x _ => hom_mem_gen A hA x

end JonesRec.TLC.Tensor

#print axioms JonesRec.TLC.Tensor.gen_word
#print axioms JonesRec.TLC.Tensor.hom_mem_gen
#print axioms JonesRec.TLC.Tensor.gen_eq_top
