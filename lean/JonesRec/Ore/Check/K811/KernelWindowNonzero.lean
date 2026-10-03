import JonesRec.Ore.Check.K811.Window

/-! An independently checked nonzero residual window suffices. The original
13-value rational table interface remains available in Window.lean. A modular
colored-plat evaluator may supply this premise after a proved reduction bridge. -/
namespace JonesRec.Ore.Check.K811
open JonesRec.Ore JonesRec.Ore.ListPoly

theorem Rop_smul_ne_zero_of_window (f : ℕ → LaurentPolynomial ℤ)
    (hAf : PointwiseAnn f) (hwindow : vseq (fAt 2 f) 0 ≠ 0) :
    Rop • (fAt 2 f : Gm ℚ) ≠ 0 := by
  rw [Rop_smul]
  refine germ_ne_zero_of_window (vseq (fAt 2 f)) 1 0
    (fun i N => if i = 0 then ((hornerI c0l (2 ^ N) : ℤ) : ℚ)
      else ((hornerI c1l (2 ^ N) : ℤ) : ℚ))
    (fun N _ => v_rec' _ (spec_rec f hAf) N) (fun N _ => ?_) 0 le_rfl hwindow
  rw [if_pos (rfl : (0 : ℕ) = 0)]
  exact Int.cast_ne_zero.2 (c0_ne_zero N)

end JonesRec.Ore.Check.K811
#print axioms JonesRec.Ore.Check.K811.Rop_smul_ne_zero_of_window
