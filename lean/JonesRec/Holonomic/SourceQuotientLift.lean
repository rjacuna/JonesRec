import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
Composition of a verified quotient transport with its physical source readout.
The correction is a first-axis flux, not a discarded source coordinate.
Coefficient rows are constant along that axis; applications must preserve this
independence when evaluating the two endpoints of the correction.
-/
namespace JonesRec.Holonomic.SourceQuotientLift

open Matrix
variable {K ι κ : Type*} [Ring K] [Fintype ι] [Fintype κ]

/-- A checked local quotient law lifts to the full source coefficient row. -/
theorem coefficient_difference
    (B BNext F FNext : Matrix ι κ K)
    (M MFirst : Matrix κ κ K) (T : Matrix ι ι K)
    (c cNext : ι → K)
    (hsource : BNext * M = T * B + (FNext * MFirst - F)) :
    (cNext ᵥ* BNext) ᵥ* M - c ᵥ* B =
      (cNext ᵥ* T - c) ᵥ* B +
        ((cNext ᵥ* FNext) ᵥ* MFirst - cNext ᵥ* F) := by
  simp only [vecMul_vecMul, hsource, vecMul_add, vecMul_sub, sub_vecMul]
  abel

/-- The same lift evaluated on actual source states.  The first-axis state
transport supplies only the endpoint of the explicit correction flux. -/
theorem source_difference
    (B BNext F FNext : Matrix ι κ K)
    (M MFirst : Matrix κ κ K) (T : Matrix ι ι K)
    (c cNext : ι → K) (s sNext sFirst : κ → K)
    (hsource : BNext * M = T * B + (FNext * MFirst - F))
    (hnext : sNext = M *ᵥ s) (hfirst : sFirst = MFirst *ᵥ s) :
    (cNext ᵥ* BNext) ⬝ᵥ sNext - (c ᵥ* B) ⬝ᵥ s =
      ((cNext ᵥ* T - c) ᵥ* B) ⬝ᵥ s +
        ((cNext ᵥ* FNext) ⬝ᵥ sFirst - (cNext ᵥ* F) ⬝ᵥ s) := by
  rw [hnext, hfirst, dotProduct_mulVec, dotProduct_mulVec]
  rw [← sub_dotProduct, coefficient_difference B BNext F FNext M MFirst T c cNext hsource]
  rw [add_dotProduct, sub_dotProduct]

/-- Coefficients depending on another index are deliberately constant in `x`.
Thus the local correction is the difference of a single physical first-axis
flux function, including at the two endpoints used for summation. -/
theorem first_axis_flux
    (c : ι → K) (F : ℕ → Matrix ι κ K)
    (s : ℕ → κ → K) (M : ℕ → Matrix κ κ K) (x : ℕ)
    (hfirst : s (x + 1) = M x *ᵥ s x) :
    (((c ᵥ* F (x + 1)) ᵥ* M x) - c ᵥ* F x) ⬝ᵥ s x =
      (c ᵥ* F (x + 1)) ⬝ᵥ s (x + 1) - (c ᵥ* F x) ⬝ᵥ s x := by
  rw [hfirst, dotProduct_mulVec, sub_dotProduct]

section ColorIteration
variable [DecidableEq ι]

/-- Later color transports multiply on the left, as in the actual source. -/
def colorProduct (T : ℕ → Matrix ι ι K) (n : ℕ) : ℕ → Matrix ι ι K
  | 0 => 1
  | r + 1 => T (n + r) * colorProduct T n r

/-- A circuit retaining the first-axis correction of every color step. -/
def colorFlux (T : ℕ → Matrix ι ι K) (f : ℕ → ℕ → ι → K)
    (n : ℕ) : ℕ → ℕ → ι → K
  | 0, _ => 0
  | r + 1, x => T (n + r) *ᵥ colorFlux T f n r x + f (n + r) x

/-- Iterating verified local source laws preserves every correction.  This
avoids expansion of long rational color products.  `T` has no first-index
argument, so its independence of that index is part of the interface. -/
theorem color_iteration (T : ℕ → Matrix ι ι K)
    (f z : ℕ → ℕ → ι → K) (n r x : ℕ)
    (hstep : ∀ j < r, z (n + (j + 1)) x = T (n + j) *ᵥ z (n + j) x +
      (f (n + j) (x + 1) - f (n + j) x)) :
    z (n + r) x = colorProduct T n r *ᵥ z n x +
      (colorFlux T f n r (x + 1) - colorFlux T f n r x) := by
  induction r with
  | zero => simp [colorProduct, colorFlux]
  | succ r ih =>
    have hprev : ∀ j < r, z (n + (j + 1)) x = T (n + j) *ᵥ z (n + j) x +
        (f (n + j) (x + 1) - f (n + j) x) :=
      fun j hj => hstep j (Nat.lt_trans hj (Nat.lt_succ_self r))
    rw [hstep r (Nat.lt_succ_self r), ih hprev]
    simp only [colorProduct, colorFlux, mulVec_add, mulVec_sub, mulVec_mulVec]
    abel

end ColorIteration

#print axioms coefficient_difference
#print axioms source_difference
#print axioms first_axis_flux
#print axioms color_iteration

end JonesRec.Holonomic.SourceQuotientLift
