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

/-- A quotient certificate in the remaining two directions lifts to three
physical fluxes. The first-axis flux includes every quotient correction and
the correction of the target itself, with their required signs. -/
theorem divergence_lift
    (B B2Next B3Next F2 F2Next F3 F3Next : Matrix ι κ K)
    (MFirst M2 M3 : Matrix κ κ K) (T2 T3 : Matrix ι ι K)
    (target c2 c2Next c3 c3Next : ι → K) (a g gNext : κ → K)
    (h2 : B2Next * M2 = T2 * B + (F2Next * MFirst - F2))
    (h3 : B3Next * M3 = T3 * B + (F3Next * MFirst - F3))
    (htarget : a = target ᵥ* B + (gNext ᵥ* MFirst - g))
    (hchart : target = (c2Next ᵥ* T2 - c2) + (c3Next ᵥ* T3 - c3)) :
    a =
      ((gNext - c2Next ᵥ* F2Next - c3Next ᵥ* F3Next) ᵥ* MFirst -
        (g - c2Next ᵥ* F2 - c3Next ᵥ* F3)) +
      ((c2Next ᵥ* B2Next) ᵥ* M2 - c2 ᵥ* B) +
      ((c3Next ᵥ* B3Next) ᵥ* M3 - c3 ᵥ* B) := by
  rw [htarget, hchart, add_vecMul]
  rw [coefficient_difference B B2Next F2 F2Next M2 MFirst T2 c2 c2Next h2,
    coefficient_difference B B3Next F3 F3Next M3 MFirst T3 c3 c3Next h3]
  simp only [sub_vecMul]
  abel

section ColorIteration
variable [DecidableEq ι]

/-- An invariant set of quotient readouts may be restricted only after every
outgoing coefficient and the initial row support have been verified. -/
theorem row_support_vecMul (S : Finset ι) (c : ι → K) (T : Matrix ι ι K)
    (hc : ∀ i ∉ S, c i = 0)
    (hT : ∀ i ∈ S, ∀ j ∉ S, T i j = 0) :
    ∀ j ∉ S, (c ᵥ* T) j = 0 := by
  intro j hj
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · simp [hT i hi j hj]
  · simp [hc i hi]

/-- The support assertion is preserved through any ordered finite product. -/
theorem row_support_product (S : Finset ι) (c : ι → K)
    (Ts : List (Matrix ι ι K)) (hc : ∀ i ∉ S, c i = 0)
    (hTs : ∀ T ∈ Ts, ∀ i ∈ S, ∀ j ∉ S, T i j = 0) :
    ∀ j ∉ S, (c ᵥ* Ts.prod) j = 0 := by
  induction Ts generalizing c with
  | nil => simpa using hc
  | cons T Ts ih =>
    rw [List.prod_cons, ← vecMul_vecMul]
    apply ih
    · exact row_support_vecMul S c T hc (hTs T (by simp))
    · intro M hM
      exact hTs M (by simp [hM])

omit [DecidableEq ι] in
/-- Removing zero coefficients changes neither the physical source readout
nor its value, including physical states outside the retained quotient set. -/
theorem readout_restrict (S : Finset ι) (c z : ι → K)
    (hc : ∀ i ∉ S, c i = 0) :
    c ⬝ᵥ z = ∑ i ∈ S, c i * z i := by
  change (∑ i, c i * z i) = ∑ i ∈ S, c i * z i
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro i _ hi
  simp [hc i hi]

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
#print axioms divergence_lift
#print axioms color_iteration
#print axioms row_support_vecMul
#print axioms row_support_product
#print axioms readout_restrict

end JonesRec.Holonomic.SourceQuotientLift
