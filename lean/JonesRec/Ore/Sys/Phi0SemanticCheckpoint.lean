import JonesRec.Ore.Sys.Phi0Checkpoints

/-! A checked prefix of source reductions and matrix transitions represents
an actual polynomial companion product, without requiring a terminal zero. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys JonesRec.Ore.DCurv
variable {k : Type*} [Field k] {M : List k} {e : ℕ}

theorem toMatQ_phi0L_of_actual_sources (hM : MonicL M e)
    (rb : ℕ → k[X]) (n : ℕ) (a : k) (w : ℕ)
    (csOf : ℕ → List (List k))
    (hcs : ∀ m < w, ∀ i ≤ n, phiM M ((csOf m).getD i []) =
      Ideal.Quotient.mk _ ((rb i).comp (C (a^m) * X))) :
    toMatQ M n (phi0L M e n csOf w) =
      (Phi0 rb n a w).map (Ideal.Quotient.mk (Ideal.span {polyL M})) := by
  rw [toMatQ_phi0L hM, Phi0_map_prod rb n a w]
  exact congrArg (fun L => List.prod L)
    (congrArg List.ofFn (funext fun i => c0Q_eq rb n a i (csOf i) (hcs i i.isLt)))

theorem actual_Phi0_of_checkpoints (hM : MonicL M e)
    (rb : ℕ → k[X]) (n : ℕ) (a : k) (w : ℕ)
    (csOf : ℕ → List (List k)) (stages : ℕ → List (List (List k)))
    (hcs : ∀ m < w, ∀ i ≤ n, phiM M ((csOf m).getD i []) =
      Ideal.Quotient.mk _ ((rb i).comp (C (a^m) * X)))
    (h0 : stages 0 = idP n)
    (hstep : ∀ m < w, c0Step M e n (csOf m) (stages m) = stages (m+1)) :
    toMatQ M n (stages w) =
      (Phi0 rb n a w).map (Ideal.Quotient.mk (Ideal.span {polyL M})) := by
  rw [← phi0L_eq_checkpoints M e n w csOf stages h0 hstep w le_rfl]
  exact toMatQ_phi0L_of_actual_sources hM rb n a w csOf hcs
end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.toMatQ_phi0L_of_actual_sources
#print axioms JonesRec.Ore.Native.actual_Phi0_of_checkpoints
