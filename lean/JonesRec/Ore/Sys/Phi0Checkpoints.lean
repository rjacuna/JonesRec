import JonesRec.Ore.Native.Phi0Div

/-! Saved quotient-algebra states can replace whole-window recomputation.
Every transition and every actual source reduction remains a proof obligation. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys JonesRec.Ore.DCurv

section Ring
variable {R : Type*} [CommRing R]

theorem phi0L_eq_checkpoints (M : List R) (e n w : ℕ)
    (csOf : ℕ → List (List R)) (stages : ℕ → List (List (List R)))
    (h0 : stages 0 = idP n)
    (hstep : ∀ m < w, c0Step M e n (csOf m) (stages m) = stages (m+1)) :
    ∀ m, m ≤ w → phi0L M e n csOf m = stages m := by
  intro m
  induction m with
  | zero => intro _; exact h0.symm
  | succ m ih =>
    intro hm
    rw [phi0L, ih (by omega)]
    exact hstep m (by omega)

/-- A bounded row check suffices to assemble a complete matrix checkpoint. -/
theorem c0Step_eq_of_rows (M : List R) (e n : ℕ) (cs : List (List R))
    (P Q : List (List (List R))) (hlen : P.length = Q.length)
    (hrow : ∀ i < P.length, c0Row M e n cs (P.getD i []) = Q.getD i []) :
    c0Step M e n cs P = Q := by
  apply List.ext_getElem
  · simpa only [c0Step, List.length_map] using hlen
  · intro i hi hq
    have hp : i < P.length := by simpa only [c0Step, List.length_map] using hi
    simpa only [c0Step, List.getElem_map, List.getD_eq_getElem _ _ hp,
      List.getD_eq_getElem _ _ hq] using hrow i hp
end Ring

section Field
variable {k : Type*} [Field k] {M : List k} {e : ℕ}

theorem dvd_Phi0_of_checkpoint_zero (hM : MonicL M e)
    (rb : ℕ → k[X]) (n : ℕ) (a : k) (w : ℕ)
    (csOf : ℕ → List (List k)) (stages : ℕ → List (List (List k)))
    (hcs : ∀ m < w, ∀ i ≤ n, phiM M ((csOf m).getD i []) =
      Ideal.Quotient.mk _ ((rb i).comp (C (a^m) * X)))
    (h0 : stages 0 = idP n)
    (hstep : ∀ m < w, c0Step M e n (csOf m) (stages m) = stages (m+1))
    (hz : ∀ row ∈ stages w, ∀ ent ∈ row, ∀ c ∈ ent, c = 0) :
    ∀ i j, polyL M ∣ Phi0 rb n a w i j := by
  apply dvd_Phi0_of_zero hM rb n a w csOf hcs
  rw [phi0L_eq_checkpoints M e n w csOf stages h0 hstep w le_rfl]
  exact hz
end Field

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.phi0L_eq_checkpoints
#print axioms JonesRec.Ore.Native.c0Step_eq_of_rows
#print axioms JonesRec.Ore.Native.dvd_Phi0_of_checkpoint_zero
