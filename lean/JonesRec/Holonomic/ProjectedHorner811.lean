import JonesRec.Holonomic.ProjectedCertificate811

/-! A combined raw readout needs thirteen selected pullbacks, rather than
fourteen separately expanded shift rows. Each pullback is an independent
identity of actual finite sources, with all its true faces retained. -/
namespace JonesRec.Holonomic.ProjectedHorner811
open ProjectedCertificate811 JonesRec.Ore.Check.Ann
open scoped Matrix BigOperators
noncomputable section

/-- Backward Horner assembly for the unchanged fourteen raw coefficients.
The hypotheses are local functional identities, not vanishing assertions.
In particular the terminal and intermediate functionals may be nonzero. -/
theorem raw_readout_from_horner (c : Data) (n : ℕ)
    (a : ℕ → Scalar) (rows : ℕ → SourceIndex → Scalar)
    (hcoeff : ∀ i : Fin 14, a i.val = A811StoredOperator.clearedCoefficient
      (A811StoredBraidAction.formalV^2) ((A811StoredBraidAction.formalV^n)^2) i)
    (hstep : ∀ i : ℕ, i < 13 →
      dotProduct (rows i) (source c (n+i)) =
        a i * source c (n+i) 0 + dotProduct (rows (i+1)) (source c (n+i+1)))
    (htail : dotProduct (rows 13) (source c (n+13)) =
      a 13 * source c (n+13) 0) :
    A811StoredSourceAction.finiteClearedAction A811StoredBraidAction.formalV n =
      dotProduct (rows 0) (source c n) := by
  let f : ℕ → Scalar := fun i => a i * source c (n+i) 0
  let h : ℕ → Scalar := fun i => dotProduct (rows i) (source c (n+i))
  have hlocal (i : ℕ) (hi : i < 13) : h i = f i + h (i+1) := by
    simpa only [h, f, Nat.add_assoc] using hstep i hi
  have hlast : h 13 = f 13 := htail
  have hpartial : ∀ t : ℕ, t ≤ 13 →
      (∑ i ∈ Finset.range t, f i) = h 0 - h t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [Finset.sum_range_succ, ih (by omega)]
      have hh := hlocal t (by omega)
      rw [hh]
      ring
  have hsum : A811StoredSourceAction.finiteClearedAction
      A811StoredBraidAction.formalV n = ∑ i ∈ Finset.range 14, f i := by
    unfold A811StoredSourceAction.finiteClearedAction
    simp_rw [← ActualMomentSource811.physical_readout c.frameRows c.futureRows,
      ← hcoeff]
    exact Fin.sum_univ_eq_sum_range f 14
  rw [hsum, show 14 = 13+1 by rfl, Finset.sum_range_succ,
    hpartial 13 (by omega), ← hlast]
  simp only [sub_add_cancel, h, Nat.add_zero]

#print axioms raw_readout_from_horner
end
end JonesRec.Holonomic.ProjectedHorner811
