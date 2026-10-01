import JonesRec.Holonomic.ReciprocalRelation
import JonesRec.Holonomic.MultiShiftGenerating
import JonesRec.Ore.GeneratingWindowBounds

/-! Genuine scalar recurrences for finite reciprocal-factorial multisums.
The coefficients have a bound in the external variable Q. This is not a
bound on their q-span when the coefficient field contains a symbolic q. -/
namespace JonesRec.Holonomic.ReciprocalProduct
variable {K α : Type*} [Field K] {r : ℕ}
noncomputable section

/-- Degree budget in the external multiplication variable Q, inherited from
the cleared source matrix and preserved under generating extraction. -/
def relationQDegreeBound (I : Finset α) (a : α → AffineIndex (r+1)) : ℕ :=
  (relationExternalCount I a * relationInternalCount I a ^ r) *
    (slopeComplexity I a * relationExternalCount I a +
      slopeComplexity I a * relationInternalCount I a)

/-- Sum the actual reciprocal-factorial source over its internal lattice. -/
def multisum (v : K) (I : Finset α) (a : α → AffineIndex (r+1)) (n : ℕ) : K :=
  ∑ᶠ k : Index r, source v I a (Fin.cons (n : ℤ) k)

/-- The source presentation and actual finite support imply a nonzero scalar
recurrence. Neither a local source relation nor a recurrence for the sum is a
premise. The external E-order is strictly below `relationExternalCount`. -/
theorem exists_multisum_recurrence
    (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex (r+1))
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source v I a (Fin.cons (n : ℤ) k))) :
    ∃ b : Fin (relationExternalCount I a) → Polynomial K,
      (∃ j, b j ≠ 0) ∧
      (∀ j, (b j).natDegree ≤ relationQDegreeBound I a) ∧
      ∀ n : ℕ, ∑ j, (b j).eval (v ^ (n : ℤ)) * multisum v I a (n+j.val) = 0 := by
  classical
  obtain ⟨c, hc, hb, hlocal⟩ := exists_kFree_relation v hv hd hq I a
  let shift : (Fin r → Fin (relationInternalCount I a)) → Index r :=
    fun l j => ((l j).val : ℤ)
  have hinj : Function.Injective shift := by
    intro l m h
    funext j
    apply Fin.ext
    have he : ((l j).val : ℤ) = ((m j).val : ℤ) := congrFun h j
    exact_mod_cast he
  have hsplit : ∀ (n : ℕ) (k : Index r) (j : Fin (relationExternalCount I a))
      (l : Fin r → Fin (relationInternalCount I a)),
      Fin.cons (n : ℤ) k + relationShift I a (j,l) =
        Fin.cons ((n+j.val : ℕ) : ℤ) (k + shift l) := by
    intro n k j l
    funext z
    refine Fin.cases ?_ (fun z => ?_) z
    · simp [relationShift]
    · simp [relationShift, shift]
  obtain ⟨b, hn, hdegree, hsum⟩ := exists_summed_relation_of_lattice_source r
    (fun n : ℕ => Polynomial.evalRingHom (v ^ (n : ℤ))) shift hinj
    (fun j l => c (j,l)) (JonesRec.Ore.degreeBand K (relationQDegreeBound I a))
    (fun j l => hb (j,l))
    (fun n j k => source v I a (Fin.cons ((n+j.val : ℕ) : ℤ) k))
    (fun n j => hfinite (n+j.val))
    (by obtain ⟨⟨j,l⟩, h⟩ := hc; exact ⟨j,l,h⟩)
    (by
      intro n k
      have h := hlocal (Fin.cons (n : ℤ) k)
      simpa [Fintype.sum_prod_type, hsplit, Polynomial.evalRingHom] using h)
  exact ⟨b, hn, hdegree, hsum⟩

end
end JonesRec.Holonomic.ReciprocalProduct
