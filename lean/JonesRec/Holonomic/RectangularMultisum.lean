import JonesRec.Holonomic.MultiShiftGenerating
import JonesRec.Holonomic.MultiAction
import JonesRec.Ore.GeneratingWindowBounds

/-! A reusable summation adapter for a proved rectangular k-free source
relation. The bound here is degree in Q, not degree or span in base q. -/
namespace JonesRec.Holonomic
variable {K : Type*} [Field K] {r J L : ℕ}
noncomputable section

/-- Apply exact finite summation and nonzero Taylor extraction to a rectangular
source relation. Compiler-specific theorems discharge `hlocal` from the actual
source presentation; this adapter supplies all reindexing and boundary handling. -/
theorem exists_multisum_recurrence_of_rectangular_relation
    (v : K) (T : Index (r+1) → K) (D : ℕ)
    (c : (Fin J × (Fin r → Fin L)) → Polynomial K)
    (hc : ∃ i, c i ≠ 0) (hdegree : ∀ i, (c i).natDegree ≤ D)
    (hlocal : ∀ n : Index (r+1), ∑ i,
      (c i).eval (v ^ (n 0)) *
        T (n + Fin.cons (i.1.val : ℤ) (fun j => ((i.2 j).val : ℤ))) = 0)
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => T (Fin.cons (n : ℤ) k))) :
    ∃ b : Fin J → Polynomial K, (∃ j, b j ≠ 0) ∧
      (∀ j, (b j).natDegree ≤ D) ∧
      ∀ n : ℕ, ∑ j, (b j).eval (v ^ (n : ℤ)) *
        (∑ᶠ k : Index r, T (Fin.cons ((n+j.val : ℕ) : ℤ) k)) = 0 := by
  classical
  let shift : (Fin r → Fin L) → Index r := fun l j => ((l j).val : ℤ)
  have hinj : Function.Injective shift := by
    intro l m h
    funext j
    apply Fin.ext
    have he : ((l j).val : ℤ) = ((m j).val : ℤ) := congrFun h j
    exact_mod_cast he
  have hsplit : ∀ (n : ℕ) (k : Index r) (j : Fin J) (l : Fin r → Fin L),
      (Fin.cons (n : ℤ) k : Index (r+1)) +
        Fin.cons (j.val : ℤ) (fun z => ((l z).val : ℤ)) =
        Fin.cons ((n+j.val : ℕ) : ℤ) (k + shift l) := by
    intro n k j l
    funext z
    refine Fin.cases ?_ (fun z => ?_) z
    · simp
    · simp [shift]
  obtain ⟨b, hn, hb, hsum⟩ := exists_summed_relation_of_lattice_source r
    (fun n : ℕ => Polynomial.evalRingHom (v ^ (n : ℤ))) shift hinj
    (fun j l => c (j,l)) (JonesRec.Ore.degreeBand K D)
    (fun j l => hdegree (j,l))
    (fun n j k => T (Fin.cons ((n+j.val : ℕ) : ℤ) k))
    (fun n j => hfinite (n+j.val))
    (by obtain ⟨⟨j,l⟩, h⟩ := hc; exact ⟨j,l,h⟩)
    (by
      intro n k
      have h := hlocal (Fin.cons (n : ℤ) k)
      simpa [Fintype.sum_prod_type, hsplit, Polynomial.evalRingHom] using h)
  exact ⟨b, hn, hb, hsum⟩

end
end JonesRec.Holonomic
