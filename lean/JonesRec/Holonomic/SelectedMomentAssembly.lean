import JonesRec.Holonomic.QuotientRangeAssembly

/-! Algebra for summing selected source moments with a contracted terminal.

The local coefficient identity and actual source shifts are separate inputs
to the algebraic lemma. Applications must prove both from the presentation.
The terminal identity retains the contracted endpoint; it does not evaluate
an individual rational factor at a pole or discard a newly created source.
These finite identities do not assert annihilation or infer it from samples.
-/
namespace JonesRec.Holonomic.SelectedMomentAssembly
open scoped Matrix BigOperators

section Matrix
variable {K ι κ : Type*} [Ring K] [Fintype ι] [Fintype κ]

/-- Evaluate a literal moment/primitive identity on actual shifted sources. -/
theorem local_source (B BNext F FNext : Matrix ι κ K)
    (M MFirst : Matrix κ κ K) (T : Matrix ι ι K)
    (s sNext sFirst : κ → K)
    (hcoeff : BNext * M = T * B + (FNext * MFirst - F))
    (hnext : sNext = M *ᵥ s) (hfirst : sFirst = MFirst *ᵥ s) :
    BNext *ᵥ sNext = T *ᵥ (B *ᵥ s) + (FNext *ᵥ sFirst - F *ᵥ s) := by
  rw [hnext, hfirst]
  simpa only [Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec] using
    congrArg (fun A : Matrix ι κ K => A *ᵥ s) hcoeff

end Matrix

section FiniteRange
variable {V : Type*} [AddCommGroup V]

/-- Sum a strict interior and its separately proved, contracted terminal.
The interior flux at `n` cancels with the terminal identity. The final upper
and lower contributions both survive, including when the interior is empty.
No shift law at the singular terminal index is needed by this summation. -/
theorem contracted_terminal (T : V →+ V) (old next flux : ℕ → V)
    (upper : V) (n : ℕ)
    (hlocal : ∀ k < n, next k = T (old k) + (flux (k + 1) - flux k))
    (hterminal : next n = T (old n) + (upper - flux n)) :
    (∑ k ∈ Finset.range (n + 1), next k) =
      T (∑ k ∈ Finset.range (n + 1), old k) + (upper - flux 0) := by
  have hsum : (∑ k ∈ Finset.range n, next k) =
      T (∑ k ∈ Finset.range n, old k) + (flux n - flux 0) := by
    simpa using QuotientRangeAssembly.fixed_range T old next flux (fun _ => 0) n
      (fun k hk => by simpa using hlocal k hk)
  rw [Finset.sum_range_succ, hsum, hterminal, Finset.sum_range_succ, map_add]
  abel

end FiniteRange

#print axioms local_source
#print axioms contracted_terminal
end JonesRec.Holonomic.SelectedMomentAssembly
