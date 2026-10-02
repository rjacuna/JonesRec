import JonesRec.Holonomic.FiniteSummation
import JonesRec.Ore.PolyAction

/-! Certificate assembly for arbitrary finite-dimensional lattice sources.
The source identity, finite supports and pointwise divergence must be proved
from the sequence presentation. No annihilation or recurrence premise occurs.
Support must include the flux itself: summand support alone is insufficient. -/
namespace JonesRec.Ore.FiniteSumCertificate
open JonesRec.Holonomic
variable {K : Type*} [Field K] {r : ℕ} {ι : Type*}

/-- A source-derived finite-support divergence certifies the actual candidate
operator at every index. This handles any number of summation variables and
certificate directions, without assuming q-holonomicity or guessed zeros. -/
theorem annihilates (q : K) (G : PolyAction.Op K) (d : ℕ)
    (horder : ∀ t ∈ G, t.1 ≤ d) (F : ℕ → K) (source : ℕ → Seq r K)
    (hsource : ∀ n, F n = ∑ᶠ k, source n k)
    (hfinite : ∀ n, Function.HasFiniteSupport (source n))
    (I : Finset ι) (flux : ℕ → ι → Seq r K) (step : ι → Index r)
    (hflux : ∀ n j, j ∈ I → Function.HasFiniteSupport (flux n j))
    (hlocal : ∀ n k,
      (∑ i ∈ Finset.range (d+1), PolyAction.coefficient q G i n*source (n+i) k) =
        ∑ j ∈ I, (flux n j (k+step j)-flux n j k)) :
    ∀ n, PolyAction.act q G F n=0 := by
  intro n
  rw [PolyAction.act_eq_sum q G d horder]
  simp_rw [hsource]
  exact relation_of_finiteSupport_divergence (Finset.range (d+1)) I
    (fun i => PolyAction.coefficient q G i n) (fun i => source (n+i))
    (flux n) step (fun i _ => hfinite (n+i)) (hflux n) (hlocal n)

#print axioms annihilates
end JonesRec.Ore.FiniteSumCertificate
