import JonesRec.SkeinUV.Scheduling

/-! Composing locally proved event semantics. A CertifiedStep must carry an
actual local proof; this interface is not evidence that every production cup,
cap and crossing has already been instantiated. -/
namespace JonesRec.SkeinUV.Frontier
noncomputable section
variable {S K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]

def denote (basis : S → M) : (S →₀ K) →ₗ[K] M := Finsupp.linearCombination K basis

theorem step_semantics (basis : S → M) (kernel : S → S →₀ K)
    (action : M →ₗ[K] M) (hlocal : ∀ s, denote basis (kernel s) = action (basis s))
    (f : S →₀ K) : denote basis (step kernel f) = action (denote basis f) := by
  have h : (denote basis).comp (step kernel) = action.comp (denote basis) := by
    apply Finsupp.lhom_ext
    intro s c
    simp only [LinearMap.comp_apply, step, Finsupp.linearCombination_single,
      map_smul]
    simpa only [denote, Finsupp.linearCombination_single, map_smul] using
      congrArg (fun v => c • v) (hlocal s)
  exact LinearMap.congr_fun h f

structure CertifiedStep (basis : S → M) where
  kernel : S → S →₀ K
  action : M →ₗ[K] M
  correct : ∀ s, denote basis (kernel s) = action (basis s)

def execute (basis : S → M) : List (CertifiedStep (K := K) basis) → (S →₀ K) → (S →₀ K)
  | [], f => f
  | ev::rest, f => execute basis rest (step ev.kernel f)

def interpret (basis : S → M) : List (CertifiedStep (K := K) basis) → M → M
  | [], v => v
  | ev::rest, v => interpret basis rest (ev.action v)

theorem execute_correct (basis : S → M) (events : List (CertifiedStep (K := K) basis))
    (f : S →₀ K) : denote basis (execute basis events f) = interpret basis events (denote basis f) := by
  induction events generalizing f with
  | nil => rfl
  | cons ev events ih =>
    change denote basis (execute basis events (step ev.kernel f)) = _
    rw [ih, step_semantics basis ev.kernel ev.action ev.correct]
    rfl

end
end JonesRec.SkeinUV.Frontier
#print axioms JonesRec.SkeinUV.Frontier.step_semantics
#print axioms JonesRec.SkeinUV.Frontier.execute_correct
