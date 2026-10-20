import JonesRec.SkeinUV.Frontier

/-! Mathematical worker partitioning and finite event-list execution.
These results do not assert termination of external processes, I/O or retries.
The owner can be any total rank assignment, including the production hash mod
positive worker count once that assignment's range has been established. -/
namespace JonesRec.SkeinUV.Frontier
noncomputable section
variable {S T K : Type*} [Semiring K]

def partition {n : ℕ} (owner : S → Fin n) (rank : Fin n) (f : S →₀ K) : S →₀ K := by
  classical
  exact f.filter (fun s => owner s = rank)

theorem partition_sum {n : ℕ} (owner : S → Fin n) (f : S →₀ K) :
    ∑ rank, partition owner rank f = f := by
  classical
  ext s
  simp [partition, Finsupp.filter_apply]

theorem distributed_step {n : ℕ} (owner : S → Fin n) (kernel : S → T →₀ K)
    (f : S →₀ K) :
    ∑ rank, step kernel (partition owner rank f) = step kernel f := by
  rw [← map_sum, partition_sum]

/-- Structural recursion exposes the finite event count as its decreasing input. -/
def run : List (S → S →₀ K) → (S →₀ K) → (S →₀ K)
  | [], f => f
  | kernel::rest, f => run rest (step kernel f)

theorem run_append (firstSteps remainingSteps : List (S → S →₀ K)) (f : S →₀ K) :
    run (firstSteps++remainingSteps) f = run remainingSteps (run firstSteps f) := by
  induction firstSteps generalizing f with
  | nil => rfl
  | cons kernel firstSteps ih => exact ih (step kernel f)

/-- Reusing a checkpoint is sound when it is bound to the exact completed firstSteps. -/
theorem resume_correct (firstSteps remainingSteps : List (S → S →₀ K)) (f saved : S →₀ K)
    (hsaved : saved = run firstSteps f) : run remainingSteps saved = run (firstSteps++remainingSteps) f := by
  rw [hsaved, run_append]

theorem run_add (events : List (S → S →₀ K)) (f g : S →₀ K) :
    run events (f+g) = run events f + run events g := by
  induction events generalizing f g with
  | nil => rfl
  | cons kernel events ih => simpa only [run, map_add] using ih (step kernel f) (step kernel g)

end
end JonesRec.SkeinUV.Frontier
#print axioms JonesRec.SkeinUV.Frontier.distributed_step
#print axioms JonesRec.SkeinUV.Frontier.resume_correct
