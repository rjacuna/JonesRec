import JonesRec.Holonomic.PhysicalCoupledRow174811
import JonesRec.Holonomic.PhysicalBornColorDecomposition811

/-! Assemble the actual Jones color step with every old-box flux and genuine
new outer face retained. The only certificate premises are scalar local and
terminal comparisons; no source-color or annihilation premise is supplied. -/
namespace JonesRec.Holonomic.PhysicalJonesColorAssembly811
open PhysicalSecondScalarAssembly811 PhysicalCoupledRow174811
open ThirdCoupledSource811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def readout (v : K) (n : ℕ) (q : ℕ → Fin 130 → K)
    (f : ℕ → ℕ → Fin 44 → K) (u : ℕ → Fin 12 → K) : K :=
  (∑ k3 ∈ Finset.range (n+1),
    dotProduct (colorRow174 v n k3 (q k3) (f k3 0) (u k3)) (actualCoupled174 v n k3)) +
  (∑ k2 ∈ Finset.range (n+1),
    dotProduct (PhysicalBornColorDecomposition811.oldBornRow v n k2) (born3Source v n k2)) +
  dotProduct (PhysicalBornColorDecomposition811.diagonalRow v n) (born3Source v n n)

theorem actual_channel_color (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (q : ℕ → Fin 130 → K)
    (f : ℕ → ℕ → Fin 44 → K) (u : ℕ → Fin 12 → K)
    (hi : ∀ k3, k3≤n → InteriorCoefficient v n k3 (q k3) (f k3))
    (ht : ∀ k3, k3≤n → TerminalCoefficient v n k3 (q k3) (f k3) (u k3)) :
    ChannelNetwork811.channelSource v (n+1)=readout v n q f u := by
  rw [ThirdSourceReadout811.channel_source_readout,Finset.sum_range_succ,
    PhysicalBornColorDecomposition811.actual_next_born]
  unfold readout
  rw [← add_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro k3 hk3
  have h3 : k3≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hk3)
  exact actual_color_row v hv n k3 h3 (q k3) (f k3) (u k3) (hi k3 h3) (ht k3 h3)

/-- This readout is on the actual braid-defined Jones sequence, with its
formal parameter assumptions proved internally. It is not AnnAll. -/
theorem actual_next_jones (n : ℕ) (q : ℕ → Fin 130 → RatFunc ℚ)
    (f : ℕ → ℕ → Fin 44 → RatFunc ℚ) (u : ℕ → Fin 12 → RatFunc ℚ)
    (hi : ∀ k3, k3≤n → InteriorCoefficient formalV n k3 (q k3) (f k3))
    (ht : ∀ k3, k3≤n → TerminalCoefficient formalV n k3 (q k3) (f k3) (u k3)) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+1)=readout formalV n q f u := by
  rw [ChannelNetwork811.jones_channel_source]
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_channel_color formalV TerminalFirstFormalSource811.parameter_transcendental
    n q f u hi ht

/-- Same readout using the original signed diagonal D11 coefficients. -/
def originalReadout (v : K) (n : ℕ) (q : ℕ → Fin 130 → K)
    (f : ℕ → ℕ → Fin 44 → K) (u : ℕ → Fin 12 → K) : K :=
  (∑ k3 ∈ Finset.range (n+1),
    dotProduct (colorRow174 v n k3 (q k3) (f k3 0) (u k3)) (actualCoupled174 v n k3)) +
  (∑ k2 ∈ Finset.range (n+1),
    dotProduct (PhysicalBornColorDecomposition811.oldBornRow v n k2) (born3Source v n k2)) +
  dotProduct (PhysicalBornColorDecomposition811.originalDiagonalRow v n) (born3Source v n n)

theorem original_readout_binding (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (q : ℕ → Fin 130 → K)
    (f : ℕ → ℕ → Fin 44 → K) (u : ℕ → Fin 12 → K) :
    readout v n q f u=originalReadout v n q f u := by
  unfold readout originalReadout
  rw [PhysicalBornColorDecomposition811.original_diagonal_readout v hv n]

/-- Literal bornC11 and D11 rows and actual braid Jones sequence, with every
true finite face included. The local and terminal scalar checks remain explicit. -/
theorem actual_next_jones_original (n : ℕ) (q : ℕ → Fin 130 → RatFunc ℚ)
    (f : ℕ → ℕ → Fin 44 → RatFunc ℚ) (u : ℕ → Fin 12 → RatFunc ℚ)
    (hi : ∀ k3, k3≤n → InteriorCoefficient formalV n k3 (q k3) (f k3))
    (ht : ∀ k3, k3≤n → TerminalCoefficient formalV n k3 (q k3) (f k3) (u k3)) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+1)=originalReadout formalV n q f u := by
  rw [actual_next_jones n q f u hi ht]
  letI := TerminalFirstFormalSource811.parameter_generic
  exact original_readout_binding formalV TerminalFirstFormalSource811.parameter_transcendental n q f u

#print axioms original_readout_binding
#print axioms actual_next_jones_original
#print axioms actual_channel_color
#print axioms actual_next_jones
end
end JonesRec.Holonomic.PhysicalJonesColorAssembly811
