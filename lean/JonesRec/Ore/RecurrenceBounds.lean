import JonesRec.Ore.ZeroWindow

/-! Quantitative propagation from existential recurrence bounds.
The presentation-to-bounds producer is a separate obligation. No recurrence
coefficients are required as executable input to the window length. -/
namespace JonesRec.Ore

/-- Bounds on a recurrence of `u`, without selecting its coefficients. -/
def HasRecurrenceBounds {K : Type*} [Field K]
    (u : ℕ → K) (onset B d : ℕ) : Prop :=
  ∃ r ≤ d, ∃ a : ℕ → ℕ → K,
    (∀ n, onset ≤ n → ∑ i ∈ Finset.range (r + 1), a i n * u (n + i) = 0) ∧
    (∀ n, B < n → a r n ≠ 0)

/-- A sufficient initial prefix. Includes singularities and recurrence onset. -/
def recurrenceWindow (onset B d : ℕ) : ℕ := max onset (B + 1) + d

theorem zero_of_recurrence_bounds {K : Type*} [Field K]
    {u : ℕ → K} {onset B d : ℕ}
    (hb : HasRecurrenceBounds u onset B d)
    (hw : ∀ n < recurrenceWindow onset B d, u n = 0) :
    ∀ n, u n = 0 := by
  obtain ⟨r, hrd, a, hrec, hlc⟩ := hb
  apply zero_of_window_and_prefix u r (max onset (B + 1)) a
  · intro n hn
    exact hrec n (le_trans (le_max_left _ _) hn)
  · intro n hn
    exact hlc n (by have := le_max_right onset (B + 1); omega)
  · intro j hj
    apply hw
    unfold recurrenceWindow
    omega
  · intro n hn
    apply hw
    unfold recurrenceWindow
    omega

theorem zero_iff_zero_recurrence_window {K : Type*} [Field K]
    {u : ℕ → K} {onset B d : ℕ} (hb : HasRecurrenceBounds u onset B d) :
    (∀ n, u n = 0) ↔ (∀ n < recurrenceWindow onset B d, u n = 0) :=
  ⟨fun h n _ => h n, zero_of_recurrence_bounds hb⟩

/-- When the recurrence holds from zero, the familiar `B + d + 1` suffices. -/
theorem zero_of_B_add_d_add_one {K : Type*} [Field K]
    {u : ℕ → K} {B d : ℕ} (hb : HasRecurrenceBounds u 0 B d)
    (hw : ∀ n < B + d + 1, u n = 0) : ∀ n, u n = 0 := by
  apply zero_of_recurrence_bounds hb
  simpa [recurrenceWindow, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw

end JonesRec.Ore
