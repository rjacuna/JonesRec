import JonesRec.Skein.ColoredHopf
import JonesRec.Skein.EncirclingScalar
import JonesRec.TL.EngineFacts

/-! Assemble the actual TL encircling diagram for every positive color.
Quantum-integer nonvanishing is a coefficient guard, not annihilation data.
This module contains no assumed skein eigenvalue or sampled equality. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem unit_channel_sum (n : ℕ) (f : ℕ → K) :
    (∑ c ∈ Finset.range (n + 3),
      if TLCat.Adm (n + 1) 1 c then f c else 0) = f n + f (n + 2) := by
  classical
  let g := fun c => if TLCat.Adm (n + 1) 1 c then f c else 0
  have hsub : ({n, n + 2} : Finset ℕ) ⊆ Finset.range (n + 3) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_range]
    omega
  have hs : ∑ c ∈ ({n, n + 2} : Finset ℕ), g c =
      ∑ c ∈ Finset.range (n + 3), g c := by
    apply Finset.sum_subset hsub
    intro c hc hn
    have hna : ¬ TLCat.Adm (n + 1) 1 c := by
      rw [unit_fusion_channels]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    exact if_neg hna
  change (∑ c ∈ Finset.range (n + 3), g c) = _
  rw [← hs, Finset.sum_pair (by omega : n ≠ n + 2)]
  have h0 : TLCat.Adm (n + 1) 1 n := by unfold TLCat.Adm; omega
  have h2 : TLCat.Adm (n + 1) 1 (n + 2) := by unfold TLCat.Adm; omega
  simp only [g, if_pos h0, if_pos h2]

theorem twist_swap (A : K) (a b c : ℕ) :
    Engine.twist A a b c true = Engine.twist A b a c true := by
  have he : ((c * (c + 2) : ℕ) : ℤ) - ((a * (a + 2) : ℕ) : ℤ) -
      ((b * (b + 2) : ℕ) : ℤ) =
    ((c * (c + 2) : ℕ) : ℤ) - ((b * (b + 2) : ℕ) : ℤ) -
      ((a * (a + 2) : ℕ) : ℤ) := by ring
  unfold Engine.twist
  rw [he, Nat.add_comm a b]

/-- Exact trace of the actual positive-color encircling diagram. -/
theorem encirclingDiagram_trace_positive (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n + 2, JW.Δ T.δ k ≠ 0)
    (hθ : ∀ c, TLCat.Adm (n + 1) 1 c → T.θg (n + 1) 1 c ≠ 0) :
    T.tr (n + 1) (encirclingDiagram T A (n + 1)) =
      -Engine.casimir A (n + 1) * Engine.loop A (n + 1) := by
  rw [encirclingDiagram_trace]
  have hs := double_cross_fusion_trace_admissible T A hA hδ hδ0 (n + 1) 1
    (fun k hk => hΔ k (by omega)) hθ
  simp only [show n + 1 + 1 = n + 2 by omega,
    show n + 2 + 1 = n + 3 by omega] at hs
  rw [hs, unit_channel_sum]
  rw [twist_swap A 1 (n + 1) n, twist_swap A 1 (n + 1) (n + 2)]
  rw [Δ_eq_loop' A hA h4 hδ n, Δ_eq_loop' A hA h4 hδ (n + 2)]
  have hh := hopf_channel_scalar A hA n
  simpa only [pow_two, add_comm] using hh

/-- The theta guard follows from independently checkable coefficient guards. -/
theorem mixed_theta_guard (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n + 2, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ n + 3 → Engine.qint A i ≠ 0) :
    ∀ c, TLCat.Adm (n + 1) 1 c → T.θg (n + 1) 1 c ≠ 0 := by
  intro c hc
  have hb : c ≤ n + 2 := by rcases hc with ⟨_, _, _, h⟩; omega
  rw [T.θg_engine A hA h4 hδ hδ0 hc (fun k hk => hΔ k (by omega))]
  exact engine_theta_ne_zero A hq hc (by omega)

/-- The trace theorem with no hypothesized channel scalar or theta identity. -/
theorem encirclingDiagram_trace_guarded (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n + 2, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ n + 3 → Engine.qint A i ≠ 0) :
    T.tr (n + 1) (encirclingDiagram T A (n + 1)) =
      -Engine.casimir A (n + 1) * Engine.loop A (n + 1) :=
  encirclingDiagram_trace_positive T A hA h4 hδ hδ0 n hΔ
    (mixed_theta_guard T A hA h4 hδ hδ0 n hΔ hq)

#print axioms encirclingDiagram_trace_guarded
#print axioms unit_channel_sum
#print axioms encirclingDiagram_trace_positive
end JonesRec.Skein
