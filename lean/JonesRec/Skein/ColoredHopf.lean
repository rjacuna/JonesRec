import JonesRec.TL.HalfTwist
import JonesRec.TL.Fusion

/-! Exact colored double-braid evaluation using the existing TL bridge.
No boundary embedding or exterior attachment is assumed. The closed trace
is the explicit blackboard-framed double-braid diagram, for arbitrary colors. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

/-- A color-one strand leaves exactly the two neighboring fusion channels.
The zero-color case has only its upper channel. -/
theorem unit_fusion_channels (n c : ℕ) :
    TLCat.Adm n 1 c ↔ c = n + 1 ∨ (0 < n ∧ c + 1 = n) := by
  unfold TLCat.Adm
  omega

/-- The vacuum channel of two uncolored strands has theta value `δ`.
Consequently the channel-zero fusion coefficient is `1/δ`. -/
theorem fundamental_vacuum_theta (T : TLCat.{u} K) : T.θg 1 1 0 = T.δ := by
  have hθ : T.θg 1 1 0 = T.theta 1 0 0 := by
    simpa using T.θg_eq_theta 1 0 0
  have hf : T.ff 2 1 1 = T.id 2 := by
    change (1 : T.End 2) * 1 = 1
    simp
  rw [hθ]
  unfold TLCat.theta TLCat.V TLCat.Vs
  simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, TLCat.f, JW.f_zero, T.one_def,
    hf, TLCat.cupsN, TLCat.capsN, T.id_comp, T.comp_id]
  change T.tr 0 (T.comp (T.cap 0 0) (T.cup 0 0)) = T.δ
  rw [T.loop 0 0 le_rfl, map_smul, T.tr_zero, smul_eq_mul, mul_one]

#print axioms fundamental_vacuum_theta
/-- Two actual colored crossings act diagonally on every fusion channel. -/
theorem double_cross_vertex (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (M a b c : ℕ) (hab : a + b = M)
    (hΔ : ∀ k ≤ M, JW.Δ T.δ k ≠ 0) :
    T.comp (T.comp (T.Xab A M 0 b a) (T.Xab A M 0 a b))
      (T.VgM M a b c) =
    (Engine.twist A a b c true * Engine.twist A b a c true) • T.VgM M a b c := by
  rw [T.comp_assoc, T.twist_VgM' hA hδ M a b c hab hΔ,
    T.comp_smul_right, T.twist_VgM' hA hδ M b a c (by omega) hΔ,
    smul_smul]

/-- The closed channel has its theta normalization times the two twist scalars.
This is an identity of genuine TL morphisms, not a sampled matrix identity. -/
theorem double_cross_channel_trace (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (a b c : ℕ)
    (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0) :
    T.tr (a + b)
      (T.comp (T.comp (T.Xab A (a + b) 0 b a) (T.Xab A (a + b) 0 a b))
        (T.comp (T.Vg a b c) (T.Vsg a b c))) =
    (Engine.twist A a b c true * Engine.twist A b a c true) * T.θg a b c := by
  rw [← T.comp_assoc, double_cross_vertex T A hA hδ (a + b) a b c rfl hΔ,
    T.comp_smul_left, map_smul, smul_eq_mul, T.tr_comp]
  rfl

/-- The uncolored loop is obtained by closing the color-one strand of the
actual `(n,1)` double braid. Cups and caps specify its blackboard framing. -/
noncomputable def encirclingDiagram (T : TLCat.{u} K) (A : K) (n : ℕ) : T.End n :=
  T.comp (T.cap n n)
    (T.comp (T.wr (T.comp
      (T.comp (T.Xab A (n + 1) 0 1 n) (T.Xab A (n + 1) 0 n 1))
      (T.ff (n + 1) n 1))) (T.cup n n))

theorem encirclingDiagram_mem_gen (T : TLCat.{u} K) (A : K) (n : ℕ) :
    encirclingDiagram T A n ∈ T.Gen n n := by
  unfold encirclingDiagram
  apply T.gen_comp (T.cap_mem_gen n n le_rfl)
  apply T.gen_comp _ (T.cup_mem_gen n n le_rfl)
  apply T.gen_wr
  apply T.gen_comp
  · exact T.gen_comp (T.Xab_mem_gen _ _ _ _) (T.Xab_mem_gen _ _ _ _)
  · exact T.A_le_gen _ (T.ff_mem_A _ _ _ (by omega))

/-- The actual closed loop acts by a scalar on the color-n projector.
The scalar value will be computed from the two-channel Hopf trace; this
statement does not assert the candidate spectrum without its computation. -/
theorem encircling_projector_scalar (T : TLCat.{u} K) (A : K) (n : ℕ)
    (hδ : T.δ ≠ 0) (hΔ : ∀ k < n, JW.Δ T.δ k ≠ 0) :
    ∃ c : K, T.comp (T.f n n)
      (T.comp (encirclingDiagram T A n) (T.f n n)) = c • T.f n n :=
  T.schur_eq hδ hΔ (encirclingDiagram_mem_gen T A n)

/-- Closing the encircled color-n strand recovers the actual Hopf trace.
This follows from the existing Markov closure axiom and cyclicity. -/
theorem encirclingDiagram_trace (T : TLCat.{u} K) (A : K) (n : ℕ) :
    T.tr n (encirclingDiagram T A n) =
    T.tr (n + 1) (T.comp
      (T.comp (T.Xab A (n + 1) 0 1 n) (T.Xab A (n + 1) 0 n 1))
      (T.ff (n + 1) n 1)) := by
  unfold encirclingDiagram
  rw [T.tr_comp, T.comp_assoc, T.tr_wr_e]

/-- Complete fusion evaluation of the blackboard-framed colored Hopf diagram.
No inverse theta nonvanishing is hidden: nonadmissible terms remain zero.
With colors `(n,1)`, admissibility leaves only `n-1,n+1` (one term for `n=0`). -/
theorem double_cross_fusion_trace (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (a b : ℕ)
    (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0) :
    T.tr (a + b)
      (T.comp (T.comp (T.Xab A (a + b) 0 b a) (T.Xab A (a + b) 0 a b))
        (T.ff (a + b) a b)) =
    ∑ c ∈ Finset.range (a + b + 1),
      (JW.Δ T.δ c / T.θg a b c) *
        (Engine.twist A a b c true * Engine.twist A b a c true) * T.θg a b c := by
  let B := T.comp (T.Xab A (a + b) 0 b a) (T.Xab A (a + b) 0 a b)
  let L : T.End (a + b) →ₗ[K] K := {
    toFun := fun x => T.tr (a + b) (T.comp B x)
    map_add' := by intro x y; rw [T.comp_add_right, map_add]
    map_smul' := by intro r x; rw [T.comp_smul_right, map_smul]; rfl }
  change L (T.ff (a + b) a b) = _
  rw [T.fusion hδ0 a b hΔ, map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [map_smul]
  change (JW.Δ T.δ c / T.θg a b c) *
    T.tr (a + b) (T.comp B (T.comp (T.Vg a b c) (T.Vsg a b c))) = _
  dsimp only [B]
  rw [double_cross_channel_trace T A hA hδ a b c hΔ]
  ring

/-- Cancel the theta normalization only where it is independently nonzero.
Nonadmissible channels contribute zero by the already proved TL vertex rule. -/
theorem double_cross_fusion_trace_admissible (T : TLCat.{u} K) (A : K)
    (hA : A ≠ 0) (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (a b : ℕ)
    (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0)
    (hθ : ∀ c, TLCat.Adm a b c → T.θg a b c ≠ 0) :
    T.tr (a + b)
      (T.comp (T.comp (T.Xab A (a + b) 0 b a) (T.Xab A (a + b) 0 a b))
        (T.ff (a + b) a b)) =
    ∑ c ∈ Finset.range (a + b + 1),
      if TLCat.Adm a b c then JW.Δ T.δ c *
        (Engine.twist A a b c true * Engine.twist A b a c true) else 0 := by
  classical
  rw [double_cross_fusion_trace T A hA hδ hδ0 a b hΔ]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h : TLCat.Adm a b c
  · rw [if_pos h]
    field_simp [hθ c h]
  · have hz : T.θg a b c = 0 := by
      unfold TLCat.θg
      rw [T.Vg_eq_zero h, T.comp_zero, map_zero]
    simp only [if_neg h, hz, div_zero, zero_mul, mul_zero]

#print axioms double_cross_fusion_trace_admissible
#print axioms encirclingDiagram_mem_gen
#print axioms encircling_projector_scalar
#print axioms encirclingDiagram_trace
#print axioms double_cross_fusion_trace
#print axioms unit_fusion_channels
#print axioms double_cross_vertex
#print axioms double_cross_channel_trace
end JonesRec.Skein
