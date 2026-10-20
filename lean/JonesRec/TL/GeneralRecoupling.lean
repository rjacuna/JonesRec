import JonesRec.TL.GeneralTrees

/-! General-colour local recoupling. Spanning and Gram entries come from the
actual TL diagrams in GeneralTrees, not a postulated change-of-basis matrix.
The only extra scalar hypothesis is regularity of nonzero basis vectors.
-/
namespace JonesRec.TLC
open scoped BigOperators

section Coefficients
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq I]

theorem expansion_from_diagonal_pairing (s : Finset I) (basis : I → V)
    (pair : V →ₗ[K] V →ₗ[K] K) (norm : I → K) (w : V)
    (hspan : ∃ coeff : I → K, w = ∑ i ∈ s, coeff i • basis i)
    (hgram : ∀ i ∈ s, ∀ j ∈ s, pair (basis i) (basis j) = if i=j then norm i else 0)
    (hregular : ∀ i ∈ s, basis i = 0 ∨ norm i ≠ 0) :
    w = ∑ i ∈ s, (pair w (basis i) / norm i) • basis i := by
  obtain ⟨coeff, hcoeff⟩ := hspan
  have hvalue : ∀ j ∈ s, pair w (basis j) = coeff j * norm j := by
    intro j hj
    rw [hcoeff, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [map_smul, hgram j hj j hj, smul_eq_mul]
    · intro i hi hij
      simp [map_smul, hgram i hi j hj, hij, smul_eq_mul]
    · exact fun h => (h hj).elim
  calc
    w = ∑ i ∈ s, coeff i • basis i := hcoeff
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases hregular i hi with hzero | hnonzero
      · simp [hzero]
      · rw [hvalue i hi, mul_div_cancel_right₀ _ hnonzero]

end Coefficients

namespace TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)

noncomputable def rightTreeNorm (hδ : T.δ ≠ 0) (x b c z e : ℕ) : K :=
  (T.shiftL x hδ).θg b c e / JW.Δ T.δ e * T.θg x e z

/-- Local change of association for any three external colours. The normalized
mixed pairing is its coefficient; the mixed pairing is the tetrahedron net. -/
theorem recouple_general (D : Dagger T) (hδ : T.δ ≠ 0)
    (x b c z y : ℕ) (hΔ : ∀ k ≤ max (x+b+c) z, JW.Δ T.δ k ≠ 0)
    (hy : y ≤ x+b)
    (hregular : ∀ e ≤ b+c, T.treeRight hδ x b c z e = 0 ∨
      T.rightTreeNorm hδ x b c z e ≠ 0) :
    T.treeLeft x b c z y = ∑ e ∈ Finset.range (b+c+1),
      (T.tetNet hδ y x z e c b / T.rightTreeNorm hδ x b c z e) •
        T.treeRight hδ x b c z e := by
  have hspan := T.treeRight_span hδ x b c z hΔ (T.treeLeft_mem_gen x b c z y)
  rw [T.treeLeft_fixed x b c z y (fun k hk => hΔ k (by omega))
    (fun k hk => hΔ k (by omega)) hy] at hspan
  have h := expansion_from_diagonal_pairing (Finset.range (b+c+1))
    (T.treeRight hδ x b c z) (T.pairH D z (x+b+c))
    (T.rightTreeNorm hδ x b c z) (T.treeLeft x b c z y) hspan
    (fun i hi j hj => T.pair_treeRight D hδ x b c z i j
      (fun k hk => hΔ k (by omega)) (by simpa using Finset.mem_range.mp hi)
      (by simpa using Finset.mem_range.mp hj))
    (fun i hi => hregular i (by simpa using Finset.mem_range.mp hi))
  simpa only [T.pair_treeLeft_treeRight D hδ] using h

/-- Any linear surrounding tangle or closure preserves the local expansion. -/
theorem recouple_general_in_context {M : Type*} [AddCommGroup M] [Module K M]
    (D : Dagger T) (hδ : T.δ ≠ 0) (x b c z y : ℕ)
    (hΔ : ∀ k ≤ max (x+b+c) z, JW.Δ T.δ k ≠ 0) (hy : y ≤ x+b)
    (hregular : ∀ e ≤ b+c, T.treeRight hδ x b c z e = 0 ∨
      T.rightTreeNorm hδ x b c z e ≠ 0)
    (context : T.Hom z (x+b+c) →ₗ[K] M) :
    context (T.treeLeft x b c z y) = ∑ e ∈ Finset.range (b+c+1),
      (T.tetNet hδ y x z e c b / T.rightTreeNorm hδ x b c z e) •
        context (T.treeRight hδ x b c z e) := by
  rw [T.recouple_general D hδ x b c z y hΔ hy hregular, map_sum]
  simp only [map_smul]

/-- One production fusion stage: expand every source state and accumulate all
contributions to each destination channel. The coefficient is the finite sum
of source coefficient times the local recoupling coefficient. -/
theorem recouple_general_sum (D : Dagger T) (hδ : T.δ ≠ 0)
    (x b c z : ℕ) (hΔ : ∀ k ≤ max (x+b+c) z, JW.Δ T.δ k ≠ 0)
    (hregular : ∀ e ≤ b+c, T.treeRight hδ x b c z e = 0 ∨
      T.rightTreeNorm hδ x b c z e ≠ 0) (coeff : ℕ → K) :
    (∑ y ∈ Finset.range (x+b+1), coeff y • T.treeLeft x b c z y) =
    ∑ e ∈ Finset.range (b+c+1),
      (∑ y ∈ Finset.range (x+b+1), coeff y *
        (T.tetNet hδ y x z e c b / T.rightTreeNorm hδ x b c z e)) •
      T.treeRight hδ x b c z e := by
  calc
    _ = ∑ y ∈ Finset.range (x+b+1), coeff y •
        (∑ e ∈ Finset.range (b+c+1),
          (T.tetNet hδ y x z e c b / T.rightTreeNorm hδ x b c z e) •
            T.treeRight hδ x b c z e) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [T.recouple_general D hδ x b c z y hΔ (by simpa using Finset.mem_range.mp hy) hregular]
    _ = _ := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_smul]

end TLCat
end JonesRec.TLC
#print axioms JonesRec.TLC.expansion_from_diagonal_pairing
#print axioms JonesRec.TLC.TLCat.recouple_general
#print axioms JonesRec.TLC.TLCat.recouple_general_in_context

#print axioms JonesRec.TLC.TLCat.recouple_general_sum
