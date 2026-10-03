import JonesRec.Skein.EncirclingEvaluation
import JonesRec.TL.Interchange

/-! Bind the computed Hopf scalar to the actual color projector, using
cap/cup naturality and colored crossing naturality. No exterior relation
is assumed here: this is a local TL theorem. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def loopCore (T : TLCat.{u} K) (A : K) (n : ℕ) : T.End (n + 1) :=
  T.comp (T.comp (T.Xab A (n + 1) 0 1 n) (T.Xab A (n + 1) 0 n 1))
    (T.ff (n + 1) n 1)

theorem loopCore_absorbs (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (hΔ : ∀ k < n, JW.Δ T.δ k ≠ 0) :
    T.comp (loopCore T A n) (T.f (n + 1) n) = loopCore T A n ∧
    T.comp (T.f (n + 1) n) (loopCore T A n) = loopCore T A n := by
  let D := T.Xab A (n + 1) 0 1 n * T.Xab A (n + 1) 0 n 1
  have hf : T.ff (n + 1) n 1 = T.f (n + 1) n := by
    unfold TLCat.ff TLCat.fsh
    rw [JW.f_one, mul_one]
  have hi : T.f (n + 1) n * T.f (n + 1) n = T.f (n + 1) n :=
    JW.idem (T.tl (n + 1)) n (by simp only [TLCat.tl_N]; omega) hΔ
  have hcomm : D * T.f (n + 1) n = T.f (n + 1) n * D := by
    rw [← hf]
    dsimp only [D]
    rw [mul_assoc, T.Xab_ff hA hδ (n + 1) n 1 (by omega),
      ← mul_assoc, T.Xab_ff hA hδ (n + 1) 1 n (by omega), mul_assoc]
  unfold loopCore
  rw [hf]
  change (D * T.f (n + 1) n) * T.f (n + 1) n = D * T.f (n + 1) n ∧
    T.f (n + 1) n * (D * T.f (n + 1) n) = D * T.f (n + 1) n
  constructor
  · rw [mul_assoc, hi]
  · rw [← mul_assoc, ← hcomm, mul_assoc, hi]

/-- Both external projector coupons are absorbed through the actual loop. -/
theorem encirclingDiagram_absorbs (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (hΔ : ∀ k < n, JW.Δ T.δ k ≠ 0) :
    T.comp (encirclingDiagram T A n) (T.f n n) = encirclingDiagram T A n ∧
    T.comp (T.f n n) (encirclingDiagram T A n) = encirclingDiagram T A n := by
  obtain ⟨hr, hl⟩ := loopCore_absorbs T A hA hδ n hΔ
  change T.comp (T.comp (T.cap n n)
      (T.comp (T.wr (loopCore T A n)) (T.cup n n))) (T.f n n) = _ ∧
    T.comp (T.f n n) (T.comp (T.cap n n)
      (T.comp (T.wr (loopCore T A n)) (T.cup n n))) = _
  constructor
  · rw [T.comp_assoc, T.comp_assoc, ← T.f_cup n n n le_rfl le_rfl,
      ← T.comp_assoc (T.wr (loopCore T A n)),
      ← T.wr_f (n + 1) n (by omega), ← T.wr_comp, hr]
    rfl
  · rw [← T.comp_assoc, ← T.cap_f n n n le_rfl le_rfl,
      T.comp_assoc, ← T.comp_assoc (T.f (n + 2) n),
      ← T.wr_f (n + 1) n (by omega), ← T.wr_comp, hl]
    rfl

/-- All positive colors: the actual blackboard encircling loop equals its
meridian eigenvalue times the Jones–Wenzl projector. All scalar identities
were derived from fusion/twist/trace; no sampled identity is an assumption. -/
theorem encirclingDiagram_eq_positive (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n + 2, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ n + 3 → Engine.qint A i ≠ 0) :
    encirclingDiagram T A (n + 1) =
      (-Engine.casimir A (n + 1)) • T.f (n + 1) (n + 1) := by
  have hsmall : ∀ k < n + 1, JW.Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  obtain ⟨hr, hl⟩ := encirclingDiagram_absorbs T A hA hδ (n + 1) hsmall
  obtain ⟨c, hc⟩ := encircling_projector_scalar T A (n + 1) hδ0 hsmall
  rw [hr, hl] at hc
  have ht := congrArg (T.tr (n + 1)) hc
  rw [encirclingDiagram_trace_guarded T A hA h4 hδ hδ0 n hΔ hq, map_smul,
    T.tr_f (n + 1) (n + 1) hδ0 le_rfl hsmall] at ht
  simp only [Nat.sub_self, pow_zero, one_mul, smul_eq_mul] at ht
  rw [← Δ_eq_loop' A hA h4 hδ (n + 1)] at ht
  have he : c = -Engine.casimir A (n + 1) :=
    (mul_right_cancel₀ (hΔ (n + 1) (by omega))) ht.symm
  simpa only [he] using hc

/-- Color zero is the actual ordinary loop, not an excluded endpoint. -/
theorem encirclingDiagram_eq_zero (T : TLCat.{u} K) (A : K)
    (hδ : TLCat.HδB T A) :
    encirclingDiagram T A 0 = (-Engine.casimir A 0) • T.f 0 0 := by
  have hb : loopCore T A 0 = T.id 1 := by
    simp [loopCore, TLCat.ff, TLCat.f, TLCat.fsh, TLCat.Xab, TLCat.sOver,
      JW.f_zero, JW.f_one, T.one_def, T.mul_def, T.id_comp, T.comp_id]
  unfold encirclingDiagram
  change T.comp (T.cap 0 0) (T.comp (T.wr (loopCore T A 0)) (T.cup 0 0)) = _
  rw [hb, T.wr_id, T.id_comp, T.loop 0 0 le_rfl]
  have hf : T.f 0 0 = T.id 0 := by rw [TLCat.f, JW.f_zero, T.one_def]
  rw [hf]
  exact congrArg (fun x : K => x • T.id 0) hδ

/-- Every color, including zero, with only explicit coefficient guards. -/
theorem encirclingDiagram_eq_all (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ n + 2 → Engine.qint A i ≠ 0) :
    encirclingDiagram T A n = (-Engine.casimir A n) • T.f n n := by
  cases n with
  | zero => exact encirclingDiagram_eq_zero T A hδ
  | succ n =>
    exact encirclingDiagram_eq_positive T A hA h4 hδ hδ0 n
      (fun k hk => hΔ k (by omega)) (fun i hi hj => hq i hi (by omega))

#print axioms encirclingDiagram_eq_zero
#print axioms encirclingDiagram_eq_all
#print axioms encirclingDiagram_absorbs
#print axioms encirclingDiagram_eq_positive
end JonesRec.Skein
