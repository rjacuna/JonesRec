import JonesRec.Skein.EncirclingNaturality
import JonesRec.TL.TreeChange

/-! An actual loop around the final two puncture blocks, expressed in the
existing TL category. Its engine matrix is derived from loop geometry and
recoupling. Identifying it with an exterior peripheral curve is separate. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def lastPairLoop (T : TLCat.{u} K) (hδ0 : T.δ ≠ 0)
    (A : K) (n : ℕ) : T.End (n + n + n) :=
  T.comp (T.eqH (Nat.add_assoc n n n).symm)
    (T.comp (bareEncircling (T.shiftL n hδ0) A (n + n))
      (T.eqH (Nat.add_assoc n n n)))

theorem lastPairLoop_vE (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (n j c : ℕ) (hΔ : ∀ k ≤ c + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ c + 2 → Engine.qint A i ≠ 0) :
    T.comp (lastPairLoop T hδ0 A n) (T.vE hδ0 n n j c) =
      (-Engine.casimir A c) • T.vE hδ0 n n j c := by
  let B : T.End (n + (n + n)) := bareEncircling (T.shiftL n hδ0) A (n + n)
  let V : T.Hom (n + c) (n + (n + n)) := (T.shiftL n hδ0).Vg n n c
  have hc : T.comp B V = (-Engine.casimir A c) • V :=
    bareEncircling_Vg (T.shiftL n hδ0) (D.shiftL n hδ0)
      A hA h4 hδ hδ0 n n c hΔ hq
  have hcast : T.comp (T.eqH (Nat.add_assoc n n n))
      (T.eqH (Nat.add_assoc n n n).symm) = T.id (n + (n + n)) := by
    rw [T.eqH_comp_eqH]; rfl
  change T.comp (T.comp (T.eqH _) (T.comp B (T.eqH _)))
    (T.comp (T.eqH _) (T.comp V (T.Vg n c j))) =
      (-Engine.casimir A c) • T.comp (T.eqH _) (T.comp V (T.Vg n c j))
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH (Nat.add_assoc n n n)), hcast, T.id_comp,
    ← T.comp_assoc B, hc, T.comp_smul_left, T.comp_smul_right]

variable [DecidableEq K]

/-- The exact engine matrix of the concrete final-pair loop. Recoupling is
reused; diagonality is proved by the actual encircling geometry above. -/
theorem lastPairLoop_vY (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    {L : ℕ} (hg : QSeries.Generic (A ^ 2) L) (n j : ℕ)
    (hL : 6 * (2 * n + j) + 8 ≤ L) (hj : j ≤ 3 * n)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ 2 * n + 2 → Engine.qint A i ≠ 0)
    (i : Fin (Engine.dim n j)) :
    T.comp (lastPairLoop T hδ0 A n)
        (T.vY n n j ((Engine.channels n j).get i)) =
      ∑ i', SigmaPower.sigma (Engine.sixjRec A n j) (Engine.normD A n j)
        (Engine.normG A n j)
        (fun k => -Engine.casimir A ((Engine.channels n j).get k)) i i' •
        T.vY n n j ((Engine.channels n j).get i') := by
  apply T.sigma_vY D hδ0 A hA h4 hδ hg n j hL hj
    (fun k hk => hΔ k (by omega))
  intro k
  have hc : (Engine.channels n j).get k ≤ 2 * n := by
    have hm : (Engine.channels n j).get k ∈ (List.range (n + 1)).map (2 * ·) :=
      List.mem_of_mem_filter (List.get_mem (Engine.channels n j) k)
    simp only [List.mem_map, List.mem_range] at hm
    obtain ⟨r, hr, he⟩ := hm
    omega
  exact lastPairLoop_vE T D hδ0 A hA h4 hδ n j _
    (fun k hk => hΔ k (by omega)) (fun k hk hl => hq k hk (by omega))

#print axioms lastPairLoop_vY
#print axioms lastPairLoop_vE
end JonesRec.Skein
