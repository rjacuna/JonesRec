import JonesRec.TL.Plat.CupState

/-!
# Orthogonality of the comb basis, and the engine's metric

The plat engine closes its state against the top cup vector with a weight `metric A n L p` per admissible path
(`Engine/Plat/Algorithm.lean`): the Kauffman–Lins norm `∏_{m < L} θ(c m, n, c (m+1)) / Δ_{c (m+1)}` of the comb
with labels `c = lab p`.  This file proves the categorical fact behind it: the combs are orthogonal for the pairing
`(x, y) ↦ †x ∘ y`, with that norm.

* `NT n c k = ∏_{m < k} θg(c m, n, c (m+1)) / Δ_{c (m+1)}` in the category.
* **Same labels** (`orth_same`): `†comb(c) ∘ comb(c) = NT n c k · θg(c k, n, z) / Δ_z · f_z` on `k + 1` cables with
  root `z`, by iterating the bubble `bubbleM` from the vacuum `c 0 = 0` up.
* **Same labels, different roots** (`orth_root`): `0`, by Schur (`Vsg_Vg_ne`) or non-admissibility.
* **Different labels** (`orth_diff`): if the labels differ at some `m < k`, the pairing is `0`, by induction down to
  the highest index where they differ (there `orth_root`).
* **The metric** (`NT_eq_metric`): on an admissible path of `L` cables, `NT n (lab p) L = metric A n L p` in every
  Temperley–Lieb category with loop value `−(A² + A⁻²)` and `Δ_k ≠ 0` for `k ≤ L n` (`θg_engine`, `Δ_eq_loop'`).

The bubble, Schur's lemma for vertices, the dagger of a vertex (`Dagger.dag_VgM`) and the theta nets in the
engine's terms are the project's TL library.
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open Engine.Plat

/-- The norm of a comb as a product of theta nets over loop values, in `T`. -/
noncomputable def NT (n : ℕ) (c : ℕ → ℕ) : ℕ → K
  | 0 => 1
  | k + 1 => NT n c k * (T.θg (c k) n (c (k + 1)) / JW.Δ T.δ (c (k + 1)))

/-- **Combs with the same labels below the root**: the bubble, iterated. -/
theorem orth_same (D : Dagger T) (hδ0 : T.δ ≠ 0) (n : ℕ) (c c' : ℕ → ℕ) (h0 : c 0 = 0) :
    ∀ k, (∀ m ≤ k, c m = c' m) → (∀ m ≤ k, ∀ i ≤ c m + n, JW.Δ T.δ i ≠ 0) → ∀ z,
      T.comp (D.dag (T.combT n c' (k + 1) z)) (T.combT n c (k + 1) z) =
        (T.NT n c k * (T.θg (c k) n z / JW.Δ T.δ z)) • T.f z z
  | 0, hc, hΔ, z => by
    have hv : T.Vg 0 0 0 = T.id 0 := (T.Vg_self_zero 0 (fun _ h => absurd h (Nat.not_lt_zero _))).trans (JW.f_zero _)
    show T.comp (D.dag (T.comp (T.wrn n (T.Vg 0 0 (c' 0))) (T.Vg (c' 0) n z)))
      (T.comp (T.wrn n (T.Vg 0 0 (c 0))) (T.Vg (c 0) n z)) = _
    rw [← hc 0 le_rfl, h0, hv, T.wrn_id, T.id_comp, Dagger.dag_VgM]
    simp only [NT, one_mul]
    exact T.bubbleM hδ0 (fun i hi => hΔ 0 le_rfl i (by rw [h0]; omega))
  | k + 1, hc, hΔ, z => by
    show T.comp (D.dag (T.comp (T.wrn n (T.combT n c' (k + 1) (c' (k + 1)))) (T.Vg (c' (k + 1)) n z)))
      (T.comp (T.wrn n (T.combT n c (k + 1) (c (k + 1)))) (T.Vg (c (k + 1)) n z)) = _
    rw [← hc (k + 1) le_rfl, D.dag_comp, Dagger.dag_wrn, T.comp_assoc, ← T.comp_assoc (T.wrn n _), ← T.wrn_comp,
      orth_same D hδ0 n c c' h0 k (fun m hm => hc m (by omega)) (fun m hm => hΔ m (by omega)) (c (k + 1)),
      T.wrn_smul, T.wrn_f _ _ _ le_rfl, T.comp_smul_left, T.comp_smul_right, T.f_Vg (c (k + 1)) n _ (hΔ (k + 1) le_rfl),
      Dagger.dag_VgM, T.bubbleM hδ0 (hΔ (k + 1) le_rfl), smul_smul]
    rfl

/-- **Combs with the same labels below different roots** are orthogonal: Schur. -/
theorem orth_root (D : Dagger T) (hδ0 : T.δ ≠ 0) (n : ℕ) (c c' : ℕ → ℕ) (h0 : c 0 = 0) (k : ℕ)
    (hc : ∀ m ≤ k, c m = c' m) (hΔ : ∀ m ≤ k, ∀ i ≤ c m + n, JW.Δ T.δ i ≠ 0) (z z' : ℕ) (hz : z ≠ z') :
    T.comp (D.dag (T.combT n c' (k + 1) z')) (T.combT n c (k + 1) z) = 0 := by
  show T.comp (D.dag (T.comp (T.wrn n (T.combT n c' k (c' k))) (T.Vg (c' k) n z')))
    (T.comp (T.wrn n (T.combT n c k (c k))) (T.Vg (c k) n z)) = 0
  have hin : T.comp (D.dag (T.combT n c' k (c k))) (T.combT n c k (c k)) = T.NT n c k • T.f (c k) (c k) := by
    rcases k with _ | k
    · have hv : T.Vg 0 0 0 = T.id 0 :=
        (T.Vg_self_zero 0 (fun _ h => absurd h (Nat.not_lt_zero _))).trans (JW.f_zero _)
      show T.comp (D.dag (T.Vg 0 0 (c 0))) (T.Vg 0 0 (c 0)) = _
      rw [h0, hv, D.dag_id, T.id_comp, NT, one_smul]
      exact (JW.f_zero _).symm
    · rw [T.orth_same D hδ0 n c c' h0 k (fun m hm => hc m (by omega)) (fun m hm => hΔ m (by omega))]
      rfl
  rw [← hc k le_rfl, D.dag_comp, Dagger.dag_wrn, T.comp_assoc, ← T.comp_assoc (T.wrn n _), ← T.wrn_comp, hin,
    T.wrn_smul, T.wrn_f _ _ _ le_rfl, T.comp_smul_left, T.comp_smul_right, T.f_Vg (c k) n _ (hΔ k le_rfl),
    Dagger.dag_VgM]
  by_cases h1 : Adm (c k) n z
  · by_cases h2 : Adm (c k) n z'
    · rw [T.Vsg_Vg_ne hδ0 (by omega) (by omega) (hΔ k le_rfl) hz, smul_zero]
    · rw [T.VsgM_not_adm (fun ⟨a, b, d, e1, e2, e3, e4⟩ => h2 ⟨by omega, by omega, by omega, by omega⟩),
        T.zero_comp, smul_zero]
  · rw [T.Vg_eq_zero h1, T.comp_zero, smul_zero]

/-- **Combs whose labels differ below the root** are orthogonal. -/
theorem orth_diff (D : Dagger T) (hδ0 : T.δ ≠ 0) (n : ℕ) (c c' : ℕ → ℕ) (h0 : c 0 = 0) (h0' : c' 0 = 0) :
    ∀ k, (∀ m < k, ∀ i ≤ c m + n, JW.Δ T.δ i ≠ 0) → (∃ m < k, c m ≠ c' m) → ∀ z z',
      T.comp (D.dag (T.combT n c' k z')) (T.combT n c k z) = 0
  | 0, _, ⟨m, hm, _⟩, _, _ => absurd hm (Nat.not_lt_zero _)
  | k + 1, hΔ, hd, z, z' => by
    by_cases hk : ∀ m < k, c m = c' m
    · have hck : c k ≠ c' k := by
        obtain ⟨m, hm, hne⟩ := hd
        rcases Nat.lt_or_ge m k with h | h
        · exact absurd (hk m h) hne
        · obtain rfl : m = k := by omega
          exact hne
      rcases k with _ | k
      · exact absurd (h0.trans h0'.symm) hck
      · show T.comp (D.dag (T.comp (T.wrn n (T.combT n c' (k + 1) (c' (k + 1)))) (T.Vg (c' (k + 1)) n z')))
          (T.comp (T.wrn n (T.combT n c (k + 1) (c (k + 1)))) (T.Vg (c (k + 1)) n z)) = 0
        rw [T.combT_congr n (k + 1) (c := c') (c' := c) (fun m hm => (hk m hm).symm) (c' (k + 1)),
          D.dag_comp, Dagger.dag_wrn, T.comp_assoc, ← T.comp_assoc (T.wrn n _), ← T.wrn_comp,
          T.orth_root D hδ0 n c c h0 k (fun _ _ => rfl) (fun m hm => hΔ m (by omega)) _ _ hck,
          T.wrn_zero, T.zero_comp, T.comp_zero]
    · push Not at hk
      show T.comp (D.dag (T.comp (T.wrn n (T.combT n c' k (c' k))) (T.Vg (c' k) n z')))
        (T.comp (T.wrn n (T.combT n c k (c k))) (T.Vg (c k) n z)) = 0
      rw [D.dag_comp, Dagger.dag_wrn, T.comp_assoc, ← T.comp_assoc (T.wrn n _), ← T.wrn_comp,
        orth_diff D hδ0 n c c' h0 h0' k (fun m hm => hΔ m (by omega)) hk, T.wrn_zero, T.zero_comp, T.comp_zero]

/-- **The norm is the engine's metric** on an admissible path. -/
theorem NT_eq_metric (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (hδ0 : T.δ ≠ 0) (n L : ℕ) (p : List ℕ) (hp : AP n L p)
    (hΔ : ∀ k ≤ L * n, JW.Δ T.δ k ≠ 0) : T.NT n (lab p) L = metric A n L p := by
  unfold metric
  have key : ∀ k ≤ L, T.NT n (lab p) k =
      ((List.range k).map fun m => Engine.theta A (lab p m) n (lab p (m + 1)) / Engine.loop A (lab p (m + 1))).prod := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.prod_append, ← ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      show T.NT n (lab p) k * _ = _
      have hadm := hp.2.2.1 k (by omega)
      have hb1 := hp.lab_le k (by omega)
      have hb2 := hp.lab_le (k + 1) (by omega)
      have hkn : (k + 1) * n ≤ L * n := Nat.mul_le_mul_right n hk
      rw [T.θg_engine A hA h4 hδA hδ0 hadm (fun i hi => hΔ i (by
        rcases Nat.lt_or_ge (lab p k) (max n (lab p (k + 1))) with h | h <;>
        · simp only [lt_max_iff] at hi; rw [Nat.succ_mul] at hb2 hkn; omega)),
        Δ_eq_loop' A hA h4 hδA]
  exact key L le_rfl

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.orth_same
#print axioms JonesRec.TLC.TLCat.orth_root
#print axioms JonesRec.TLC.TLCat.orth_diff
#print axioms JonesRec.TLC.TLCat.NT_eq_metric
