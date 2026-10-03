import JonesRec.TL.BraidRep

/-! Genuine colored boundary space is preserved by both block crossings.
The same theorem with B=A^-1 supplies inverse crossings, with all guards
retained. This permits polynomial loop conjugacy on the actual colored
subspace without making a false identity on unprojected tangles. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem firstCross_mem_Vsand (T : TLCat.{u} K) (B : K) (hB : B ≠ 0)
    (hδB : TLCat.HδB T B) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0)
    {w : T.Hom n (n + n + n)} (hw : w ∈ T.Vsand n n n) :
    T.comp (T.Xab B (n + n + n) 0 n n) w ∈ T.Vsand n n n := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨c, hc⟩ := T.spanY_core hδ0 n n n (fun k hk => hΔ k (by omega)) hu
  change (T.compL (T.Xab B (n + n + n) 0 n n)) (T.sw n n n u) ∈ _
  rw [hc, map_sum]
  apply Submodule.sum_mem
  intro y hy
  rw [map_smul]
  apply Submodule.smul_mem
  change T.comp (T.Xab B (n + n + n) 0 n n) (T.vY n n n y) ∈ _
  rw [T.sigma1_vY hB hδB n n y (fun k hk => hΔ k (by omega))]
  apply Submodule.smul_mem
  exact T.vY_mem n n n y (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))
    (by have h := Finset.mem_range.mp hy; omega)

theorem lastCross_mem_Vsand (T : TLCat.{u} K) (B : K) (hB : B ≠ 0)
    (hδB : TLCat.HδB T B) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0)
    {w : T.Hom n (n + n + n)} (hw : w ∈ T.Vsand n n n) :
    T.comp (T.Xab B (n + n + n) n n n) w ∈ T.Vsand n n n := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨c, hc⟩ := T.spanE_core hδ0 n n n (fun k hk => hΔ k (by omega)) hu
  change (T.compL (T.Xab B (n + n + n) n n n)) (T.sw n n n u) ∈ _
  rw [hc, map_sum]
  apply Submodule.sum_mem
  intro y hy
  rw [map_smul]
  apply Submodule.smul_mem
  change T.comp (T.Xab B (n + n + n) n n n) (T.vE hδ0 n n n y) ∈ _
  rw [T.sigma2_vE hB hδB hδ0 n n y (fun k hk => hΔ k (by omega))]
  apply Submodule.smul_mem
  exact T.vE_mem hδ0 n n n y (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))
    (by have h := Finset.mem_range.mp hy; omega)

#print axioms firstCross_mem_Vsand
#print axioms lastCross_mem_Vsand
end JonesRec.Skein
