import JonesRec.Skein.BoundaryChannel
import JonesRec.TL.BraidRep

/-! Concrete braid-loop diagrams for the stored 8_11 plat. These are genuine
TL compositions using the eight stored letters, not the abstract PBW half-twist
substitution. Identifying the attaching seam with this port is still required. -/
namespace JonesRec.Skein.K811BoundaryWord
open JonesRec.TLC
universe u
variable {K : Type*} [Field K] [DecidableEq K]

def word : List ℤ := [2, 2, -1, 2, 2, -1, -1, 2]
def inverseWord : List ℤ := word.reverse.map (fun l => -l)

/-- Actual loop inserted between the stored braid and its inverse. -/
noncomputable def port (T : TLCat.{u} K) (hδ0 : T.δ ≠ 0) (A : K) (n : ℕ) :
    T.End (n + n + n) :=
  T.comp (T.cable A n inverseWord)
    (T.comp (lastPairLoop T hδ0 A n) (T.cable A n word))

noncomputable def portMatrix (A : K) (n : ℕ) :
    Matrix (Fin (Engine.dim n n)) (Fin (Engine.dim n n)) K :=
  (word.map (Engine.rho A n n)).prod *
    SigmaPower.sigma (Engine.sixjRec A n n) (Engine.normD A n n)
      (Engine.normG A n n)
      (fun k => -Engine.casimir A ((Engine.channels n n).get k)) *
    (inverseWord.map (Engine.rho A n n)).prod

/-- Concrete all-color port readout. Row matrix order follows the verified
cable convention, so inverse word order is retained explicitly. -/
theorem port_vY (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (hδ0 : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    {L : ℕ} (hg : QSeries.Generic (A ^ 2) L) (n : ℕ)
    (hL : 6 * (2 * n + n) + 8 ≤ L)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ 2 * n + 2 → Engine.qint A i ≠ 0)
    (i : Fin (Engine.dim n n)) :
    T.comp (port T hδ0 A n) (T.vY n n n ((Engine.channels n n).get i)) =
      ∑ i', portMatrix A n i i' • T.vY n n n ((Engine.channels n n).get i') := by
  have hsmall : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  have hb := T.cable_vY D hδ0 A hA h4 hδ hg n n hL (by omega) hsmall
  have hl := lastPairLoop_vY T D hδ0 A hA h4 hδ hg n n hL (by omega) hΔ hq
  have hs (C : T.End (n + n + n))
      (f : Fin (Engine.dim n n) → T.Hom n (n + n + n)) :
      T.comp C (∑ k, f k) = ∑ k, T.comp C (f k) := by
    exact map_sum (T.compL C) f Finset.univ
  unfold port portMatrix
  simp only [T.comp_assoc]
  rw [hb word i]
  simp only [hs, T.comp_smul_right, hl, hb inverseWord,
    Finset.smul_sum, smul_smul]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul, mul_assoc]
  let f (a b c : Fin (Engine.dim n n)) : T.Hom n (n + n + n) :=
    ((word.map (Engine.rho A n n)).prod i a *
      (SigmaPower.sigma (Engine.sixjRec A n n) (Engine.normD A n n)
        (Engine.normG A n n)
        (fun k => -Engine.casimir A ((Engine.channels n n).get k)) a b *
        (inverseWord.map (Engine.rho A n n)).prod b c)) •
      T.vY n n n ((Engine.channels n n).get c)
  change (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c
  calc
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm

#print axioms port_vY
end JonesRec.Skein.K811BoundaryWord
