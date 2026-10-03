import JonesRec.Skein.BoundaryDAGLocalRules
import JonesRec.Skein.ColoredBoundaryOperators

/-! The four producer substitutions are bound to actual colored TL
endomorphisms. There is no vacuum quotient, unprojected tangle extension,
or assumption that a candidate relation annihilates the knot sequence. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u v

def BoundaryDAGLocalMaps {K : Type u} [Field K] {R : Type v} [Ring R] [Algebra K R]
    (C₁ C₂ : R ≃ₐ[K] R) (X Y : R) (v m : K) : Prop :=
  let Z := C₁ Y
  (C₁ X = X ∧ C₁ Y = Z ∧
    C₁ Z = v⁻¹ • (X * Z) - (v⁻¹ ^ 2) • Y - (2 * v⁻¹ * m ^ 2) • (1 : R)) ∧
  (C₁.symm X = X ∧
    C₁.symm Y = v • (X * Y) - (v ^ 2) • Z - (2 * v * m ^ 2) • (1 : R) ∧
    C₁.symm Z = Y) ∧
  (C₂ X = v • (X * Y) - (v ^ 2) • Z - (2 * v * m ^ 2) • (1 : R) ∧
    C₂ Y = Y ∧ C₂ Z = X) ∧
  (C₂.symm X = Z ∧ C₂.symm Y = Y ∧
    C₂.symm Z = v⁻¹ • (Z * Y) - (v⁻¹ ^ 2) • X - (2 * v⁻¹ * m ^ 2) • (1 : R))

theorem actual_boundary_dag_local_maps {K : Type*} [Field K] [DecidableEq K]
    (T : TLCat.{u} K) (D : TLCat.Dagger T) (A : K) (hA : A ≠ 0)
    [Ore.QGeneric (A ^ 2)] (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) {L : ℕ}
    (hg : QSeries.Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)
    let e₂ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 2 (by decide)
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let Y := coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    BoundaryDAGLocalMaps (e₁.conjAlgEquiv K) (e₂.conjAlgEquiv K) X Y
      (A ^ 2) (-Engine.casimir A n) := by
  dsimp only [BoundaryDAGLocalMaps]
  apply boundary_dag_local_rules
  · exact pow_ne_zero 2 hA
  · exact (colored_pairLoop_fixed T D A hA h4 hδ hδ0 n hΔ hq).1
  · exact (colored_pairLoop_fixed T D A hA h4 hδ hδ0 n hΔ hq).2
  · exact colored_pairLoop_conjugacy T D A hA h4 hδ hδ0 n hΔ hq
  · exact colored_inverse_pairLoop_conjugacy T D A hA h4 hδ hδ0 n hΔ hq
  · exact colored_pairLoop_halfTwist T D A hA h4 hδ hδ0 hg n hL hΔ hq

#print axioms actual_boundary_dag_local_maps
end JonesRec.Skein
