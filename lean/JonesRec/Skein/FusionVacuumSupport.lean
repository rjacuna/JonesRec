import JonesRec.Engine.SixJFacts

/-! Reuse the existing all-color q-Racah theorem for vacuum support.
This binds the actual engine table to `OrthPoly.far_zero`; it does not
identify an abstract Casimir matrix with a peripheral curve. -/
namespace JonesRec.Skein
open JonesRec.Tridiagonal
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def sixjOrthPoly (A : K) (n j : ℕ) (h : Engine.SixJFacts A n j) :
    OrthPoly K (Engine.dim n j) := by
  let φ := Classical.choose h.poly
  let P := Classical.choose (Classical.choose_spec h.poly)
  have hh := Classical.choose_spec (Classical.choose_spec h.poly)
  have hP := hh.1
  have hpoly := hh.2
  exact {
    u := Engine.sixjRow A n j
    w := Engine.normG A n j
    D := Engine.normD A n j
    x := Engine.casimirVec A n j
    φ := φ
    P := P
    zero := fun r hr => by funext k; simp [Engine.sixjRow, show ¬ r < Engine.dim n j by omega]
    orth := fun i i' => by
      have hi := h.orth i i'
      simp only [pairW, Engine.sixjRow_of_lt A n j _ i.isLt,
        Engine.sixjRow_of_lt A n j _ i'.isLt]
      exact hi
    poly := fun r hr k => by
      rw [Engine.sixjRow_of_lt A n j r hr]
      exact hpoly ⟨r, hr⟩ k
    deg := fun r => (hP r).1
    ne := fun r => (hP r).2 }

/-- Casimir multiplication of the actual vacuum row has no channel >= 2.
For `j=n`, channels are even, so these are precisely physical labels >= 4. -/
theorem sixj_vacuum_far_pair (A : K) (n j : ℕ) (h : Engine.SixJFacts A n j)
    (h0 : 0 < Engine.dim n j) (t : Fin (Engine.dim n j)) (ht : 2 ≤ t.val) :
    ∑ k, (Engine.casimirVec A n j k * Engine.sixjRow A n j 0 k) *
      Engine.normG A n j k * Engine.sixjRow A n j t.val k = 0 := by
  let op := sixjOrthPoly A n j h
  exact op.far_zero h0 t.isLt (Or.inr ht)

/-- The support result has no hypothesized tridiagonality: the existing
formalized generic q-Racah theorem supplies all table facts. -/
theorem sixj_vacuum_far_pair_generic (A : K) (hA : A ≠ 0) (n j L : ℕ)
    (hg : QSeries.Generic (A ^ 2) L) (hL : 6 * (2 * n + j) + 8 ≤ L)
    (h0 : 0 < Engine.dim n j) (t : Fin (Engine.dim n j)) (ht : 2 ≤ t.val) :
    ∑ k, (Engine.casimirVec A n j k * Engine.sixjRow A n j 0 k) *
      Engine.normG A n j k * Engine.sixjRow A n j t.val k = 0 :=
  sixj_vacuum_far_pair A n j (Table.sixjFacts_of_generic A hA hg n j hL) h0 t ht

#print axioms sixj_vacuum_far_pair
#print axioms sixj_vacuum_far_pair_generic
end JonesRec.Skein
