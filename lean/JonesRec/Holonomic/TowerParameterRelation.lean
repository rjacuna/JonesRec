import JonesRec.Holonomic.TowerSourceHeight

/-! The actual mixed inhomogeneous source relation with simultaneous
external-Q and distinguished parameter coefficient budgets. -/
namespace JonesRec.Holonomic.MixedFactorialRelation
open MvPolynomial
variable {K α β : Type*} [Field K] [DecidableEq α] {r t : ℕ}
theorem exists_tower_bounded_kFree_relation_basePower (M : ℕ) (hM : 0 < M) (v : TowerBaseHeight.field K t) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t)) (u : Fin (r+1) → TowerBaseHeight.field K t) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1))
    (J : Finset β) (b : β → AffineIndex (r+1)) :
    let A := complexity g I a J b
    let C := PolynomialPrefactor.prefactorDegree p
    ∃ c : ResidueBoxRelation.Labels M r A C → Polynomial (TowerBaseHeight.field K t), (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ TowerSourceHeight.relationQBudget M r A C) ∧
      (∀ i j, TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) ((c i).coeff j)
      (TowerSourceHeight.relationHeightBudget M A C (numerator v p u g I a J b))) ∧
    ∀ n : Index (r+1),
        (∑ i, (c i).eval ((v^M) ^ n 0) * source v p u g I a J b (n + ResidueBoxRelation.shift M r A C i)) =
        ∑ i, (c i).eval ((v^M) ^ n 0) * correction v p u g I a J b
          (ResidueBoxRelation.box M r A C) n (ResidueBoxRelation.shift M r A C i) := by
  classical
  dsimp only
  let A := complexity g I a J b
  let C := PolynomialPrefactor.prefactorDegree p
  obtain ⟨c, hc, hb, hheight, hp⟩ := TowerSourceHeight.bounded_component_relation M A C
    (numerator v p u g I a J b) (numerator_degree_uniform v p u g I a J b)
  refine ⟨c, hc, hb, hheight, ?_⟩
  intro n
  have he := ResidueBoxRelation.eval_relation M hM
    (fun i => numerator v p u g I a J b (ResidueBoxRelation.box M r A C)
      (ResidueBoxRelation.shift M r A C i)) c hp (v ^ n 0) (fun j => v ^ n j.succ)
  have hvect : Fin.cons (v ^ n 0) (fun j => v ^ n j.succ) = (fun j => v ^ n j) := by
    funext j; refine Fin.cases rfl (fun _ => rfl) j
  have hpower : (v ^ n 0)^M = (v^M)^(n 0) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rw [hvect, hpower] at he
  have hz := congrArg (fun z : TowerBaseHeight.field K t => z * envelope v u g I a J b (ResidueBoxRelation.box M r A C) n) he
  rw [Finset.sum_mul, zero_mul] at hz
  have hzero : clearing v g I a J b (ResidueBoxRelation.box M r A C) n *
      (∑ i, (c i).eval ((v^M) ^ n 0) *
        (source v p u g I a J b (n + ResidueBoxRelation.shift M r A C i) -
          correction v p u g I a J b (ResidueBoxRelation.box M r A C) n
            (ResidueBoxRelation.shift M r A C i))) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, numerator_source v hv hd hq p u hu g I a J b _ n _
      (ResidueBoxRelation.shift_mem_box M A C i)]
    ring
  have hzero' := (mul_eq_zero.mp hzero).resolve_left (clearing_ne_zero v hv hd g I a J b _ n)
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hzero'

end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.exists_tower_bounded_kFree_relation_basePower
