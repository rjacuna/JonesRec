import JonesRec.Holonomic.MixedRecipeBudget
/-! Cost audit of the present source-budget construction. These are LOWER
bounds on its conservative verification cost, not sufficient cutoffs and not
claims about minimal recurrence orders. -/
namespace JonesRec.Holonomic.SourceBudgetCost
open PolynomialOreAction
noncomputable section
universe u
lemma external_floor (M r A : ℕ) : M+1 ≤ ResidueBoxRelation.externalSize M r A := by
  unfold ResidueBoxRelation.externalSize
  have hp : 0 < (A+1)^r := pow_pos (by omega) r
  have h : 1 ≤ (A+1)^r := by omega
  nlinarith
lemma source_order_floor {K : Type u} [Field K] (r t : ℕ)
    (α β : Type u) [DecidableEq α] (M : ℕ) (v : TowerBaseHeight.field K t)
    (p : MvPolynomial (Fin (r+1)) (TowerBaseHeight.field K t))
    (u : Fin (r+1) → TowerBaseHeight.field K t) (g : QuadraticIndex (r+1))
    (I : Finset α) (a : α → AffineIndex (r+1)) (J : Finset β) (b : β → AffineIndex (r+1)) :
    M+1 ≤ (MixedFactorialRelation.sourceBudget r t α β M v p u g I a J b).order := by
  cases r with
  | zero =>
    simpa only [MixedFactorialRelation.sourceBudget,
      MixedFactorialRelation.zeroDimensionTowerBudget] using
      external_floor M 0 (MixedFactorialRelation.complexity g I a J b)
  | succ r =>
    rw [MixedFactorialRelation.sourceBudget]
    simp only [TowerOre.latticeClosureBudget,TowerOre.specializationBudget,
      RecurrenceBudget.homogenize]
    exact (external_floor M (r+1) _).trans (Nat.le_add_left _ _)

lemma finiteSum_order (a : RecurrenceBudget) (B n : ℕ) :
    (a.finiteSum B n).order = n*a.order := by
  induction n with
  | zero => simp [RecurrenceBudget.finiteSum,RecurrenceBudget.zero]
  | succ n ih => simp [RecurrenceBudget.finiteSum,RecurrenceBudget.merge,ih,Nat.add_mul,Nat.add_comm]

lemma multisum_order_floor {K : Type u} [Field K] {r t : ℕ}
    (M : ℕ) (v : TowerBaseHeight.field K t)
    (D : MixedRecipe.Data (TowerBaseHeight.field K t) (r+1)) :
    M+1 ≤ (MixedRecipe.multisumBudget M v D).order := by
  exact source_order_floor r t _ _ M v D.prefactor D.bases D.phase _ _ _ _

lemma residue_order_floor {K : Type u} [Field K] {r t : ℕ}
    (B M d : ℕ) (hd : 0 < d) (v : TowerBaseHeight.field K t)
    (D : Fin d → (Fin r → Fin d) → MixedRecipe.Data (TowerBaseHeight.field K t) (r+1)) :
    d*d*(d^r)*(M+1) ≤ (MixedRecipe.residueBudget B M d v D).order := by
  classical
  letI : NeZero d := ⟨by omega⟩
  let inner := fun rho => (RecurrenceBudget.sup Finset.univ
    (fun sigma => MixedRecipe.multisumBudget M v (D rho sigma))).finiteSum (d*B) (d^r)
  have hi (rho : Fin d) : d^r*(M+1) ≤ (inner rho).order := by
    dsimp only [inner]
    rw [finiteSum_order]
    apply Nat.mul_le_mul_left
    exact (multisum_order_floor M v (D rho (fun _ => 0))).trans
      (Finset.le_sup (f:=fun sigma => (MixedRecipe.multisumBudget M v (D rho sigma)).order)
        (Finset.mem_univ _))
  change d*d*(d^r)*(M+1) ≤
    ((RecurrenceBudget.sup Finset.univ (fun rho => TowerOre.interlaceBudget B d (inner rho))).finiteSum B d).order
  rw [finiteSum_order]
  have h := Finset.le_sup (f:=fun rho => d*(inner rho).order) (Finset.mem_univ (0 : Fin d))
  have ht : d*(d^r*(M+1)) ≤
      (RecurrenceBudget.sup Finset.univ (fun rho => TowerOre.interlaceBudget B d (inner rho))).order :=
    (Nat.mul_le_mul_left d (hi 0)).trans h
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d ht
end
end JonesRec.Holonomic.SourceBudgetCost
