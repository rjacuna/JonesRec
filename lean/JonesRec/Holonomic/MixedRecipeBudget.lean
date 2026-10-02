import JonesRec.Holonomic.QuantitativeMultisumClosure
import JonesRec.Holonomic.MixedRecipeRecurrence
import JonesRec.Holonomic.TowerBaseTransport
import JonesRec.Holonomic.TowerOreResidues

/-! Quantitative budgets from actual mixed recipes and finite residue assembly.
No input annihilator, residual recurrence, or sample is a hypothesis. -/
namespace JonesRec.Holonomic.MixedRecipe
open PolynomialOreAction
universe u
noncomputable section
set_option maxHeartbeats 1500000
variable {K : Type u} [Field K] {r t : ℕ}

def multisumBudget (M : ℕ) (v : TowerBaseHeight.field K t)
    (D : Data (TowerBaseHeight.field K t) (r+1)) : RecurrenceBudget :=
  MixedFactorialRelation.sourceBudget r t
    (ULift.{u} (Fin D.numerator.length)) (ULift.{u} (Fin D.reciprocal.length))
    M v D.prefactor D.bases D.phase Finset.univ
    (fun i => D.numerator[i.down.val]) Finset.univ
    (fun i => D.reciprocal[i.down.val])

theorem multisum_hasBudget (v : TowerBaseHeight.field K t)
    (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hquantum : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (M : ℕ) (hM : 0 < M) (D : Data (TowerBaseHeight.field K t) (r+1))
    (hD : ∀ i, D.bases i ≠ 0)
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => compiled v D (Fin.cons (n:ℤ) k))) :
    TowerOre.HasRecurrenceBudget (TowerBaseHeight.embedding t) (v^M) (pow_ne_zero M hv)
      (fun n : ℕ => ∑ᶠ k : Index r, compiled v D (Fin.cons (n:ℤ) k))
      (multisumBudget M v D) := by
  classical
  let I : Finset (ULift.{u} (Fin D.numerator.length)) := Finset.univ
  let J : Finset (ULift.{u} (Fin D.reciprocal.length)) := Finset.univ
  let a : ULift.{u} (Fin D.numerator.length) → AffineIndex (r+1) :=
    fun i => D.numerator[i.down.val]
  let b : ULift.{u} (Fin D.reciprocal.length) → AffineIndex (r+1) :=
    fun i => D.reciprocal[i.down.val]
  have hp {d : ℕ} (f : Fin d → TowerBaseHeight.field K t) :
      (∏ i : ULift.{u} (Fin d), f i.down) = ∏ i : Fin d, f i :=
    Fintype.prod_equiv Equiv.ulift _ _ (fun _ => rfl)
  have he (n : Index (r+1)) :
      MixedFactorialRelation.source v D.prefactor D.bases D.phase I a J b n = compiled v D n := by
    simp only [compiled,MixedFactorialRelation.source,PolynomialPrefactor.source,
      GeometricFactor.source,PhaseReciprocalProduct.source,ReciprocalProduct.source,
      NumeratorFactorialProduct.source,I,J,a,b]
    rw [hp (fun i : Fin D.reciprocal.length => QSeries.rf v (D.reciprocal[i.val].eval n)),
      hp (fun i : Fin D.numerator.length => factorialZ v (D.numerator[i.val].eval n))]
  have h := MixedFactorialRelation.source_multisum_hasBudget r t
    (ULift.{u} (Fin D.numerator.length)) (ULift.{u} (Fin D.reciprocal.length))
    M hM v hv hd hquantum D.prefactor D.bases hD D.phase I a J b
    (by simpa only [he] using hfinite)
  simpa only [he,multisumBudget,I,J,a,b] using h

def residueBudget (B M d : ℕ) (v : TowerBaseHeight.field K t)
    (D : Fin d → (Fin r → Fin d) → Data (TowerBaseHeight.field K t) (r+1)) : RecurrenceBudget :=
  let inner := fun rho => (RecurrenceBudget.sup Finset.univ
    (fun sigma => multisumBudget M v (D rho sigma))).finiteSum (d*B) (d^r)
  (RecurrenceBudget.sup Finset.univ
    (fun rho => TowerOre.interlaceBudget B d (inner rho))).finiteSum B d

theorem hasBudget_of_residue_recipes
    (v q : TowerBaseHeight.field K t) (hv : v ≠ 0) (hq : q ≠ 0)
    (hbaseHeight : TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) q B)
    (hd : v-v⁻¹ ≠ 0)
    (hquantum : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (M d : ℕ) (hM : 0 < M) (hdpos : 0 < d) (hbase : (v^M)⁻¹ = q^d)
    (D : Fin d → (Fin r → Fin d) → Data (TowerBaseHeight.field K t) (r+1))
    (hD : ∀ rho sigma i, (D rho sigma).bases i ≠ 0)
    (hfinite : ∀ rho sigma (n : ℕ), Function.HasFiniteSupport
      (fun k : Index r => compiled v (D rho sigma) (Fin.cons (n:ℤ) k)))
    (f : ℕ → TowerBaseHeight.field K t)
    (hsum : ∀ rho n, f (d*n+rho.val) = ∑ sigma : Fin r → Fin d,
      ∑ᶠ k : Index r, compiled v (D rho sigma) (Fin.cons (n:ℤ) k)) :
    TowerOre.HasRecurrenceBudget (TowerBaseHeight.embedding t) q hq f
      (residueBudget B M d v D) := by
  classical
  let inner := fun rho => (RecurrenceBudget.sup Finset.univ
    (fun sigma => multisumBudget M v (D rho sigma))).finiteSum (d*B) (d^r)
  apply TowerOre.HasRecurrenceBudget.of_residues (TowerBaseHeight.embedding_injective t)
    hq hbaseHeight d hdpos f inner
  intro rho
  have hs := TowerOre.HasRecurrenceBudget.finset_sum_variable
    (TowerBaseHeight.embedding_injective t) (pow_ne_zero d hq)
    (TowerBaseHeight.pow hbaseHeight d) Finset.univ
    (fun sigma : Fin r → Fin d => fun n : ℕ =>
      ∑ᶠ k : Index r, compiled v (D rho sigma) (Fin.cons (n:ℤ) k))
    (fun sigma => multisumBudget M v (D rho sigma)) (by
      intro sigma _
      have hh := (multisum_hasBudget v hv hd hquantum M hM (D rho sigma)
        (hD rho sigma) (hfinite rho sigma)).inverse (pow_ne_zero M hv)
      simpa only [hbase] using hh)
  have he : (∑ sigma : Fin r → Fin d, fun n : ℕ =>
      ∑ᶠ k : Index r, compiled v (D rho sigma) (Fin.cons (n:ℤ) k)) =
      (fun n => f (d*n+rho.val)) := by
    funext n
    simpa only [Finset.sum_apply] using (hsum rho n).symm
  simpa only [he,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,inner] using hs

end
end JonesRec.Holonomic.MixedRecipe
#print axioms JonesRec.Holonomic.MixedRecipe.hasBudget_of_residue_recipes
