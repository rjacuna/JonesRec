import JonesRec.Holonomic.MixedMultisumClosure
import JonesRec.Holonomic.MixedRecipe
import JonesRec.Holonomic.RecurrenceBaseTransport

set_option maxHeartbeats 1200000

namespace JonesRec.Holonomic.MixedRecipe
open PolynomialOreAction
universe u
variable {K : Type u} [Field K] {r : ℕ}
noncomputable section

/-- Nonzero all-index recurrence derived directly from a finite-slice mixed
recipe. No recurrence or guessed-operator membership is an input. -/
theorem multisum_hasRecurrence (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hquantum : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (M : ℕ) (hM : 0 < M) (D : Data K (r+1)) (hD : ∀ i, D.bases i ≠ 0)
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => compiled v D (Fin.cons (n:ℤ) k))) :
    HasRecurrence (v^M) (pow_ne_zero M hv)
      (fun n : ℕ => ∑ᶠ k : Index r, compiled v D (Fin.cons (n:ℤ) k)) := by
  classical
  let I : Finset (ULift.{u} (Fin D.numerator.length)) := Finset.univ
  let J : Finset (ULift.{u} (Fin D.reciprocal.length)) := Finset.univ
  let a : ULift.{u} (Fin D.numerator.length) → AffineIndex (r+1) :=
    fun i => D.numerator[i.down.val]
  let b : ULift.{u} (Fin D.reciprocal.length) → AffineIndex (r+1) :=
    fun i => D.reciprocal[i.down.val]
  have hp {d : ℕ} (f : Fin d → K) :
      (∏ i : ULift.{u} (Fin d), f i.down) = ∏ i : Fin d, f i :=
    Fintype.prod_equiv Equiv.ulift _ _ (fun _ => rfl)
  have he (n : Index (r+1)) :
      MixedFactorialRelation.source v D.prefactor D.bases D.phase I a J b n = compiled v D n := by
    simp only [compiled,MixedFactorialRelation.source,PolynomialPrefactor.source,
      GeometricFactor.source,PhaseReciprocalProduct.source,ReciprocalProduct.source,
      NumeratorFactorialProduct.source,I,J,a,b]
    rw [hp (fun i : Fin D.reciprocal.length => QSeries.rf v (D.reciprocal[i.val].eval n)),
      hp (fun i : Fin D.numerator.length => factorialZ v (D.numerator[i.val].eval n))]
  have h := MixedFactorialRelation.source_multisum_hasRecurrence v hv hd hquantum M hM
    D.prefactor D.bases hD D.phase
    I a J b (by simpa only [he] using hfinite)
  simpa only [he] using h

/-- Finite residue assembly of actual mixed-source recipes. Both the source
recurrences and their parameter transports are derived inside the proof. -/
theorem hasRecurrence_of_residue_recipes (v q : K) (hv : v ≠ 0) (hq : q ≠ 0)
    (hd : v-v⁻¹ ≠ 0)
    (hquantum : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (M d : ℕ) (hM : 0 < M) (hdpos : 0 < d) (hbase : (v^M)⁻¹ = q^d)
    (D : Fin d → (Fin r → Fin d) → Data K (r+1))
    (hD : ∀ ρ σ i, (D ρ σ).bases i ≠ 0)
    (hfinite : ∀ ρ σ (n : ℕ), Function.HasFiniteSupport
      (fun k : Index r => compiled v (D ρ σ) (Fin.cons (n:ℤ) k)))
    (f : ℕ → K)
    (hsum : ∀ ρ n, f (d*n+ρ.val) = ∑ σ : Fin r → Fin d,
      ∑ᶠ k : Index r, compiled v (D ρ σ) (Fin.cons (n:ℤ) k)) :
    HasRecurrence q hq f := by
  classical
  apply hasRecurrence_of_residues q hq d hdpos
  intro ρ
  have hs := hasRecurrence_sum (q^d) (pow_ne_zero d hq) Finset.univ
    (fun σ : Fin r → Fin d => fun n : ℕ =>
      ∑ᶠ k : Index r, compiled v (D ρ σ) (Fin.cons (n:ℤ) k))
    (by
      intro σ _
      have h := multisum_hasRecurrence v hv hd hquantum M hM (D ρ σ) (hD ρ σ) (hfinite ρ σ)
      have hi := hasRecurrence_inverse (v^M) (pow_ne_zero M hv) _ h
      simpa only [hbase] using hi)
  have he : (∑ σ : Fin r → Fin d, fun n : ℕ =>
      ∑ᶠ k : Index r, compiled v (D ρ σ) (Fin.cons (n:ℤ) k)) =
      (fun n => f (d*n+ρ.val)) := by
    funext n
    simpa only [Finset.sum_apply] using (hsum ρ n).symm
  rwa [he] at hs

end
end JonesRec.Holonomic.MixedRecipe

#print axioms JonesRec.Holonomic.MixedRecipe.hasRecurrence_of_residue_recipes
