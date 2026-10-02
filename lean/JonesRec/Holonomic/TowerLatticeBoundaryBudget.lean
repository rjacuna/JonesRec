import JonesRec.Holonomic.TowerGeneratingSpecialization
import JonesRec.Holonomic.TowerOreWeights
import JonesRec.Holonomic.LatticeBoundaryClosure

namespace JonesRec.Holonomic.TowerOre
open Polynomial SkewPolynomial JonesRec.Ore PolynomialOreAction
open scoped LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K κ : Type*} [Field K] [Fintype κ] {t : ℕ}

def latticeClosureBudget (B d D H k : ℕ) (boundary : RecurrenceBudget) : RecurrenceBudget :=
  specializationBudget (boundary.homogenize B 0 d D (k*H))

lemma generatingCoefficient_shiftCoefficient (shift : κ → ℤ) (L : ℤ)
    (c : κ → Polynomial (TowerBaseHeight.field K t)) :
    generatingCoefficient (shiftCoefficient shift L c) =
      ∑ l, (c l).map RatFunc.C * Polynomial.C
        ((RatFunc.X : RatFunc (TowerBaseHeight.field K t))^(L-shift l).toNat) := by
  classical
  simp only [generatingCoefficient,shiftCoefficient,map_sum,Bivariate.swap_monomial]
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C]
  congr 2
  rw [map_pow,RatFunc.algebraMap_X]

/-- Actual local lattice relation plus lower-rank boundary budgets yields a
numeric recurrence budget for the sum. The separating map is supplied from
finite source shifts, never chosen from recurrence coefficients. -/
theorem of_lattice_boundary
    (q : TowerBaseHeight.field K t) (hq : q ≠ 0)
    (hbase : TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) q B)
    (r d : ℕ) (shift : κ → Index r) (ψ : Index r →+ ℤ)
    (hψ : Function.Injective (fun l => ψ (shift l)))
    (c : Fin d → κ → Polynomial (TowerBaseHeight.field K t))
    (hc : ∃ i l, c i l ≠ 0) (D H : ℕ)
    (hcD : ∀ i l, (c i l).natDegree ≤ D)
    (hcH : ∀ i l j, TowerBaseHeight.Bounded t (TowerBaseHeight.embedding t) ((c i l).coeff j) H)
    (F Bsrc : ℕ → AddMonoidAlgebra (TowerBaseHeight.field K t) (Index r))
    (hlocal : ∀ n k, ∑ i, ∑ l, (c i l).eval (q^n)*(F (n+i.val)).coeff (k+shift l) = (Bsrc n).coeff k)
    (boundary : RecurrenceBudget)
    (hb : HasRecurrenceBudget (TowerBaseHeight.embedding (t+1)) (RatFunc.C q) (by simpa only [map_zero] using (RatFunc.C_injective).ne hq)
      (fun n => rationalLaurent (latticePushforward ψ (Bsrc n))) boundary) :
    HasRecurrenceBudget (TowerBaseHeight.embedding t) q hq
      (fun n => (F n).coeff.sum (fun _ a => a))
      (latticeClosureBudget B d D H (Fintype.card κ) boundary) := by
  classical
  let L : ℤ := ∑ l, |ψ (shift l)|
  have hL : ∀ l, ψ (shift l) ≤ L := by
    intro l
    exact (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (ψ (shift j))) (Finset.mem_univ l))
  let p : Fin d → Polynomial (RatFunc (TowerBaseHeight.field K t)) := fun i =>
    generatingCoefficient (shiftCoefficient (fun l => ψ (shift l)) L (c i))
  have hp : ∃ i, p i ≠ 0 := by
    obtain ⟨i,l,hi⟩ := hc
    exact ⟨i,generatingCoefficient_ne_zero _ (shiftCoefficient_ne_zero _ hψ L hL _ l hi)⟩
  have hpD : ∀ i, (p i).natDegree ≤ D := by
    intro i
    dsimp only [p]
    rw [generatingCoefficient_shiftCoefficient]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro l _
    exact Polynomial.natDegree_mul_C_le _ _ |>.trans (Polynomial.natDegree_map_le.trans (hcD i l))
  have hpH : ∀ i j, TowerBaseHeight.Bounded (t+1) (TowerBaseHeight.embedding (t+1))
      ((p i).coeff j) (Fintype.card κ*H) := by
    intro i j
    change TowerBaseHeight.Bounded (t+1) (TowerBaseHeight.lift t (TowerBaseHeight.embedding (K:=K) t)) ((p i).coeff j) (Fintype.card κ*H)
    dsimp only [p]
    rw [generatingCoefficient_shiftCoefficient,Polynomial.finsetSum_coeff]
    have hh := TowerBaseHeight.sum Finset.univ
      (fun l => (((c i l).map RatFunc.C)*Polynomial.C (RatFunc.X^(L-ψ (shift l)).toNat)).coeff j)
      (fun _ => H) (by
        intro l _
        rw [Polynomial.coeff_mul_C,Polynomial.coeff_map]
        have h1 := TowerBaseHeight.lift_constant (hcH i l j)
        have h2 := TowerBaseHeight.pow
          (TowerBaseHeight.generating_variable (K:=K) t (TowerBaseHeight.embedding (K:=K) (t+1))) (L-ψ (shift l)).toNat
        have h2' : TowerBaseHeight.Bounded (t+1) (TowerBaseHeight.embedding (K:=K) (t+1))
            ((RatFunc.X : RatFunc (TowerBaseHeight.field K t))^(L-ψ (shift l)).toNat) 0 := by
          have heX : TowerBaseHeight.embedding (K:=K) (t+1) Polynomial.X =
              (RatFunc.X : RatFunc (TowerBaseHeight.field K t)) := by
            change algebraMap (Polynomial (TowerBaseHeight.field K t)) (RatFunc (TowerBaseHeight.field K t)) (Polynomial.X.map (TowerBaseHeight.embedding (K:=K) t)) = _
            rw [Polynomial.map_X,RatFunc.algebraMap_X]
          rw [heX] at h2
          simpa only [Nat.mul_zero] using h2
        simpa only [Nat.add_zero] using TowerBaseHeight.mul h1 h2')
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using hh
  let T : ℕ → (TowerBaseHeight.field K t)[T;T⁻¹] := fun n => latticePushforward ψ (F n)
  have hrel : ∀ n, act (RatFunc.C q) (by simpa only [map_zero] using (RatFunc.C_injective).ne hq)
      (ofCoefficients (RatFunc.C q) p) (fun n => rationalLaurent (T n)) n =
      rationalLaurent (LaurentPolynomial.T L*latticePushforward ψ (Bsrc n)) := by
    intro n
    rw [act_ofCoefficients]
    have h := laurent_relation_of_inhomogeneous_shifted_relation
      (Polynomial.evalRingHom (q^n)) (fun l => ψ (shift l)) L hL c
      (fun i => latticePushforward ψ (F (n+i.val))) (latticePushforward ψ (Bsrc n))
      (latticePushforward_inhomogeneous_relation (Polynomial.evalRingHom (q^n)) ψ shift c
        (fun i => F (n+i.val)) (Bsrc n) (hlocal n))
    have hm := congrArg rationalLaurent h
    simpa only [map_sum,map_mul,←generatingCoefficient_eval,p,T,RatFunc.algebraMap_C,map_pow] using hm
  have hg := hb.const_mul (by simpa only [map_zero] using (RatFunc.C_injective).ne hq) (rationalLaurent (LaurentPolynomial.T L))
  have hg' : HasRecurrenceBudget (TowerBaseHeight.embedding (t+1)) (RatFunc.C q) (by simpa only [map_zero] using (RatFunc.C_injective).ne hq)
      (fun n => rationalLaurent (LaurentPolynomial.T L*latticePushforward ψ (Bsrc n))) boundary := by
    simpa only [map_mul] using hg
  have hh := hg'.homogenize (by simpa only [map_zero] using (RatFunc.C_injective).ne hq) (TowerBaseHeight.lift_constant hbase)
    (ofCoefficients (RatFunc.C q) p) (ofCoefficients_ne_zero _ p hp) 0 d D (Fintype.card κ*H)
    ((ofCoefficients_ordLT _ p).mono (by omega))
    (ofCoefficients_CoeffQBound _ p hpD) (ofCoefficients_coefficient_height p _ hpH)
    (fun n _ => hrel n)
  have hs := hh.specialize_laurent q hq T
  simpa only [T,laurent_eval_one_eq_sum,latticePushforward_sum,latticeClosureBudget] using hs

end
end JonesRec.Holonomic.TowerOre
#print axioms JonesRec.Holonomic.TowerOre.of_lattice_boundary
