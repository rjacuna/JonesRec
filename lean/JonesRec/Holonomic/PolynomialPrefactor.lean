import JonesRec.Holonomic.GeometricFactor

/-! Polynomial prefactors: diagonal shift substitution preserves every
coordinate degree and adds only a fixed intercept to the source budget. -/
namespace JonesRec.Holonomic.PolynomialPrefactor
open MvPolynomial
variable {K α : Type*} [Field K] {r : ℕ}

noncomputable def shifted (v : K) (s : Index r) (p : MvPolynomial (Fin r) K) :=
  ∑ e ∈ p.support, monomial e (p.coeff e * ∏ j ∈ e.support, (v ^ s j) ^ e j)

theorem shifted_support (v : K) (s : Index r) (p : MvPolynomial (Fin r) K) :
    (shifted v s p).support ⊆ p.support := by
  classical
  intro e he
  obtain ⟨d, hd, hde⟩ := Finset.mem_biUnion.mp (support_sum he)
  have : e = d := Finset.mem_singleton.mp (support_monomial_subset hde)
  simpa [this] using hd

theorem shifted_degree (v : K) (s : Index r) (p : MvPolynomial (Fin r) K) (j : Fin r) :
    (shifted v s p).degreeOf j ≤ p.degreeOf j :=
  degreeOf_le_iff.mpr (fun _ he => le_degreeOf_of_mem_support j (shifted_support v s p he))

theorem shifted_eval (v : K) (hv : v ≠ 0) (s n : Index r)
    (p : MvPolynomial (Fin r) K) :
    eval (fun j => v ^ n j) (shifted v s p) = eval (fun j => v ^ (n+s) j) p := by
  classical
  rw [shifted, map_sum, eval_eq]
  apply Finset.sum_congr rfl
  intro e _
  simp only [eval_monomial, Finsupp.prod, Pi.add_apply, zpow_add₀ hv,
    mul_pow, Finset.prod_mul_distrib]
  ring

noncomputable def prefactorDegree (p : MvPolynomial (Fin r) K) : ℕ := ∑ j, p.degreeOf j

noncomputable def source (v : K) (p : MvPolynomial (Fin r) K) (u : Fin r → K)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r) : Seq r K :=
  fun n => eval (fun j => v ^ n j) p * GeometricFactor.source v u g I a n

noncomputable def numerator (v : K) (p : MvPolynomial (Fin r) K) (u : Fin r → K)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r) :=
  shifted v s p * GeometricFactor.numerator v u g I a bound s

theorem numerator_source (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin r) K) (u : Fin r → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (n s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    eval (fun j => v ^ n j) (numerator v p u g I a bound s) *
      GeometricFactor.envelope v u g I a bound n =
      PhaseReciprocalProduct.clearing v g I a bound n * source v p u g I a (n+s) := by
  rw [numerator, eval_mul, shifted_eval v hv, mul_assoc,
    GeometricFactor.numerator_source v hv hd hq u hu g I a bound n s hs]
  simp only [source]
  ring

theorem numerator_degree_uniform (v : K) (p : MvPolynomial (Fin r) K)
    (u : Fin r → K) (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ))
    (H : ℕ) (hH : ∀ j, bound j ≤ H) (j : Fin r) :
    (numerator v p u g I a bound s).degreeOf j ≤
      PhaseReciprocalProduct.complexity g I a * H + prefactorDegree p := by
  apply (degreeOf_mul_le j _ _).trans
  have hp : p.degreeOf j ≤ prefactorDegree p :=
    Finset.single_le_sum (f := fun j => p.degreeOf j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Nat.add_le_add ((shifted_degree v s p j).trans hp)
    (GeometricFactor.numerator_degree_uniform v u g I a bound s hs H hH j)).trans_eq (Nat.add_comm _ _)

theorem exists_kFree_relation (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+1)) K) (u : Fin (r+1) → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1)) :
    ∃ c : BoxRelationCompiler.Labels r (PhaseReciprocalProduct.complexity g I a)
        (prefactorDegree p) → Polynomial K,
      (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤
        (BoxRelationCompiler.externalSize r (PhaseReciprocalProduct.complexity g I a) *
          BoxRelationCompiler.internalSize r (PhaseReciprocalProduct.complexity g I a)
            (prefactorDegree p) ^ r) *
        BoxRelationCompiler.budget r (PhaseReciprocalProduct.complexity g I a) (prefactorDegree p)) ∧
      ∀ n : Index (r+1), ∑ i, (c i).eval (v ^ (n 0)) * source v p u g I a
        (n + BoxRelationCompiler.shift r (PhaseReciprocalProduct.complexity g I a) (prefactorDegree p) i) = 0 := by
  apply BoxRelationCompiler.exists_kFree_relation v (source v p u g I a)
    (PhaseReciprocalProduct.complexity g I a) (prefactorDegree p)
    (numerator v p u g I a) (GeometricFactor.envelope v u g I a)
    (PhaseReciprocalProduct.clearing v g I a)
  · exact PhaseReciprocalProduct.clearing_ne_zero v hv hd g I a
  · exact numerator_source v hv hd hq p u hu g I a
  · exact numerator_degree_uniform v p u g I a

end JonesRec.Holonomic.PolynomialPrefactor
#print axioms JonesRec.Holonomic.PolynomialPrefactor.exists_kFree_relation
