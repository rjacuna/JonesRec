import JonesRec.Holonomic.PhaseReciprocalRelation

/-! Geometric factors on the integer lattice. Their shift quotient is a
nonzero scalar, so adjoining them does not increase the numerator degree. -/
namespace JonesRec.Holonomic.GeometricFactor
open MvPolynomial
variable {K α : Type*} [Field K] {r : ℕ}

noncomputable def value (u : Fin r → K) (n : Index r) : K := ∏ j, u j ^ n j

theorem value_add (u : Fin r → K) (hu : ∀ j, u j ≠ 0) (n s : Index r) :
    value u (n+s) = value u n * value u s := by
  simp only [value, Pi.add_apply, zpow_add₀ (hu _), Finset.prod_mul_distrib]

theorem value_ne_zero (u : Fin r → K) (hu : ∀ j, u j ≠ 0) (n : Index r) :
    value u n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (hu j))

noncomputable def source (v : K) (u : Fin r → K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) : Seq r K :=
  fun n => value u n * PhaseReciprocalProduct.source v g I a n

noncomputable def numerator (v : K) (u : Fin r → K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (s : Index r) :=
  C (value u s) * PhaseReciprocalProduct.numerator v g I a bound s

noncomputable def envelope (v : K) (u : Fin r → K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (n : Index r) :=
  value u n * PhaseReciprocalProduct.envelope v g I a bound n

theorem numerator_source (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (u : Fin r → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (n s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    eval (fun j => v ^ n j) (numerator v u g I a bound s) * envelope v u g I a bound n =
      PhaseReciprocalProduct.clearing v g I a bound n * source v u g I a (n+s) := by
  simp only [numerator, envelope, source, eval_mul, eval_C, value_add u hu]
  calc
    _ = (value u n * value u s) *
      (eval (fun j => v ^ n j) (PhaseReciprocalProduct.numerator v g I a bound s) *
        PhaseReciprocalProduct.envelope v g I a bound n) := by ring
    _ = _ := by rw [PhaseReciprocalProduct.numerator_source v hv hd hq g I a bound n s hs]; ring

theorem numerator_degree_uniform (v : K) (u : Fin r → K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ))
    (H : ℕ) (hH : ∀ j, bound j ≤ H) (j : Fin r) :
    (numerator v u g I a bound s).degreeOf j ≤ PhaseReciprocalProduct.complexity g I a * H :=
  (degreeOf_C_mul_le _ j _).trans
    (PhaseReciprocalProduct.numerator_degree_uniform v g I a bound s hs H hH j)

theorem exists_kFree_relation (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (u : Fin (r+1) → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1)) :
    ∃ c : BoxRelationCompiler.Labels r (PhaseReciprocalProduct.complexity g I a) 0 → Polynomial K,
      (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤
        (BoxRelationCompiler.externalSize r (PhaseReciprocalProduct.complexity g I a) *
          BoxRelationCompiler.internalSize r (PhaseReciprocalProduct.complexity g I a) 0 ^ r) *
            BoxRelationCompiler.budget r (PhaseReciprocalProduct.complexity g I a) 0) ∧
      ∀ n : Index (r+1), ∑ i, (c i).eval (v ^ (n 0)) *
        source v u g I a
          (n + BoxRelationCompiler.shift r (PhaseReciprocalProduct.complexity g I a) 0 i) = 0 := by
  apply BoxRelationCompiler.exists_kFree_relation v (source v u g I a)
    (PhaseReciprocalProduct.complexity g I a) 0
    (numerator v u g I a) (envelope v u g I a) (PhaseReciprocalProduct.clearing v g I a)
  · exact PhaseReciprocalProduct.clearing_ne_zero v hv hd g I a
  · exact numerator_source v hv hd hq u hu g I a
  · intro bound s hs H hH j
    simpa using numerator_degree_uniform v u g I a bound s hs H hH j

end JonesRec.Holonomic.GeometricFactor
#print axioms JonesRec.Holonomic.GeometricFactor.exists_kFree_relation
