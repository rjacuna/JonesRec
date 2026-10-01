import JonesRec.Holonomic.BoxPolynomialRelation
import JonesRec.Holonomic.NumeratorFactorialProduct
import JonesRec.Holonomic.PolynomialPrefactor

/-! Computed inhomogeneous relations for genuine mixed factorial sources.
Every boundary term remains explicit; no support-wall equation is cancelled. -/
namespace JonesRec.Holonomic.MixedFactorialRelation
open MvPolynomial
variable {K α β : Type*} [Field K] [DecidableEq α] {r : ℕ}

noncomputable def source (v : K) (p : MvPolynomial (Fin r) K) (u : Fin r → K)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) : Seq r K :=
  fun n => PolynomialPrefactor.source v p u g J b n * NumeratorFactorialProduct.source v I a n
noncomputable def numerator (v : K) (p : MvPolynomial (Fin r) K) (u : Fin r → K)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) (bound : Fin r → ℕ) (s : Index r) :=
  PolynomialPrefactor.numerator v p u g J b bound s * NumeratorFactorialProduct.numerator v I a bound s
noncomputable def envelope (v : K) (u : Fin r → K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (J : Finset β) (b : β → AffineIndex r)
    (bound : Fin r → ℕ) (n : Index r) :=
  GeometricFactor.envelope v u g J b bound n * NumeratorFactorialProduct.envelope v I a bound n
noncomputable def clearing (v : K) (g : QuadraticIndex r)
    (I : Finset α) (a : α → AffineIndex r) (J : Finset β) (b : β → AffineIndex r)
    (bound : Fin r → ℕ) (n : Index r) :=
  PhaseReciprocalProduct.clearing v g J b bound n * ReciprocalProduct.clearing v I a bound n
noncomputable def correction (v : K) (p : MvPolynomial (Fin r) K) (u : Fin r → K)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) (bound : Fin r → ℕ) (n s : Index r) :=
  PolynomialPrefactor.source v p u g J b (n+s) * NumeratorFactorialProduct.boundary v I a bound n s

def complexity (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) :=
  PhaseReciprocalProduct.complexity g J b + ReciprocalProduct.slopeComplexity I a

theorem numerator_source (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin r) K) (u : Fin r → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) (bound : Fin r → ℕ) (n s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    eval (fun j => v ^ n j) (numerator v p u g I a J b bound s) * envelope v u g I a J b bound n =
      clearing v g I a J b bound n *
        (source v p u g I a J b (n+s) - correction v p u g I a J b bound n s) := by
  simp only [numerator, envelope, clearing, source, correction, eval_mul]
  calc
    _ = (eval (fun j => v ^ n j) (PolynomialPrefactor.numerator v p u g J b bound s) *
          GeometricFactor.envelope v u g J b bound n) *
        (eval (fun j => v ^ n j) (NumeratorFactorialProduct.numerator v I a bound s) *
          NumeratorFactorialProduct.envelope v I a bound n) := by ring
    _ = _ := by
      rw [PolynomialPrefactor.numerator_source v hv hd hq p u hu g J b bound n s hs,
        NumeratorFactorialProduct.numerator_source v hv hd I a bound n s hs]
      ring

theorem clearing_ne_zero (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) (bound : Fin r → ℕ) (n : Index r) :
    clearing v g I a J b bound n ≠ 0 :=
  mul_ne_zero (PhaseReciprocalProduct.clearing_ne_zero v hv hd g J b bound n)
    (ReciprocalProduct.clearing_ne_zero v hv hd I a bound n)

theorem numerator_degree_uniform (v : K) (p : MvPolynomial (Fin r) K)
    (u : Fin r → K) (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ))
    (H : ℕ) (hH : ∀ j, bound j ≤ H) (j : Fin r) :
    (numerator v p u g I a J b bound s).degreeOf j ≤
      complexity g I a J b * H + PolynomialPrefactor.prefactorDegree p := by
  apply (degreeOf_mul_le j _ _).trans
  apply (Nat.add_le_add
    (PolynomialPrefactor.numerator_degree_uniform v p u g J b bound s hs H hH j)
    (NumeratorFactorialProduct.numerator_degree_uniform v I a bound s hs H hH j)).trans_eq
  simp only [complexity]
  ring

/-- Nonzero k-free inhomogeneous relation from the presentation alone.
The RHS is a concrete finite boundary expansion, not an assumed recurrence. -/
theorem exists_kFree_relation (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+1)) K) (u : Fin (r+1) → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1))
    (J : Finset β) (b : β → AffineIndex (r+1)) :
    let A := complexity g I a J b
    let C := PolynomialPrefactor.prefactorDegree p
    ∃ c : BoxRelationCompiler.Labels r A C → Polynomial K, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤
        (BoxRelationCompiler.externalSize r A * BoxRelationCompiler.internalSize r A C ^ r) *
          BoxRelationCompiler.budget r A C) ∧
      ∀ n : Index (r+1),
        (∑ i, (c i).eval (v ^ n 0) * source v p u g I a J b (n + BoxRelationCompiler.shift r A C i)) =
        ∑ i, (c i).eval (v ^ n 0) * correction v p u g I a J b
          (BoxRelationCompiler.box r A C) n (BoxRelationCompiler.shift r A C i) := by
  classical
  dsimp only
  let A := complexity g I a J b
  let C := PolynomialPrefactor.prefactorDegree p
  obtain ⟨c, hc, hb, hp⟩ := BoxRelationCompiler.exists_polynomial_relation A C
    (numerator v p u g I a J b) (numerator_degree_uniform v p u g I a J b)
  refine ⟨c, hc, hb, ?_⟩
  intro n
  have hh := congrArg ExternalVariable.unsplit hp
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
    ExternalVariable.unsplit_C, ExternalVariable.unsplit_split, map_zero] at hh
  have he := congrArg (eval (fun j => v ^ n j)) hh
  simp only [map_sum, eval_mul, ExternalVariable.eval_external, map_zero] at he
  have hz := congrArg (fun z : K => z * envelope v u g I a J b (BoxRelationCompiler.box r A C) n) he
  rw [Finset.sum_mul, zero_mul] at hz
  have hzero : clearing v g I a J b (BoxRelationCompiler.box r A C) n *
      (∑ i, (c i).eval (v ^ n 0) *
        (source v p u g I a J b (n + BoxRelationCompiler.shift r A C i) -
          correction v p u g I a J b (BoxRelationCompiler.box r A C) n
            (BoxRelationCompiler.shift r A C i))) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, numerator_source v hv hd hq p u hu g I a J b _ n _
      (BoxRelationCompiler.shift_mem_box A C i)]
    ring
  have hzero' := (mul_eq_zero.mp hzero).resolve_left (clearing_ne_zero v hv hd g I a J b _ n)
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hzero'

end JonesRec.Holonomic.MixedFactorialRelation
#print axioms JonesRec.Holonomic.MixedFactorialRelation.exists_kFree_relation
