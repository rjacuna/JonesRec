import JonesRec.Holonomic.ReciprocalResidualSemantics
import JonesRec.Holonomic.ReciprocalBaseWindow

/-! A source-derived finite test for membership of a guessed operator in the
annihilator of a reciprocal-factorial multisum. No recurrence is a premise. -/
namespace JonesRec.Holonomic.ReciprocalProduct
open Polynomial
noncomputable section
variable {K α : Type*} [Field K] {r d : ℕ}

lemma residualSource_cons (f : ℚ →+* K) (v : K) (I : Finset α)
    (a : α → AffineIndex (r+1)) (g : Fin (d+1) → ℚ[X][X]) (n : ℕ) (k : Index r) :
    residualSource f v I a g (Fin.cons (n : ℤ) k) =
      ∑ h, coefficientEval f v (n : ℤ) (g h) * source v I a (Fin.cons ((n+h.val : ℕ) : ℤ) k) := by
  apply Finset.sum_congr rfl
  intro h hh
  congr 2
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

lemma residualSource_finite (f : ℚ →+* K) (v : K) (I : Finset α)
    (a : α → AffineIndex (r+1)) (g : Fin (d+1) → ℚ[X][X])
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source v I a (Fin.cons (n : ℤ) k))) (n : ℕ) :
    Function.HasFiniteSupport (fun k : Index r => residualSource f v I a g (Fin.cons (n : ℤ) k)) := by
  simp only [residualSource_cons]
  exact Function.HasFiniteSupport.sum
    (fun h : Fin (d+1) => Function.HasFiniteSupport.mul_right
      (fun _ : Index r => coefficientEval f v (n : ℤ) (g h)) (hfinite (n+h.val))) Finset.univ

lemma residualSource_sum (f : ℚ →+* K) (v : K) (I : Finset α)
    (a : α → AffineIndex (r+1)) (g : Fin (d+1) → ℚ[X][X])
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source v I a (Fin.cons (n : ℤ) k))) (n : ℕ) :
    (∑ᶠ k : Index r, residualSource f v I a g (Fin.cons (n : ℤ) k)) =
      operatorResidual f v g (multisum v I a) n := by
  simp only [residualSource_cons]
  rw [finsum_sum_comm Finset.univ
    (fun (k : Index r) (h : Fin (d+1)) => coefficientEval f v (n : ℤ) (g h) *
      source v I a (Fin.cons ((n+h.val : ℕ) : ℤ) k))
    (fun h hh => Function.HasFiniteSupport.mul_right
      (fun _ : Index r => coefficientEval f v (n : ℤ) (g h)) (hfinite (n+h.val)))]
  simp only [← mul_finsum,operatorResidual,multisum]

theorem exists_bounded_operatorResidual_recurrence
    (f : ℚ →+* K) (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex (r+1)) (g : Fin (d+1) → ℚ[X][X])
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source v I a (Fin.cons (n : ℤ) k))) :
    ∃ b : Fin (BoxRelationCompiler.externalSize r (slopeComplexity I a)) → ℚ[X][X],
      (∃ j, b j ≠ 0) ∧
      (∀ j, (b j).natDegree ≤ residualRelationBound I a g) ∧
      ∀ n : ℕ, ∑ j, coefficientEval f v (n : ℤ) (b j) *
        operatorResidual f v g (multisum v I a) (n+j.val) = 0 := by
  classical
  obtain ⟨c,hc,hb,hlocal⟩ := exists_bounded_residual_source_relation f v hv hd hq I a g
  let L := BoxRelationCompiler.internalSize r (slopeComplexity I a) (slopeComplexity I a*d)
  let shift : (Fin r → Fin L) → Index r := fun l j => ((l j).val : ℤ)
  have hinj : Function.Injective shift := by
    intro l m h
    funext j
    apply Fin.ext
    have he : ((l j).val : ℤ) = ((m j).val : ℤ) := congrFun h j
    exact_mod_cast he
  have hsplit : ∀ (n : ℕ) (k : Index r)
      (j : Fin (BoxRelationCompiler.externalSize r (slopeComplexity I a))) (l : Fin r → Fin L),
      Fin.cons (n : ℤ) k + BoxRelationCompiler.shift r (slopeComplexity I a) (slopeComplexity I a*d) (j,l) =
        Fin.cons ((n+j.val : ℕ) : ℤ) (k+shift l) := by
    intro n k j l
    funext z
    refine Fin.cases ?_ (fun z => ?_) z <;> simp [BoxRelationCompiler.shift,shift]
  obtain ⟨b,hn,hdegree,hsum⟩ := exists_summed_relation_of_lattice_source r
    (fun n : ℕ => coefficientEval f v (n : ℤ)) shift hinj
    (fun j l => c (j,l)) (JonesRec.Ore.degreeBand ℚ[X] (residualRelationBound I a g))
    (fun j l => hb (j,l))
    (fun n j k => residualSource f v I a g (Fin.cons ((n+j.val : ℕ) : ℤ) k))
    (fun n j => residualSource_finite f v I a g hfinite (n+j.val))
    (by obtain ⟨⟨j,l⟩,h⟩ := hc; exact ⟨j,l,h⟩)
    (by intro n k; simpa [Fintype.sum_prod_type,hsplit] using hlocal (Fin.cons (n : ℤ) k))
  refine ⟨b,hn,hdegree,?_⟩
  intro n
  simpa only [residualSource_sum f v I a g hfinite] using hsum n

/-- The residual's polynomial recurrence and singularity budgets follow from
F's presentation and G's three degrees, not from a guessed recurrence. -/
theorem symbolic_operatorResidual_bounds (I : Finset α) (a : α → AffineIndex (r+1))
    (g : Fin (d+1) → ℚ[X][X])
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source (RatFunc.X : RatFunc ℚ) I a (Fin.cons (n : ℤ) k))) :
    JonesRec.Ore.HasPolynomialRecurrenceBounds
      (operatorResidual RatFunc.C RatFunc.X g (multisum (RatFunc.X : RatFunc ℚ) I a)) 0
      (residualRelationBound I a g) (BoxRelationCompiler.externalSize r (slopeComplexity I a)) := by
  classical
  letI : JonesRec.Ore.QGeneric ((RatFunc.X : RatFunc ℚ)^2) := by
    constructor
    · exact pow_ne_zero _ RatFunc.X_ne_zero
    · intro m hm he
      exact JonesRec.Ore.QGeneric.pow_ne_one (q := (RatFunc.X : RatFunc ℚ))
        (2*m) (by omega) (by simpa only [pow_mul] using he)
  obtain ⟨b,hb,hd,hr⟩ := exists_bounded_operatorResidual_recurrence RatFunc.C
    (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
    (HabiroKernel.quantum_unit_ne_zero _) (HabiroKernel.qn_int_succ_ne_zero _) I a g hfinite
  let J := BoxRelationCompiler.externalSize r (slopeComplexity I a)
  let c : ℕ → ℚ[X][X] := fun j => if h : j < J then b ⟨j,h⟩ else 0
  apply JonesRec.Ore.polynomialBounds_of_nonzero_bounded_family _ 0 _ J c
  · obtain ⟨j,hj⟩ := hb
    exact ⟨j.val,Nat.le_of_lt j.isLt,by simpa [c,J,j.isLt] using hj⟩
  · intro j hj
    dsimp [c]
    split_ifs with h
    · exact hd ⟨j,h⟩
    · simp
  · intro n hn
    rw [Finset.sum_range_succ]
    have hcJ : c J = 0 := by simp [c]
    rw [hcJ,map_zero,zero_mul,add_zero,← Fin.sum_univ_eq_sum_range]
    have h := hr n
    rw [coefficientEval_X] at h
    simpa [c] using h

/-- A finite, presentation-derived criterion that the guessed operator
annihilates the entire sequence. It assumes neither G·F=0 nor a recurrence
for G·F. Ordinary polynomial coefficients represent ℚ[Q][v]. -/
theorem operator_annihilates_iff_windows (I : Finset α) (a : α → AffineIndex (r+1))
    (g : Fin (d+1) → ℚ[X][X])
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source (RatFunc.X : RatFunc ℚ) I a (Fin.cons (n : ℤ) k))) :
    (∀ n, operatorResidual RatFunc.C RatFunc.X g (multisum (RatFunc.X : RatFunc ℚ) I a) n = 0) ↔
    (∀ n < residualRelationBound I a g + 1 + BoxRelationCompiler.externalSize r (slopeComplexity I a),
      operatorResidual RatFunc.C RatFunc.X g (multisum (RatFunc.X : RatFunc ℚ) I a) n = 0) := by
  constructor
  · intro h n hn; exact h n
  · intro h
    apply JonesRec.Ore.zero_of_polynomial_recurrence_bounds (symbolic_operatorResidual_bounds I a g hfinite)
    simpa using h

end
end JonesRec.Holonomic.ReciprocalProduct
