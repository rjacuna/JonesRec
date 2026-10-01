import JonesRec.Ore.FactorReduction
import JonesRec.Holonomic.PolynomialOreClosure

/-! Minimal E-order for the complete sequence. Operators use canonical
polynomial coefficients, so duplicate list terms cannot create a spurious
nonzero operator. Every completeness premise in a finite cover is explicit.
No uniqueness of a monic pointwise minimal operator is asserted. -/
namespace JonesRec.Ore.PointwiseMinimal
open JonesRec.Holonomic JonesRec.Holonomic.PolynomialOreAction
open Polynomial SkewPolynomial
variable {K : Type*} [Field K]
noncomputable section

/-- All-index annihilation for canonical polynomial-coefficient operators. -/
def AnnAll (q : K) (hq : q ≠ 0) (f : ℕ → K) (P : Op q) : Prop :=
  ∀ n, PolynomialOreAction.act q hq P f n = 0

/-- Exact order r, with no nonzero all-index annihilator of smaller order. -/
def Minimal (q : K) (hq : q ≠ 0) (f : ℕ → K) (P : Op q) (r : ℕ) : Prop :=
  ExactOrd P r ∧ AnnAll q hq f P ∧
    ∀ B : Op q, ∀ s, ExactOrd B s → AnnAll q hq f B → r ≤ s

/-- Rejection is witnessed by one actual residual value, with no tail or germ
condition. Quantification covers every nonzero lower-order operator. -/
def RejectsBelow (q : K) (hq : q ≠ 0) (f : ℕ → K) (r : ℕ) : Prop :=
  ∀ B : Op q, B ≠ 0 → OrdLT B r → ∃ n, PolynomialOreAction.act q hq B f n ≠ 0

theorem not_annAll_of_witness (q : K) (hq : q ≠ 0) (f : ℕ → K)
    (B : Op q) (n : ℕ) (hn : PolynomialOreAction.act q hq B f n ≠ 0) : ¬AnnAll q hq f B :=
  fun h => hn (h n)

theorem minimal_of_rejectsBelow (q : K) (hq : q ≠ 0) (f : ℕ → K)
    (P : Op q) (r : ℕ) (ho : ExactOrd P r) (ha : AnnAll q hq f P)
    (hr : RejectsBelow q hq f r) : Minimal q hq f P r := by
  refine ⟨ho,ha,?_⟩
  intro B s hB hBF
  by_contra hs
  obtain ⟨n,hn⟩ := hr B hB.ne_zero (hB.1.mono (by omega))
  exact hn (hBF n)

theorem Minimal.rejectsBelow (q : K) (hq : q ≠ 0) (f : ℕ → K)
    (P : Op q) (r : ℕ) (h : Minimal q hq f P r) : RejectsBelow q hq f r := by
  intro B hB ho
  by_contra hz
  push Not at hz
  obtain ⟨s,hs⟩ := exists_exactOrd hB
  have hlt := hs.lt_of_ordLT ho
  have hle := h.2.2 B s hs hz
  omega

/-- A finite family may cover infinite classes. The theorem requires an
explicit proof that every nonzero lower-order operator belongs to a class;
merely enumerating found factors does not discharge this premise. -/
theorem minimal_of_finite_cover {ι : Type*} (q : K) (hq : q ≠ 0)
    (f : ℕ → K) (P : Op q) (r : ℕ) (ho : ExactOrd P r) (ha : AnnAll q hq f P)
    (I : Finset ι) (classes : ι → Set (Op q))
    (hcover : ∀ B : Op q, B ≠ 0 → OrdLT B r → ∃ i ∈ I, B ∈ classes i)
    (hwitness : ∀ i ∈ I, ∀ B ∈ classes i, ∃ n, PolynomialOreAction.act q hq B f n ≠ 0) :
    Minimal q hq f P r := by
  apply minimal_of_rejectsBelow q hq f P r ho ha
  intro B hB hb
  obtain ⟨i,hi,hBi⟩ := hcover B hB hb
  exact hwitness i hi B hBi

/-- Minimal E-order is unique; this says nothing about equality of operators. -/
theorem Minimal.order_unique (q : K) (hq : q ≠ 0) (f : ℕ → K)
    (P B : Op q) (r s : ℕ) (hP : Minimal q hq f P r)
    (hB : Minimal q hq f B s) : r = s :=
  Nat.le_antisymm (hP.2.2 B s hB.1 hB.2.1) (hB.2.2 P r hP.1 hP.2.1)

/-- A first-order recurrence with regular trailing coefficient propagates a
single nonzero value forwards. No nonzero leading coefficient is needed. -/
theorem nonzero_tail_of_first_order (f a₀ a₁ : ℕ → K) (N₀ : ℕ)
    (hrec : ∀ n, N₀ ≤ n → a₀ n*f n+a₁ n*f (n+1)=0)
    (htrail : ∀ n, N₀ ≤ n → a₀ n ≠ 0) (hf : f N₀ ≠ 0) :
    ∀ n, N₀ ≤ n → f n ≠ 0 := by
  have h : ∀ k, f (N₀+k) ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      intro hz
      have he := hrec (N₀+k) (by omega)
      have hz' : f (N₀+k+1)=0 := by simpa [Nat.add_assoc] using hz
      rw [hz',mul_zero,add_zero] at he
      exact (mul_ne_zero (htrail _ (by omega)) ih) he
  intro n hn
  simpa only [Nat.add_sub_of_le hn] using h (n-N₀)

/-- Generic q and a nonzero tail exclude every nonzero order-zero polynomial
operator by an actual nonzero residual witness. -/
theorem rejects_order_zero (q : K) [QGeneric q] (f : ℕ → K) (N₀ : ℕ)
    (hf : ∀ n, N₀ ≤ n → f n ≠ 0) :
    RejectsBelow q (QGeneric.ne_zero (q:=q)) f 1 := by
  classical
  intro B hB ho
  have he : B = SkewPolynomial.monomial 0 (B.coeff 0) := by
    apply SkewPolynomial.ext_iff.mpr
    intro j
    by_cases hj : j=0
    · subst j; simp
    · rw [ho j (by omega),SkewPolynomial.coeff_monomial,if_neg (Ne.symm hj)]
  have hc : B.coeff 0 ≠ 0 := by
    intro hz
    apply hB
    rw [he,hz]
    simp
  let p := (QPolynomial.ofPoly q).symm (B.coeff 0)
  have hp : p ≠ 0 := (QPolynomial.ofPoly q).symm.map_ne_zero_iff.mpr hc
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (eventually_eval_ne_zero q hp)
  refine ⟨max N N₀,?_⟩
  rw [he,PolynomialOreAction.act_monomial]
  change p.eval (q^max N N₀)*f (max N N₀+0) ≠ 0
  exact mul_ne_zero (hN _ (le_max_left _ _)) (by simpa using hf _ (le_max_right _ _))

/-- Useful first-order certificate: all-index annihilation plus a certified
nonzero tail gives minimal pointwise E-order one. -/
theorem first_order_minimal (q : K) [QGeneric q] (f : ℕ → K)
    (P : Op q) (ho : ExactOrd P 1)
    (ha : AnnAll q (QGeneric.ne_zero (q:=q)) f P)
    (N₀ : ℕ) (hf : ∀ n, N₀ ≤ n → f n ≠ 0) :
    Minimal q (QGeneric.ne_zero (q:=q)) f P 1 :=
  minimal_of_rejectsBelow q _ f P 1 ho ha (rejects_order_zero q f N₀ hf)

/-- The scalar that removes a finite exceptional prefix. It has E-order zero,
although its Q-degree can increase with the prefix length. -/
def prefixRepair (q : K) (N₀ : ℕ) : K[X] :=
  ∏ n ∈ Finset.range N₀, (Polynomial.X-Polynomial.C (q^n))

theorem prefixRepair_ne_zero (q : K) (N₀ : ℕ) : prefixRepair q N₀ ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro n _
  exact (Polynomial.monic_X_sub_C _).ne_zero

theorem prefixRepair_eval_zero (q : K) (N₀ n : ℕ) (hn : n < N₀) :
    (prefixRepair q N₀).eval (q^n) = 0 := by
  rw [prefixRepair,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
  simp

/-- Repairing finitely many residual indices preserves exact E-order. The
right factor B itself is not asserted to annihilate the prefix. -/
theorem repair_eventual_annihilator (q : K) (hq : q ≠ 0) (f : ℕ → K)
    (B : Op q) (r N₀ : ℕ) (ho : ExactOrd B r)
    (htail : ∀ n, N₀ ≤ n → PolynomialOreAction.act q hq B f n = 0) :
    let D := SkewPolynomial.monomial 0 (QPolynomial.ofPoly q (prefixRepair q N₀))
    ExactOrd (D*B) r ∧ AnnAll q hq f (D*B) := by
  dsimp only
  have hc : QPolynomial.ofPoly q (prefixRepair q N₀) ≠ 0 :=
    (QPolynomial.ofPoly q).map_ne_zero_iff.mpr (prefixRepair_ne_zero q N₀)
  constructor
  · constructor
    · intro j hj
      rw [coeff_monomial_mul]
      simp [ho.1 j hj]
    · rw [coeff_monomial_mul]
      simpa using mul_ne_zero hc ho.2
  · intro n
    rw [PolynomialOreAction.act_mul,PolynomialOreAction.act_monomial,QPolynomial.eval_ofPoly,Nat.add_zero]
    by_cases hn : n < N₀
    · rw [prefixRepair_eval_zero q N₀ n hn,zero_mul]
    · rw [htail n (by omega),mul_zero]

end
end JonesRec.Ore.PointwiseMinimal
#print axioms JonesRec.Ore.PointwiseMinimal.minimal_of_finite_cover
#print axioms JonesRec.Ore.PointwiseMinimal.first_order_minimal
#print axioms JonesRec.Ore.PointwiseMinimal.repair_eventual_annihilator
