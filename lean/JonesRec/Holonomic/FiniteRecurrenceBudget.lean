import JonesRec.Holonomic.RationalOreCommonMultiple

namespace JonesRec.Holonomic.PolynomialOreAction
open Polynomial SkewPolynomial JonesRec.Ore
noncomputable section

/-- The numerical data retained by quantitative mixed-source induction. -/
structure RecurrenceBudget where
  onset : ℕ
  order : ℕ
  qDegree : ℕ
  height : ℕ
  deriving DecidableEq, Repr

def RecurrenceBudget.merge (B : ℕ) (a b : RecurrenceBudget) : RecurrenceBudget where
  onset := max a.onset b.onset
  order := a.order+b.order
  qDegree := (a.order+b.order+2)*max a.qDegree b.qDegree+max a.qDegree b.qDegree
  height := commonMultipleHeight a.order b.order (max a.qDegree b.qDegree)
    (max a.height b.height) B

def RecurrenceBudget.zero : RecurrenceBudget := ⟨0,0,0,0⟩

def RecurrenceBudget.finiteSum (B : ℕ) (a : RecurrenceBudget) : ℕ → RecurrenceBudget
  | 0 => .zero
  | n+1 => .merge B a (finiteSum B a n)

variable {R : Type*} [Field R] {q : RatFunc R}

def HasRecurrenceBudget (q : RatFunc R) (hq : q ≠ 0)
    (f : ℕ → RatFunc R) (b : RecurrenceBudget) : Prop :=
  ∃ P : Op q, P ≠ 0 ∧ OrdLT P (b.order+1) ∧ CoeffQBound P b.qDegree ∧
    (∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly q).symm (P.coeff j)).coeff k) b.height) ∧
    ∀ n, b.onset ≤ n → act q hq P f n = 0

lemma act_zero_tail (hq : q ≠ 0) (P : Op q) (f : ℕ → RatFunc R) (s : ℕ)
    (hf : ∀ n, s ≤ n → f n = 0) : ∀ n, s ≤ n → act q hq P f n = 0 := by
  intro n hn
  induction P using SkewPolynomial.induction with
  | h0 => simp
  | ha k c P _ _ ih =>
    rw [map_add]
    change act q hq (SkewPolynomial.monomial k c) f n + act q hq P f n = 0
    rw [act_monomial,hf (n+k) (by omega),mul_zero,zero_add,ih]

/-- Eventual annihilation is stable under left multiplication without adding
an onset: Ore shifts only move to later indices. -/
lemma left_multiple_zero_tail (hq : q ≠ 0) (U P : Op q) (f : ℕ → RatFunc R) (s : ℕ)
    (hf : ∀ n, s ≤ n → act q hq P f n = 0) :
    ∀ n, s ≤ n → act q hq (U*P) f n = 0 := by
  rw [act_mul]
  exact act_zero_tail hq U _ s hf

/-- A quantified eventual recurrence for a sum, with an entirely numerical
budget recursion. Neither the sum's recurrence nor a common multiple is an
input; both are supplied by bounded coefficient-space dimension counting. -/
theorem HasRecurrenceBudget.add (hq : q ≠ 0) (hbase : RatFuncHeight.Bounded q B)
    {f g : ℕ → RatFunc R} {a b : RecurrenceBudget}
    (hf : HasRecurrenceBudget q hq f a) (hg : HasRecurrenceBudget q hq g b) :
    HasRecurrenceBudget q hq (f+g) (a.merge B b) := by
  obtain ⟨P,hPn,hPo,hPD,hPH,hPf⟩ := hf
  obtain ⟨Q,hQn,hQo,hQD,hQH,hQg⟩ := hg
  obtain ⟨T,hT,hTo,hTD,hTH,U,V,hU,hV⟩ :=
    exists_height_bounded_common_left_multiple_of_order_bounds hq hbase P Q
      a.order b.order (max a.qDegree b.qDegree) (max a.height b.height)
      hPn hQn hPo hQo
      (fun j => (hPD j).trans (le_max_left _ _))
      (fun j => (hQD j).trans (le_max_right _ _))
      (fun j k => RatFuncHeight.mono (hPH j k) (le_max_left _ _))
      (fun j k => RatFuncHeight.mono (hQH j k) (le_max_right _ _))
  refine ⟨T,hT,hTo,hTD,hTH,?_⟩
  intro n hn
  have hfn : act q hq T f n = 0 := by
    rw [←hU]
    exact left_multiple_zero_tail hq U P f a.onset hPf n
      (le_trans (le_max_left _ _) hn)
  have hgn : act q hq T g n = 0 := by
    rw [←hV]
    exact left_multiple_zero_tail hq V Q g b.onset hQg n
      (le_trans (le_max_right _ _) hn)
  change ((act q hq T) (f+g)) n = 0
  rw [map_add]
  exact add_eq_zero_iff_eq_neg.mpr (by simp only [hfn,hgn,neg_zero])

lemma zero_hasRecurrenceBudget (hq : q ≠ 0) :
    HasRecurrenceBudget q hq (0 : ℕ → RatFunc R) RecurrenceBudget.zero := by
  refine ⟨1,one_ne_zero,?_,?_,?_,?_⟩
  · intro j hj
    simp only [SkewPolynomial.coeff_one]
    rw [if_neg (by dsimp [RecurrenceBudget.zero] at hj; omega)]
  · intro j
    by_cases hj : j = 0
    · subst j; simp [RecurrenceBudget.zero]
    · simp [SkewPolynomial.coeff_one,hj,RecurrenceBudget.zero,eq_comm]
  · intro j k
    by_cases hj : j = 0
    · subst j
      by_cases hk : k = 0
      · subst k; simpa [RecurrenceBudget.zero] using RatFuncHeight.one (K:=R)
      · simpa [hk,eq_comm,Polynomial.coeff_one,RecurrenceBudget.zero] using RatFuncHeight.zero (K:=R)
    · simpa [SkewPolynomial.coeff_one,hj,eq_comm,RecurrenceBudget.zero] using RatFuncHeight.zero (K:=R)
  · intro n _
    simp

/-- Finite boundary families with a uniform source budget have a computable
sum budget. Every closure uses proved nonzero common multiples internally. -/
theorem HasRecurrenceBudget.finset_sum {ι : Type*}
    (hq : q ≠ 0) (hbase : RatFuncHeight.Bounded q B)
    (I : Finset ι) (f : ι → ℕ → RatFunc R) (a : RecurrenceBudget)
    (hf : ∀ i ∈ I, HasRecurrenceBudget q hq (f i) a) :
    HasRecurrenceBudget q hq (∑ i ∈ I, f i) (a.finiteSum B I.card) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa [RecurrenceBudget.finiteSum] using zero_hasRecurrenceBudget hq
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,RecurrenceBudget.finiteSum]
    exact (hf i (Finset.mem_insert_self _ _)).add hq hbase
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
/-- Applying a guessed operator changes only numerical budgets. The residual
recurrence is existential and never recovered by a second solver run. -/
def RecurrenceBudget.applyOperator (B : ℕ) (a : RecurrenceBudget)
    (gOrder gDegree gHeight : ℕ) : RecurrenceBudget where
  onset := a.onset
  order := a.order
  qDegree := (a.order+gOrder+2)*max a.qDegree gDegree
  height := commonMultiplierHeight a.order gOrder (max a.qDegree gDegree)
    (max a.height gHeight) B

theorem HasRecurrenceBudget.apply_operator
    (hq : q ≠ 0) (hbase : RatFuncHeight.Bounded q B)
    {f : ℕ → RatFunc R} {a : RecurrenceBudget}
    (hf : HasRecurrenceBudget q hq f a)
    (G : Op q) (gOrder gDegree gHeight : ℕ) (hG : G ≠ 0)
    (hGo : OrdLT G (gOrder+1)) (hGD : CoeffQBound G gDegree)
    (hGH : ∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly q).symm (G.coeff j)).coeff k) gHeight) :
    HasRecurrenceBudget q hq (act q hq G f)
      (a.applyOperator B gOrder gDegree gHeight) := by
  obtain ⟨P,hPn,hPo,hPD,hPH,hPf⟩ := hf
  obtain ⟨m,hm⟩ := exists_exactOrd hPn
  obtain ⟨n,hn⟩ := exists_exactOrd hG
  have hma : m ≤ a.order := by
    by_contra h
    exact hm.2 (hPo _ (by omega))
  have hng : n ≤ gOrder := by
    by_contra h
    exact hn.2 (hGo _ (by omega))
  let D := max a.qDegree gDegree
  let H := max a.height gHeight
  obtain ⟨u,v,huD,hvD,huH,hvH,hu,hv,he⟩ :=
    exists_height_bounded_common_left_multipliers hq hbase P G m n D H hm hn
      (fun j => (hPD j).trans (le_max_left _ _))
      (fun j => (hGD j).trans (le_max_right _ _))
      (fun j k => RatFuncHeight.mono (hPH j k) (le_max_left _ _))
      (fun j k => RatFuncHeight.mono (hGH j k) (le_max_right _ _))
  have hheight : commonMultiplierHeight m n D H B ≤
      commonMultiplierHeight a.order gOrder D H B := by
    unfold commonMultiplierHeight
    gcongr
  refine ⟨ofCoefficients q v,hv,?_,?_,?_,?_⟩
  · exact (ofCoefficients_ordLT q v).mono (by dsimp [RecurrenceBudget.applyOperator]; omega)
  · intro j
    have hh := ofCoefficients_CoeffQBound q v hvD j
    exact hh.trans (by dsimp [RecurrenceBudget.applyOperator,D]; gcongr)
  · intro j k
    exact RatFuncHeight.mono (ofCoefficients_coefficient_height (q:=q) v _ hvH j k) hheight
  · intro j hj
    rw [←act_mul,←he]
    exact left_multiple_zero_tail hq (ofCoefficients q u) P f a.onset hPf j hj
theorem HasRecurrenceBudget.mono (hq : q ≠ 0) {f : ℕ → RatFunc R}
    {a b : RecurrenceBudget} (h : HasRecurrenceBudget q hq f a)
    (hs : a.onset ≤ b.onset) (ho : a.order ≤ b.order)
    (hD : a.qDegree ≤ b.qDegree) (hH : a.height ≤ b.height) :
    HasRecurrenceBudget q hq f b := by
  obtain ⟨P,hP,hPo,hPD,hPH,hPf⟩ := h
  exact ⟨P,hP,hPo.mono (by omega),fun j => (hPD j).trans hD,
    fun j k => RatFuncHeight.mono (hPH j k) hH,
    fun n hn => hPf n (hs.trans hn)⟩

def RecurrenceBudget.sup {ι : Type*} (I : Finset ι) (b : ι → RecurrenceBudget) : RecurrenceBudget where
  onset := I.sup (fun i => (b i).onset)
  order := I.sup (fun i => (b i).order)
  qDegree := I.sup (fun i => (b i).qDegree)
  height := I.sup (fun i => (b i).height)

/-- Heterogeneous finite boundary families first take a computed coordinatewise
maximum, then use the uniform finite-sum budget. -/
theorem HasRecurrenceBudget.finset_sum_variable {ι : Type*}
    (hq : q ≠ 0) (hbase : RatFuncHeight.Bounded q B)
    (I : Finset ι) (f : ι → ℕ → RatFunc R) (b : ι → RecurrenceBudget)
    (hf : ∀ i ∈ I, HasRecurrenceBudget q hq (f i) (b i)) :
    HasRecurrenceBudget q hq (∑ i ∈ I, f i)
      ((RecurrenceBudget.sup I b).finiteSum B I.card) := by
  apply HasRecurrenceBudget.finset_sum hq hbase I f
  intro i hi
  exact (hf i hi).mono hq (Finset.le_sup (f:=fun i => (b i).onset) hi)
    (Finset.le_sup (f:=fun i => (b i).order) hi)
    (Finset.le_sup (f:=fun i => (b i).qDegree) hi)
    (Finset.le_sup (f:=fun i => (b i).height) hi)

lemma act_congr_tail (hq : q ≠ 0) (P : Op q) (f g : ℕ → RatFunc R) (s : ℕ)
    (hf : ∀ n, s ≤ n → f n = g n) :
    ∀ n, s ≤ n → act q hq P f n = act q hq P g n := by
  intro n hn
  induction P using SkewPolynomial.induction with
  | h0 => simp
  | ha k c P _ _ ih =>
    rw [map_add]
    change act q hq (SkewPolynomial.monomial k c) f n + act q hq P f n =
      act q hq (SkewPolynomial.monomial k c) g n + act q hq P g n
    rw [act_monomial,act_monomial,hf (n+k) (by omega),ih]

def RecurrenceBudget.homogenize (B : ℕ) (boundary : RecurrenceBudget)
    (onset order degree height : ℕ) : RecurrenceBudget where
  onset := max boundary.onset onset
  order := boundary.order+order
  qDegree := boundary.qDegree+degree
  height := (boundary.order+order+1)*((boundary.qDegree+degree+1)*
    (boundary.height+height+(boundary.order+order)*degree*B))

/-- Quantitative eventual homogenization. The premise is the exact
inhomogeneous source identity with its retained boundary; no source
annihilator is assumed. -/
theorem HasRecurrenceBudget.homogenize
    (hq : q ≠ 0) (hbase : RatFuncHeight.Bounded q B)
    {f g : ℕ → RatFunc R} {b : RecurrenceBudget}
    (hg : HasRecurrenceBudget q hq g b)
    (L : Op q) (hL : L ≠ 0) (s l D H : ℕ) (hLo : OrdLT L (l+1))
    (hLD : CoeffQBound L D)
    (hLH : ∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly q).symm (L.coeff j)).coeff k) H)
    (hrel : ∀ n, s ≤ n → act q hq L f n = g n) :
    HasRecurrenceBudget q hq f (b.homogenize B s l D H) := by
  obtain ⟨P,hP,hPo,hPD,hPH,hPg⟩ := hg
  refine ⟨P*L,polynomial_mul_ne_zero hP hL,hPo.mul hLo,hPD.mul hLD,?_,?_⟩
  · exact ore_product_coefficient_height hq hbase P L b.order l b.qDegree D b.height H
      hPo hLo hPD hLD hPH hLH
  · intro n hn
    rw [act_mul]
    rw [act_congr_tail hq P _ _ s hrel n (le_trans (le_max_right _ _) hn)]
    exact hPg n (le_trans (le_max_left _ _) hn)
end
end JonesRec.Holonomic.PolynomialOreAction
#print axioms JonesRec.Holonomic.PolynomialOreAction.HasRecurrenceBudget.finset_sum_variable
#print axioms JonesRec.Holonomic.PolynomialOreAction.HasRecurrenceBudget.homogenize
#print axioms JonesRec.Holonomic.PolynomialOreAction.HasRecurrenceBudget.apply_operator
