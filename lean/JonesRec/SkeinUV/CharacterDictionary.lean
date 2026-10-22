import JonesRec.SkeinUV.LaurentDictionary

/-! The literal coefficient accumulation in character descent, including
cancellation before the integrality test. Output keys store (A,x,y) exponents;
the production b-prime slot is identically zero. -/
namespace JonesRec.SkeinUV.CharacterDescent.CharacterDictionary
open scoped BigOperators
open WeylDictionary
open Polynomial
noncomputable section
abbrev OutputKey := ℤ × ℕ × ℕ
variable {K : Type*} [CommRing K]

def expand (d : Key →₀ K) : OutputKey →₀ K :=
  ∑ r ∈ keys d,
    ∑ b ∈ (orbitPolynomial (K:=K) r.2.1).support,
      ∑ c ∈ (orbitPolynomial (K:=K) r.2.2).support,
        Finsupp.single (r.1,b,c)
          (d (representative r) * (orbitPolynomial r.2.1).coeff b * (orbitPolynomial r.2.2).coeff c)

def evaluate (p : OutputKey →₀ K) (A : Kˣ) (x y : K) : K :=
  p.sum fun k c => c * ((A^k.1:Kˣ):K) * x^k.2.1 * y^k.2.2

theorem evaluate_single (k : OutputKey) (c : K) (A : Kˣ) (x y : K) :
    evaluate (Finsupp.single k c) A x y = c * ((A^k.1:Kˣ):K) * x^k.2.1 * y^k.2.2 := by
  apply Finsupp.sum_single_index
  simp

theorem evaluate_sum {I : Type*} (s : Finset I) (p : I → OutputKey →₀ K)
    (A : Kˣ) (x y : K) : evaluate (∑ i ∈ s, p i) A x y = ∑ i ∈ s, evaluate (p i) A x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evaluate]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    exact Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem evaluate_expand (d : Key →₀ K) (A : Kˣ) (x y : K) :
    evaluate (expand d) A x y =
      ∑ r ∈ keys d, d (representative r) * ((A^r.1:Kˣ):K) *
        (orbitPolynomial r.2.1).eval x * (orbitPolynomial r.2.2).eval y := by
  classical
  unfold expand
  rw [evaluate_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp_rw [evaluate_sum,evaluate_single]
  simp only [Polynomial.eval_eq_sum,Polynomial.sum_def]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem correct (d : Key →₀ K) (h : accepts d) (A z w : Kˣ) :
    evaluate (expand d) A (-((z:K)+((z⁻¹:Kˣ):K))) (-((w:K)+((w⁻¹:Kˣ):K))) =
      d.sum (fun k c => c * monomial A z w k) := by
  rw [evaluate_expand]
  exact (descent d h A z w).symm

def integral (p : OutputKey →₀ ℚ) : Prop := ∀ k ∈ p.support, (p k).den=1

def integerOutput (p : OutputKey →₀ ℚ) : OutputKey →₀ ℤ := p.mapRange Rat.num (by simp)

theorem integerOutput_coeff (p : OutputKey →₀ ℚ) (h : integral p) (k : OutputKey) :
    ((integerOutput p k : ℤ):ℚ)=p k := by
  simp only [integerOutput,Finsupp.mapRange_apply]
  by_cases hk : k ∈ p.support
  · exact (Rat.den_eq_one_iff _).mp (h k hk)
  · rw [Finsupp.notMem_support_iff.mp hk]; rfl

theorem integral_iff (p : OutputKey →₀ ℚ) : integral p ↔
    ∀ k, ((integerOutput p k : ℤ):ℚ)=p k := by
  constructor
  · exact integerOutput_coeff p
  · intro h k hk
    exact (Rat.den_eq_one_iff _).mpr (h k)

end
end JonesRec.SkeinUV.CharacterDescent.CharacterDictionary
#print axioms JonesRec.SkeinUV.CharacterDescent.CharacterDictionary.correct
#print axioms JonesRec.SkeinUV.CharacterDescent.CharacterDictionary.integerOutput_coeff

namespace JonesRec.SkeinUV.CharacterDescent.CharacterDictionary
open scoped BigOperators
open WeylDictionary Polynomial
noncomputable section
variable {K L : Type*} [CommRing K] [CommRing L]

/-- Evaluate the source coefficient dictionary in any coefficient algebra.
This keeps A,z,w formal; the result is not restricted to rational samples. -/
def evaluateMap (f : K →+* L) (p : OutputKey →₀ K) (A : Lˣ) (x y : L) : L :=
  p.sum fun k c => f c * ((A^k.1:Lˣ):L) * x^k.2.1 * y^k.2.2

theorem tracePair_eval₂ (f : K →+* L) (z zi : L) (hz : z*zi=1) (n : ℕ) :
    (tracePair (K:=K) n).1.eval₂ f (-(z+zi))=z^n+zi^n ∧
    (tracePair (K:=K) n).2.eval₂ f (-(z+zi))=z^(n+1)+zi^(n+1) := by
  induction n with
  | zero => constructor <;> simp [map_ofNat] <;> ring
  | succ n ih =>
    constructor
    · simpa only [tracePair_succ] using ih.2
    · simp only [tracePair_succ,eval₂_sub,eval₂_mul,eval₂_neg,eval₂_X]
      rw [ih.1,ih.2]
      simpa only [neg_neg,Nat.add_assoc] using reciprocal_step z zi hz n

theorem orbitPolynomial_eval₂ (f : K →+* L) (z zi : L) (hz : z*zi=1) (n : ℕ) :
    (orbitPolynomial (K:=K) n).eval₂ f (-(z+zi))=if n=0 then 1 else z^n+zi^n := by
  by_cases hn : n=0
  · simp [orbitPolynomial,hn]
  · simp only [orbitPolynomial,if_neg hn]
    exact (tracePair_eval₂ f z zi hz n).1

theorem evaluateMap_single (f : K →+* L) (k : OutputKey) (c : K) (A : Lˣ) (x y : L) :
    evaluateMap f (Finsupp.single k c) A x y=f c * ((A^k.1:Lˣ):L) * x^k.2.1 * y^k.2.2 := by
  apply Finsupp.sum_single_index
  simp

theorem evaluateMap_sum (f : K →+* L) {I : Type*} (s : Finset I) (p : I → OutputKey →₀ K)
    (A : Lˣ) (x y : L) : evaluateMap f (∑ i ∈ s, p i) A x y=∑ i ∈ s, evaluateMap f (p i) A x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evaluateMap]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    exact Finsupp.sum_add_index' (by simp) (by intros; simp [map_add,add_mul])

theorem evaluateMap_expand (f : K →+* L) (d : Key →₀ K) (A : Lˣ) (x y : L) :
    evaluateMap f (expand d) A x y =
      ∑ r ∈ keys d, f (d (representative r)) * ((A^r.1:Lˣ):L) *
        (orbitPolynomial (K:=K) r.2.1).eval₂ f x * (orbitPolynomial (K:=K) r.2.2).eval₂ f y := by
  classical
  unfold expand
  rw [evaluateMap_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp_rw [evaluateMap_sum,evaluateMap_single]
  simp only [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  simp only [map_mul]
  ring

theorem correctMap (f : K →+* L) (d : Key →₀ K) (h : accepts d) (A z w : Lˣ) :
    evaluateMap f (expand d) A (-((z:L)+((z⁻¹:Lˣ):L))) (-((w:L)+((w⁻¹:Lˣ):L))) =
      d.sum (fun k c => f c * monomial A z w k) := by
  classical
  rw [evaluateMap_expand,partition d (fun k c => f c*monomial A z w k) (by simp)]
  apply Finset.sum_congr rfl
  intro r hr
  have hc : (∑ k ∈ orbit r, f (d k)*monomial A z w k)=
      f (d (representative r)) * ∑ k ∈ orbit r, monomial A z w k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [h r hr k hk]
  rw [hc,orbit_sum,orbitPolynomial_eval₂ f _ _ (Units.mul_inv z),
    orbitPolynomial_eval₂ f _ _ (Units.mul_inv w)]
  ring

end
end JonesRec.SkeinUV.CharacterDescent.CharacterDictionary
#print axioms JonesRec.SkeinUV.CharacterDescent.CharacterDictionary.correctMap
