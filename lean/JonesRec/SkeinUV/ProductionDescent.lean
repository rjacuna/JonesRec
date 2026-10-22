import JonesRec.SkeinUV.CharacterDictionary

/-! Checked character descent of a rational function given by its finite
numerator and denominator dictionaries. No orbit partition or output equality
is part of the input. The checks derive every required property. -/
namespace JonesRec.SkeinUV.CharacterDescent.ProductionDescent
open WeylDictionary LaurentDictionary CharacterDictionary
noncomputable section

structure Denominator (d : Key →₀ ℚ) where
  key : Key
  coefficient : ℚ
  nonzero : coefficient ≠ 0
  shape : d=Finsupp.single key coefficient

/-- Accept exactly one nonzero denominator monomial. -/
def readDenominator (d : Key →₀ ℚ) : Option (Denominator d) := by
  classical
  exact if h : d.support.card=1 then
    let key := Classical.choose (Finset.card_eq_one.mp h)
    have hs : d.support={key} := Classical.choose_spec (Finset.card_eq_one.mp h)
    have hk : key ∈ d.support := by rw [hs]; simp
    have hn : d key≠0 := Finsupp.mem_support_iff.mp hk
    have he : d=Finsupp.single key (d key) := by
      ext k
      by_cases hkk : k=key
      · subst k; simp
      · have hnot : k ∉ d.support := by rw [hs]; simpa using hkk
        simp [Finsupp.notMem_support_iff.mp hnot,hkk]
    some ⟨key,d key,hn,he⟩
  else none

theorem readDenominator_isSome (d : Key →₀ ℚ) :
    (readDenominator d).isSome=true ↔ d.support.card=1 := by
  classical
  unfold readDenominator
  split <;> simp_all

structure Accepted (num den : Key →₀ ℚ) where
  denominator : Denominator den
  lattice : supportedLattice num denominator.key
  weyl : accepts (groups num denominator.key denominator.coefficient)
  integral : CharacterDictionary.integral (expand (groups num denominator.key denominator.coefficient))

/-- The finite checks mirror descent.descend: Laurent denominator, exponent
lattice, sign-orbit equality, and integral accumulated output coefficients. -/
def run (num den : Key →₀ ℚ) : Option (Accepted num den) := by
  classical
  exact match readDenominator den with
  | none => none
  | some d =>
    if hl : supportedLattice num d.key then
      if hw : accepts (groups num d.key d.coefficient) then
        if hi : CharacterDictionary.integral (expand (groups num d.key d.coefficient)) then
          some ⟨d,hl,hw,hi⟩
        else none
      else none
    else none

def Accepted.output {num den : Key →₀ ℚ} (C : Accepted num den) : OutputKey →₀ ℤ :=
  integerOutput (expand (groups num C.denominator.key C.denominator.coefficient))

def output (num den : Key →₀ ℚ) : Option (OutputKey →₀ ℤ) := (run num den).map Accepted.output


theorem run_isSome (num den : Key →₀ ℚ) :
    (run num den).isSome=true ↔ ∃ d : Denominator den,
      readDenominator den=some d ∧ supportedLattice num d.key ∧
      accepts (groups num d.key d.coefficient) ∧
      CharacterDictionary.integral (expand (groups num d.key d.coefficient)) := by
  classical
  cases hd : readDenominator den with
  | none => simp [run,hd]
  | some d =>
    by_cases hl : supportedLattice num d.key
    · by_cases hw : accepts (groups num d.key d.coefficient)
      · by_cases hi : CharacterDictionary.integral (expand (groups num d.key d.coefficient))
        · simp [run,hd,hl,hw,hi]
        · simp [run,hd,hl,hw,hi]
      · simp [run,hd,hl,hw]
    · simp [run,hd,hl]

theorem rejects_nonmonomial (num den : Key →₀ ℚ) (h : den.support.card≠1) :
    output num den=none := by
  classical
  simp [output,run,readDenominator,h]

/-- The dictionary's b-prime field is zero and the y exponent is nonnegative. -/
def serializedKey (k : OutputKey) : ℤ × ℕ × ℕ × ℕ := (k.1,k.2.1,0,k.2.2)

variable {K : Type*} [Field K]

def evaluateInteger (p : OutputKey →₀ ℤ) (A : Kˣ) (x y : K) : K :=
  p.sum fun k c => (c:K) * ((A^k.1:Kˣ):K) * x^k.2.1 * y^k.2.2

theorem evaluateInteger_output {num den : Key →₀ ℚ} (C : Accepted num den)
    (f : ℚ →+* K) (A : Kˣ) (x y : K) :
    evaluateInteger C.output A x y =
      evaluateMap f (expand (groups num C.denominator.key C.denominator.coefficient)) A x y := by
  classical
  unfold evaluateInteger Accepted.output integerOutput
  rw [Finsupp.sum_mapRange_index (by simp)]
  apply Finsupp.sum_congr
  intro k hk
  have hh:=congrArg f (integerOutput_coeff _ C.integral k)
  simp only [map_intCast,integerOutput,Finsupp.mapRange_apply] at hh
  rw [hh]

/-- Complete accepted-input correctness, for arbitrary formal units over a
field admitting the rational coefficients. Denominator division, lattice
transport, the derived Weyl partition, accumulated output and integer casting
are composed here. The only premise is successful finite checking. -/
theorem Accepted.correct {num den : Key →₀ ℚ} (C : Accepted num den)
    (f : ℚ →+* K) (A u v : Kˣ) :
    evaluateInteger C.output A
      (-(((A^(2:ℤ)*u^(2:ℤ):Kˣ):K)+(((A^(2:ℤ)*u^(2:ℤ))⁻¹:Kˣ):K)))
      (-(((A^(2:ℤ)*v^(4:ℤ):Kˣ):K)+(((A^(2:ℤ)*v^(4:ℤ))⁻¹:Kˣ):K))) =
        rawValue f num A u v / rawValue f den A u v := by
  rw [evaluateInteger_output C f,correctMap f _ C.weyl,
    ← valueMap_groups f _ _ _ C.lattice,valueMap_quotient]
  congr 1
  conv_rhs => rw [C.denominator.shape]
  simp [rawValue]

theorem output_correct {num den : Key →₀ ℚ} {out : OutputKey →₀ ℤ}
    (h : output num den=some out) (f : ℚ →+* K) (A u v : Kˣ) :
    evaluateInteger out A
      (-(((A^(2:ℤ)*u^(2:ℤ):Kˣ):K)+(((A^(2:ℤ)*u^(2:ℤ))⁻¹:Kˣ):K)))
      (-(((A^(2:ℤ)*v^(4:ℤ):Kˣ):K)+(((A^(2:ℤ)*v^(4:ℤ))⁻¹:Kˣ):K))) =
        rawValue f num A u v / rawValue f den A u v := by
  unfold output at h
  cases hc : run num den with
  | none => simp [hc] at h
  | some C =>
    have he : C.output=out := by simpa [hc] using h
    rw [← he]
    exact C.correct f A u v

end
end JonesRec.SkeinUV.CharacterDescent.ProductionDescent
#print axioms JonesRec.SkeinUV.CharacterDescent.ProductionDescent.readDenominator_isSome
#print axioms JonesRec.SkeinUV.CharacterDescent.ProductionDescent.Accepted.correct
#print axioms JonesRec.SkeinUV.CharacterDescent.ProductionDescent.output_correct

namespace JonesRec.SkeinUV.CharacterDescent.ProductionDescent
open WeylDictionary LaurentDictionary
noncomputable section

theorem Denominator.key_of_single (k : Key) (c : ℚ) (hc : c≠0)
    (D : Denominator (Finsupp.single k c)) : D.key=k := by
  have h := congrArg Finsupp.support D.shape
  simpa only [Finsupp.support_single_ne_zero _ hc,
    Finsupp.support_single_ne_zero _ D.nonzero,Finset.singleton_inj] using h.symm

theorem Denominator.coefficient_of_single (k : Key) (c : ℚ) (hc : c≠0)
    (D : Denominator (Finsupp.single k c)) : D.coefficient=c := by
  have h := congrArg (fun p : Key →₀ ℚ => p k) D.shape
  simpa [D.key_of_single k c hc] using h.symm

theorem Accepted.denominator_ne_zero {K : Type*} [Field K] {num den : Key →₀ ℚ}
    (C : Accepted num den) (f : ℚ →+* K) (A u v : Kˣ) : rawValue f den A u v≠0 := by
  have h : rawValue f den A u v = f C.denominator.coefficient *
      monomial A u v C.denominator.key := by
    conv_lhs => rw [C.denominator.shape]
    simp [rawValue]
  rw [h]
  exact mul_ne_zero ((map_ne_zero f).mpr C.denominator.nonzero)
    (mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (Units.ne_zero _))

end
end JonesRec.SkeinUV.CharacterDescent.ProductionDescent
#print axioms JonesRec.SkeinUV.CharacterDescent.ProductionDescent.run_isSome
#print axioms JonesRec.SkeinUV.CharacterDescent.ProductionDescent.Accepted.denominator_ne_zero
