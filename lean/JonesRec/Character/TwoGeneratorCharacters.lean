import JonesRec.Character.TorusTrace
import JonesRec.Character.CharacterPullback

/-! Trace coordinates of arbitrary two-generator SL(2) representations.
An explicit four-term matrix normal form proves that the three traces
tr(A), tr(B), tr(AB) determine every word trace, over any commutative ring. -/
namespace JonesRec.Character.TwoGenerator
open Riley TorusTrace

abbrev Coeff (R : Type*) := Fin 4 → R

def value {R : Type*} [CommRing R] (A B : Mat R) (c : Coeff R) : Mat R :=
  c 0 • 1 + c 1 • A + c 2 • B + c 3 • (A*B)

def leftA {R : Type*} [CommRing R] (x : R) (c : Coeff R) : Coeff R :=
  ![-c 1,c 0+x*c 1,-c 3,c 2+x*c 3]

def leftB {R : Type*} [CommRing R] (x y z : R) (c : Coeff R) : Coeff R :=
  ![(z-x*y)*c 1-c 2-x*c 3,y*c 1+c 3,c 0+x*c 1+y*c 2+z*c 3,-c 1]

def step {R : Type*} [CommRing R] (x y z : R) (a : Bool × Bool) (c : Coeff R) : Coeff R :=
  if a.1 then (if a.2 then leftA x c else x • c-leftA x c)
  else (if a.2 then leftB x y z c else y • c-leftB x y z c)

def coefficients {R : Type*} [CommRing R] (x y z : R) : List (Bool × Bool) → Coeff R
  | [] => ![1,0,0,0]
  | a::w => step x y z a (coefficients x y z w)

def wordMatrix {R : Type*} [CommRing R] (A B : SL2 R) (w : List (Bool × Bool)) : Mat R :=
  ((w.map fun a => if a.1 then (if a.2 then A else A⁻¹)
    else (if a.2 then B else B⁻¹)).prod : SL2 R)

theorem reverse_product {R : Type*} [CommRing R] (A B : Mat R) :
    B*A = -(A*B) + Matrix.trace B • A + Matrix.trace A • B +
      (Matrix.trace (A*B)-Matrix.trace A*Matrix.trace B) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two] <;> ring

theorem leftA_value {R : Type*} [CommRing R] (A B : Mat R) (hA : A.det=1) (c : Coeff R) :
    value A B (leftA (Matrix.trace A) c) = A*value A B c := by
  simp only [value, leftA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_add, mul_smul_comm, mul_one]
  rw [← mul_assoc A A B, ← pow_two A, quadratic, hA, one_smul]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  module

theorem leftB_value {R : Type*} [CommRing R] (A B : Mat R) (hB : B.det=1) (c : Coeff R) :
    value A B (leftB (Matrix.trace A) (Matrix.trace B) (Matrix.trace (A*B)) c) =
      B*value A B c := by
  simp only [value, leftB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_add, mul_smul_comm, mul_one]
  rw [← mul_assoc B A B, sandwich, hB, one_smul, adjugate_trace,
    Matrix.trace_mul_comm B A, ← pow_two B, quadratic, hB, one_smul, reverse_product A B]
  module

theorem value_sub {R : Type*} [CommRing R] (A B : Mat R) (c d : Coeff R) :
    value A B (c-d)=value A B c-value A B d := by simp [value, sub_smul]; module

theorem value_smul {R : Type*} [CommRing R] (A B : Mat R) (r : R) (c : Coeff R) :
    value A B (r • c)=r • value A B c := by simp [value, smul_smul, smul_add]

theorem step_value {R : Type*} [CommRing R] (A B : SL2 R) (a : Bool × Bool) (c : Coeff R) :
    value A B (step (Matrix.trace (A : Mat R)) (Matrix.trace (B : Mat R))
      (Matrix.trace ((A : Mat R)*(B : Mat R))) a c) =
      (if a.1 then (if a.2 then (A : Mat R) else (A⁻¹ : SL2 R))
        else (if a.2 then (B : Mat R) else (B⁻¹ : SL2 R))) * value A B c := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [step, Bool.false_eq_true, ↓reduceIte, value_sub, value_smul,
      leftA_value _ _ A.property, leftB_value _ _ B.property,
      Matrix.SpecialLinearGroup.coe_inv, adjugate_trace]
  all_goals simp only [sub_mul, smul_mul_assoc, one_mul]

/-- Every matrix word has a normal form with coefficients depending only on
the three trace coordinates. -/
theorem word_normal_form {R : Type*} [CommRing R] (A B : SL2 R) (w : List (Bool × Bool)) :
    wordMatrix A B w = value A B (coefficients (Matrix.trace (A : Mat R))
      (Matrix.trace (B : Mat R)) (Matrix.trace ((A : Mat R)*(B : Mat R))) w) := by
  induction w with
  | nil => simp [wordMatrix, coefficients, value]
  | cons a w ih =>
    simp only [wordMatrix, List.map_cons, List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul] at ih ⊢
    rw [ih, coefficients, step_value]
    rcases a with ⟨a,b⟩
    cases a <;> cases b <;> rfl

theorem trace_value {R : Type*} [CommRing R] (A B : Mat R) (c : Coeff R) :
    Matrix.trace (value A B c) = 2*c 0 + Matrix.trace A*c 1 +
      Matrix.trace B*c 2 + Matrix.trace (A*B)*c 3 := by
  simp [value, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  ring

theorem word_trace_eq {R : Type*} [CommRing R] (A B C D : SL2 R)
    (hA : Matrix.trace (A : Mat R)=Matrix.trace (C : Mat R))
    (hB : Matrix.trace (B : Mat R)=Matrix.trace (D : Mat R))
    (hAB : Matrix.trace ((A : Mat R)*(B : Mat R))=Matrix.trace ((C : Mat R)*(D : Mat R)))
    (w : List (Bool × Bool)) : Matrix.trace (wordMatrix A B w)=Matrix.trace (wordMatrix C D w) := by
  rw [word_normal_form, word_normal_form, trace_value, trace_value, hA, hB, hAB]


def pairLift {R : Type*} [CommRing R] (A B : SL2 R) : FreeGroup Bool →* SL2 R :=
  FreeGroup.lift (fun b => if b then A else B)

theorem wordMatrix_lift {R : Type*} [CommRing R] (A B : SL2 R) (w : List (Bool × Bool)) :
    wordMatrix A B w = (pairLift A B (FreeGroup.mk w) : Mat R) := by
  rw [pairLift, FreeGroup.lift_mk]
  apply congrArg (fun C : SL2 R => (C : Mat R))
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨a,b⟩ _
  cases a <;> cases b <;> rfl

theorem lift_character_eq {K : Type*} [Field K] (A B C D : SL2 K)
    (hA : Matrix.trace (A : Mat K)=Matrix.trace (C : Mat K))
    (hB : Matrix.trace (B : Mat K)=Matrix.trace (D : Mat K))
    (hAB : Matrix.trace ((A : Mat K)*(B : Mat K))=Matrix.trace ((C : Mat K)*(D : Mat K))) :
    character (pairLift A B) = character (pairLift C D) := by
  funext g
  induction g using Quot.inductionOn with
  | h w =>
    change Matrix.trace (pairLift A B (FreeGroup.mk w) : Mat K) =
      Matrix.trace (pairLift C D (FreeGroup.mk w) : Mat K)
    simpa only [wordMatrix_lift] using word_trace_eq A B C D hA hB hAB w

theorem representation_eq_lift {G K : Type*} [Group G] [Field K]
    (f : FreeGroup Bool →* G) (ρ : SLRepresentation G K) :
    ρ.comp f = pairLift (ρ (f (FreeGroup.of true))) (ρ (f (FreeGroup.of false))) := by
  apply FreeGroup.ext_hom
  intro b
  cases b <;> simp [pairLift]

/-- For a group generated by two specified elements, three trace values
classify all characters, including reducible characters. -/
theorem character_eq_iff {G K : Type*} [Group G] [Field K]
    (f : FreeGroup Bool →* G) (hf : Function.Surjective f) (ρ σ : SLRepresentation G K) :
    character ρ = character σ ↔
      character ρ (f (FreeGroup.of true)) = character σ (f (FreeGroup.of true)) ∧
      character ρ (f (FreeGroup.of false)) = character σ (f (FreeGroup.of false)) ∧
      character ρ (f (FreeGroup.of true)*f (FreeGroup.of false)) =
        character σ (f (FreeGroup.of true)*f (FreeGroup.of false)) := by
  constructor
  · intro h
    exact ⟨congrFun h _,congrFun h _,congrFun h _⟩
  · rintro ⟨ha,hb,hab⟩
    apply (character_pullback_eq_iff f hf ρ σ).1
    rw [representation_eq_lift, representation_eq_lift]
    apply lift_character_eq _ _ _ _ ha hb
    simpa only [character, map_mul, Matrix.SpecialLinearGroup.coe_mul] using hab


theorem coefficients_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y z : R) (w : List (Bool × Bool)) :
    (fun i => f (coefficients x y z w i)) = coefficients (f x) (f y) (f z) w := by
  induction w with
  | nil => ext i; fin_cases i <;> simp [coefficients]
  | cons a w ih =>
    have hc (i) := congrFun ih i
    rcases a with ⟨a,b⟩
    cases a <;> cases b <;> ext i <;> fin_cases i <;>
      simp [coefficients, step, leftA, leftB, hc]

noncomputable def tracePolynomial (K : Type*) [CommRing K] (w : List (Bool × Bool)) :
    MvPolynomial (Fin 3) K :=
  let c := coefficients (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) w
  2*c 0+MvPolynomial.X 0*c 1+MvPolynomial.X 1*c 2+MvPolynomial.X 2*c 3

theorem tracePolynomial_eval {K : Type*} [CommRing K] (A B : SL2 K)
    (w : List (Bool × Bool)) :
    MvPolynomial.eval ![Matrix.trace (A : Mat K),Matrix.trace (B : Mat K),
      Matrix.trace ((A : Mat K)*(B : Mat K))] (tracePolynomial K w) =
      Matrix.trace (wordMatrix A B w) := by
  let f := MvPolynomial.eval ![Matrix.trace (A : Mat K),Matrix.trace (B : Mat K),
    Matrix.trace ((A : Mat K)*(B : Mat K))]
  have hc := coefficients_map f (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) w
  have hh (i) := congrFun hc i
  simp only [f, MvPolynomial.eval_X, Matrix.cons_val] at hh
  rw [word_normal_form, trace_value]
  change f (tracePolynomial K w) = _
  simp [tracePolynomial, hh, f]

end JonesRec.Character.TwoGenerator
#print axioms JonesRec.Character.TwoGenerator.word_trace_eq

#print axioms JonesRec.Character.TwoGenerator.character_eq_iff

#print axioms JonesRec.Character.TwoGenerator.tracePolynomial_eval
