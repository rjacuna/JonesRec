import JonesRec.Character.Presentations
import JonesRec.Character.RepresentationIdeal

/-!
# Relator certificates for maps of finite presentations to the trefoil

No coloring-to-epimorphism implication is assumed. Every complete relator is
checked in the infinite group `<a,b | a²=b³>`, and the images generate it.
-/

namespace JonesRec.Character.WirtingerQuotient

open TrefoilRewrite TrefoilRewrite.Letter RepresentationIdeal Presentations

def inverseLetter : Letter → Letter
  | a => ai | ai => a | b => bi | bi => b | c => ci | ci => c

def inverseLetters (w : List Letter) : List Letter := w.reverse.map inverseLetter

theorem inverse_value {G : Type*} [Group G] (x y : G) (w : List Letter) :
    value x y (inverseLetters w) = (value x y w)⁻¹ := by
  induction w with
  | nil => simp [inverseLetters, value]
  | cons a w ih =>
    simp only [inverseLetters, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, value_append] at ih ⊢
    rw [ih]
    cases a <;> simp [value, inverseLetter, letterValue]

def encode {n : ℕ} (images : Fin n → List Letter) (w : Word n) : List Letter :=
  w.flatMap fun a => if a.2 then images a.1 else inverseLetters (images a.1)

theorem encode_value {n : ℕ} {G : Type*} [Group G] (x y : G)
    (images : Fin n → List Letter) (w : Word n) :
    value x y (encode images w) = groupWord (fun g => value x y (images g)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [encode, List.flatMap_cons, value_append] at ih ⊢
    rw [ih]
    simp only [groupWord, List.map_cons, List.prod_cons]
    cases a.2 <;> simp [inverse_value]

def generatorImages {n : ℕ} (images : Fin n → List Letter) : Fin n → TrefoilGroup :=
  fun g => value alpha beta (images g)

theorem lift_relator {n : ℕ} (images : Fin n → List Letter) (w : Word n)
    (h : value alpha beta (encode images w) = 1) :
    FreeGroup.lift (generatorImages images) (groupWord FreeGroup.of w) = 1 := by
  rw [groupWord_map]
  simp only [FreeGroup.lift_apply_of]
  exact (encode_value alpha beta images w).symm.trans h

def quotient {n : ℕ} (words : List (Word n)) (images : Fin n → List Letter)
    (h : ∀ w ∈ words, value alpha beta (encode images w) = 1) :
    Presented words →* TrefoilGroup :=
  PresentedGroup.toGroup (f := generatorImages images) (by
    rintro _ ⟨w,hw,rfl⟩
    exact lift_relator images w (h w hw))

@[simp] theorem quotient_of {n : ℕ} (words : List (Word n)) (images : Fin n → List Letter)
    (h : ∀ w ∈ words, value alpha beta (encode images w) = 1) (g : Fin n) :
    quotient words images h (PresentedGroup.of g) = generatorImages images g :=
  PresentedGroup.toGroup.of _

theorem surjective_of_meridians {G : Type*} [Group G] (f : G →* TrefoilGroup)
    (x y : G) (hx : f x = meridianX) (hy : f y = meridianY) : Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← PresentedGroup.closure_range_of {torusRelator}]
  apply (Subgroup.closure_le _).2
  rintro _ ⟨k,rfl⟩
  cases k
  · refine ⟨x*y, ?_⟩
    simp [hx, hy, meridianX, meridianY, beta, pow_two, mul_assoc]
  · refine ⟨x*y*x, ?_⟩
    simp [hx, hy, meridianX, meridianY, alpha]
    group

end JonesRec.Character.WirtingerQuotient
