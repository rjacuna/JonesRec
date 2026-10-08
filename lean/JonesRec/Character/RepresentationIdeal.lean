import Mathlib

/-!
# The determinant-one representation ideal of a finite presentation

Use four coordinates per generator, all determinant equations, and all four
entries of every relator. In particular, a three-generator presentation starts
with twelve coordinates; reduction to two coordinates requires further work.
This is a representation scheme, not a quotient by simultaneous conjugation.
-/

namespace JonesRec.Character.RepresentationIdeal

abbrev Word (n : ℕ) := List (Fin n × Bool)
abbrev Coordinates (n : ℕ) := Fin n × Fin 2 × Fin 2
abbrev CoordinateRing (n : ℕ) := MvPolynomial (Coordinates n) ℤ
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

noncomputable def genericMatrix {n : ℕ} (g : Fin n) : Mat (CoordinateRing n) :=
  fun i j => MvPolynomial.X (g, i, j)

def matrixWord {n : ℕ} {R : Type*} [CommRing R] (M : Fin n → Mat R) (w : Word n) : Mat R :=
  (w.map fun a => if a.2 then M a.1 else (M a.1).adjugate).prod

def groupWord {n : ℕ} {G : Type*} [Group G] (g : Fin n → G) (w : Word n) : G :=
  (w.map fun a => if a.2 then g a.1 else (g a.1)⁻¹).prod

def relators {n : ℕ} (words : List (Word n)) : Set (FreeGroup (Fin n)) :=
  groupWord FreeGroup.of '' {w | w ∈ words}

abbrev Presented {n : ℕ} (words : List (Word n)) := PresentedGroup (relators words)

def equations {n : ℕ} (words : List (Word n)) : Set (CoordinateRing n) :=
  {f | (∃ g, f = (genericMatrix g).det - 1) ∨
    (∃ w ∈ words, ∃ i j, f = (matrixWord genericMatrix w - 1) i j)}

noncomputable def ideal {n : ℕ} (words : List (Word n)) : Ideal (CoordinateRing n) :=
  Ideal.span (equations words)

def pointMatrix {n : ℕ} {R : Type*} (v : Coordinates n → R) (g : Fin n) : Mat R :=
  fun i j => v (g,i,j)

noncomputable def evaluate {n : ℕ} {R : Type*} [CommRing R] (v : Coordinates n → R) :
    CoordinateRing n →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) v

theorem matrixWord_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Fin n → Mat R) (w : Word n) :
    (matrixWord M w).map f = matrixWord (fun g => (M g).map f) w := by
  induction w with
  | nil => simp [matrixWord, Matrix.map_one f f.map_zero f.map_one]
  | cons a w ih =>
    simp only [matrixWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [Matrix.map_mul, ih]
    congr 1
    cases a.2 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, Matrix.map_apply]

theorem evaluate_generic {n : ℕ} {R : Type*} [CommRing R]
    (v : Coordinates n → R) (g : Fin n) :
    (genericMatrix g).map (evaluate v) = pointMatrix v g := by
  ext i j
  simp [genericMatrix, evaluate, pointMatrix]

theorem evaluate_word {n : ℕ} {R : Type*} [CommRing R]
    (v : Coordinates n → R) (w : Word n) :
    (matrixWord genericMatrix w).map (evaluate v) = matrixWord (pointMatrix v) w := by
  rw [matrixWord_map]
  simp only [evaluate_generic]

def IsSolution {n : ℕ} {R : Type*} [CommRing R]
    (words : List (Word n)) (v : Coordinates n → R) : Prop :=
  (∀ g, (pointMatrix v g).det = 1) ∧
    (∀ w ∈ words, matrixWord (pointMatrix v) w = 1)

theorem ideal_le_kernel_iff {n : ℕ} {R : Type*} [CommRing R]
    (words : List (Word n)) (v : Coordinates n → R) :
    ideal words ≤ RingHom.ker (evaluate v) ↔ IsSolution words v := by
  rw [ideal, Ideal.span_le]
  constructor
  · intro h
    constructor
    · intro g
      have hh := h (show (genericMatrix g).det - 1 ∈ equations words from Or.inl ⟨g,rfl⟩)
      change evaluate v ((genericMatrix g).det - 1) = 0 at hh
      simp only [map_sub, map_one, sub_eq_zero] at hh
      rw [RingHom.map_det, RingHom.mapMatrix_apply, evaluate_generic] at hh
      exact hh
    · intro w hw
      ext i j
      have hh := h (show (matrixWord genericMatrix w - 1) i j ∈ equations words from
        Or.inr ⟨w,hw,i,j,rfl⟩)
      have he := congrArg (fun M : Mat R => M i j) (evaluate_word v w)
      simpa [RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero,
        ← he, Matrix.map_apply, Matrix.one_apply] using hh
  · rintro ⟨hd,hw⟩ f (⟨g,rfl⟩ | ⟨w,hm,i,j,rfl⟩)
    · change evaluate v ((genericMatrix g).det - 1) = 0
      simp only [map_sub, map_one, sub_eq_zero]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, evaluate_generic, hd]
    · have he := congrArg (fun M : Mat R => M i j) (evaluate_word v w)
      simp only [hw w hm] at he
      simpa [RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero,
        Matrix.map_apply, Matrix.one_apply] using he

theorem groupWord_map {n : ℕ} {G H : Type*} [Group G] [Group H]
    (f : G →* H) (g : Fin n → G) (w : Word n) :
    f (groupWord g w) = groupWord (fun a => f (g a)) w := by
  induction w with
  | nil => simp [groupWord]
  | cons a w ih =>
    simp only [groupWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, ih]
    cases a.2 <;> simp

theorem groupWord_coe {n : ℕ} {R : Type*} [CommRing R]
    (g : Fin n → Matrix.SpecialLinearGroup (Fin 2) R) (w : Word n) :
    ((groupWord g w : Matrix.SpecialLinearGroup (Fin 2) R) : Mat R) =
      matrixWord (fun a => (g a : Mat R)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [groupWord, List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul] at ih ⊢
    rw [ih]
    simp only [matrixWord, List.map_cons, List.prod_cons]
    cases a.2 <;> rfl

def solutionGenerators {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} {v : Coordinates n → R} (h : IsSolution words v)
    (g : Fin n) : Matrix.SpecialLinearGroup (Fin 2) R := ⟨pointMatrix v g, h.1 g⟩

theorem solution_relators {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} {v : Coordinates n → R} (h : IsSolution words v)
    (r : FreeGroup (Fin n)) (hr : r ∈ relators words) :
    FreeGroup.lift (solutionGenerators h) r = 1 := by
  obtain ⟨w,hw,rfl⟩ := hr
  rw [groupWord_map]
  simp only [FreeGroup.lift_apply_of]
  apply Subtype.ext
  change ((groupWord (solutionGenerators h) w : Matrix.SpecialLinearGroup (Fin 2) R) : Mat R) = 1
  rw [groupWord_coe]
  exact h.2 w hw

/-- Vanishing of the coordinate equations constructs an actual representation. -/
def solutionRepresentation {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} {v : Coordinates n → R} (h : IsSolution words v) :
    Presented words →* Matrix.SpecialLinearGroup (Fin 2) R :=
  PresentedGroup.toGroup (solution_relators h)

@[simp] theorem solutionRepresentation_of {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} {v : Coordinates n → R} (h : IsSolution words v) (g : Fin n) :
    solutionRepresentation h (PresentedGroup.of g) = solutionGenerators h g :=
  PresentedGroup.toGroup.of _

theorem presented_relator {n : ℕ} {words : List (Word n)} (w : Word n) (hw : w ∈ words) :
    groupWord (PresentedGroup.of : Fin n → Presented words) w = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relators words)
    (show groupWord FreeGroup.of w ∈ relators words from ⟨w,hw,rfl⟩)
  rw [groupWord_map] at h
  exact h

def representationCoordinates {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} (ρ : Presented words →* Matrix.SpecialLinearGroup (Fin 2) R) :
    Coordinates n → R := fun a => ρ (PresentedGroup.of a.1) a.2.1 a.2.2

/-- Every representation supplies a point of the same ideal. -/
theorem representation_isSolution {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} (ρ : Presented words →* Matrix.SpecialLinearGroup (Fin 2) R) :
    IsSolution words (representationCoordinates ρ) := by
  constructor
  · intro g
    exact (ρ (PresentedGroup.of g)).property
  · intro w hw
    have h := congrArg ρ (presented_relator w hw)
    rw [groupWord_map, map_one] at h
    have hm := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) R => (A : Mat R)) h
    rw [groupWord_coe] at hm
    exact hm

theorem solutionRepresentation_unique {n : ℕ} {R : Type*} [CommRing R]
    {words : List (Word n)} {v : Coordinates n → R} (h : IsSolution words v)
    (ρ : Presented words →* Matrix.SpecialLinearGroup (Fin 2) R)
    (hv : representationCoordinates ρ = v) : ρ = solutionRepresentation h := by
  apply PresentedGroup.ext
  intro g
  rw [solutionRepresentation_of]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact congrFun hv (g,i,j)

end JonesRec.Character.RepresentationIdeal

#print axioms JonesRec.Character.RepresentationIdeal.ideal_le_kernel_iff
#print axioms JonesRec.Character.RepresentationIdeal.solutionRepresentation
#print axioms JonesRec.Character.RepresentationIdeal.representation_isSolution
#print axioms JonesRec.Character.RepresentationIdeal.solutionRepresentation_unique
