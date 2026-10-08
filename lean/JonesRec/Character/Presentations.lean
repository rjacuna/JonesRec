import JonesRec.Character.TrefoilRewrite

/-!
# Explicit homomorphisms of Schubert presentations

These are groups given by presentations, not a new axiom identifying a
fundamental group with a presentation. A trefoil quotient is constructed only
after a finite word certificate proves the source relator in `<a,b | a²=b³>`.
-/

namespace JonesRec.Character.Presentations

open Riley

def wordValue {G : Type*} [Group G] (x y : G) (w : List (Bool × ℤ)) : G :=
  (w.map fun e => (if e.1 then x else y) ^ e.2).prod

theorem wordValue_append {G : Type*} [Group G] (x y : G) (w v : List (Bool × ℤ)) :
    wordValue x y (w ++ v) = wordValue x y w * wordValue x y v := by
  simp [wordValue]

theorem wordValue_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    (x y : G) (w : List (Bool × ℤ)) :
    f (wordValue x y w) = wordValue (f x) (f y) w := by
  induction w with
  | nil => simp [wordValue]
  | cons e w ih =>
    simp only [wordValue, List.map_cons, List.prod_cons] at *
    rw [map_mul, ih, map_zpow]
    cases e.1 <;> rfl

def inverseWord (w : List (Bool × ℤ)) : List (Bool × ℤ) :=
  w.reverse.map fun e => (e.1, -e.2)

theorem wordValue_inverse {G : Type*} [Group G] (x y : G) (w : List (Bool × ℤ)) :
    wordValue x y (inverseWord w) = (wordValue x y w)⁻¹ := by
  induction w with
  | nil => simp [inverseWord, wordValue]
  | cons e w ih =>
    simp [inverseWord, wordValue, List.map_append, List.prod_append] at ih ⊢
    cases e.1 <;> simpa using congrArg (· * ((if e.1 then x else y) ^ e.2)⁻¹) ih

def relator (w : List (Bool × ℤ)) : FreeGroup Bool :=
  wordValue (FreeGroup.of true) (FreeGroup.of false) w * FreeGroup.of true *
    (FreeGroup.of false * wordValue (FreeGroup.of true) (FreeGroup.of false) w)⁻¹

abbrev SchubertGroup (p q : ℕ) := PresentedGroup {relator (schubertWord p q)}

def sendGenerator {G : Type*} (x y : G) (b : Bool) : G := if b then x else y

theorem lift_relator {G : Type*} [Group G] (x y : G) (w : List (Bool × ℤ))
    (h : wordValue x y w * x = y * wordValue x y w) :
    FreeGroup.lift (sendGenerator x y) (relator w) = 1 := by
  simp only [relator, map_mul, map_inv, wordValue_map, FreeGroup.lift_apply_of]
  change wordValue x y w * x * (y * wordValue x y w)⁻¹ = 1
  rw [h, mul_inv_cancel]

def schubertHom {G : Type*} [Group G] (p q : ℕ) (x y : G)
    (h : wordValue x y (schubertWord p q) * x = y * wordValue x y (schubertWord p q)) :
    SchubertGroup p q →* G :=
  PresentedGroup.toGroup (f := sendGenerator x y) (by
    intro r hr
    rcases Set.mem_singleton_iff.mp hr with rfl
    exact lift_relator x y _ h)

@[simp] theorem schubertHom_of {G : Type*} [Group G] (p q : ℕ) (x y : G) (h)
    (b : Bool) : schubertHom p q x y h (PresentedGroup.of b) = sendGenerator x y b :=
  PresentedGroup.toGroup.of _

def torusRelator : FreeGroup Bool := (FreeGroup.of true) ^ 2 * ((FreeGroup.of false) ^ 3)⁻¹
abbrev TrefoilGroup := PresentedGroup {torusRelator}

def alpha : TrefoilGroup := PresentedGroup.of true
def beta : TrefoilGroup := PresentedGroup.of false

theorem trefoil_relation : alpha ^ 2 = beta ^ 3 := by
  have h := PresentedGroup.one_of_mem (rels := {torusRelator}) (Set.mem_singleton torusRelator)
  change PresentedGroup.mk {torusRelator} torusRelator = 1 at h
  simpa [torusRelator, map_mul, map_pow, map_inv, alpha, beta, PresentedGroup.of] using
    (eq_of_mul_inv_eq_one h)

def meridianX : TrefoilGroup := beta⁻¹ * alpha
def meridianY : TrefoilGroup := alpha⁻¹ * beta ^ 2

open TrefoilRewrite.Letter

def encode (e : Bool × ℤ) : List TrefoilRewrite.Letter :=
  if e.1 then (if e.2 = 1 then [bi,a] else [ai,b])
  else (if e.2 = 1 then [ai,b,b] else [bi,bi,a])

def encodeWord (w : List (Bool × ℤ)) : List TrefoilRewrite.Letter := w.flatMap encode

theorem encode_value {G : Type*} [Group G] (x y : G) (e : Bool × ℤ)
    (he : e.2 = 1 ∨ e.2 = -1) :
    TrefoilRewrite.value x y (encode e) =
      (if e.1 then y⁻¹ * x else x⁻¹ * y ^ 2) ^ e.2 := by
  rcases e with ⟨k, e⟩
  rcases he with rfl | rfl <;> cases k <;>
    simp [encode, TrefoilRewrite.value, TrefoilRewrite.letterValue, pow_two] <;> group

theorem encodeWord_value {G : Type*} [Group G] (x y : G) (w : List (Bool × ℤ))
    (hw : ∀ e ∈ w, e.2 = 1 ∨ e.2 = -1) :
    TrefoilRewrite.value x y (encodeWord w) = wordValue (y⁻¹ * x) (x⁻¹ * y ^ 2) w := by
  induction w with
  | nil => simp [encodeWord, TrefoilRewrite.value, wordValue]
  | cons e w ih =>
    rw [encodeWord, List.flatMap_cons, TrefoilRewrite.value_append, encode_value x y e (hw e (by simp))]
    rw [show w.flatMap encode = encodeWord w from rfl, ih (fun e he => hw e (by simp [he]))]
    rfl

theorem schubert_signed (p q : ℕ) (e : Bool × ℤ) (he : e ∈ schubertWord p q) :
    e.2 = 1 ∨ e.2 = -1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  dsimp
  split_ifs <;> simp

def relatorWord (w : List (Bool × ℤ)) : List (Bool × ℤ) :=
  w ++ [(true, 1)] ++ inverseWord w ++ [(false, -1)]

theorem relatorWord_signed (w : List (Bool × ℤ)) (hw : ∀ e ∈ w, e.2 = 1 ∨ e.2 = -1) :
    ∀ e ∈ relatorWord w, e.2 = 1 ∨ e.2 = -1 := by
  intro e he
  simp only [relatorWord, List.mem_append, List.mem_singleton] at he
  rcases he with ((he | rfl) | he) | rfl
  · exact hw e he
  · simp
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hh := hw f (List.mem_reverse.mp hf)
    rcases hh with hh | hh <;> simp [hh]
  · simp

theorem relatorWord_value {G : Type*} [Group G] (x y : G) (w : List (Bool × ℤ)) :
    wordValue x y (relatorWord w) = wordValue x y w * x * (y * wordValue x y w)⁻¹ := by
  simp only [relatorWord, wordValue_append, wordValue_inverse]
  simp [wordValue, mul_assoc]

def encodedRelator (p q : ℕ) : List TrefoilRewrite.Letter :=
  encodeWord (relatorWord (schubertWord p q))

theorem relation_of_value (p q : ℕ)
    (h : TrefoilRewrite.value alpha beta (encodedRelator p q) = 1) :
    wordValue meridianX meridianY (schubertWord p q) * meridianX =
      meridianY * wordValue meridianX meridianY (schubertWord p q) := by
  rw [encodedRelator, encodeWord_value alpha beta _ (relatorWord_signed _ (schubert_signed p q)),
    relatorWord_value] at h
  exact eq_of_mul_inv_eq_one h

theorem relation_of_certificate (p q : ℕ) (cert : List TrefoilRewrite.Step)
    (hc : TrefoilRewrite.run cert (encodedRelator p q) = some []) :
    wordValue meridianX meridianY (schubertWord p q) * meridianX =
      meridianY * wordValue meridianX meridianY (schubertWord p q) :=
  relation_of_value p q (TrefoilRewrite.eq_one_of_run alpha beta trefoil_relation cert _ hc)

def trefoilQuotient (p q : ℕ) (cert : List TrefoilRewrite.Step)
    (hc : TrefoilRewrite.run cert (encodedRelator p q) = some []) :
    SchubertGroup p q →* TrefoilGroup :=
  schubertHom p q meridianX meridianY (relation_of_certificate p q cert hc)

theorem schubertHom_trefoil_surjective (p q : ℕ)
    (h : wordValue meridianX meridianY (schubertWord p q) * meridianX =
      meridianY * wordValue meridianX meridianY (schubertWord p q)) :
    Function.Surjective (schubertHom p q meridianX meridianY h) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← PresentedGroup.closure_range_of {torusRelator}]
  apply (Subgroup.closure_le _).2
  rintro _ ⟨k, rfl⟩
  cases k
  · refine ⟨PresentedGroup.of true * PresentedGroup.of false, ?_⟩
    simp [sendGenerator, meridianX, meridianY, beta, pow_two, mul_assoc]
  · refine ⟨PresentedGroup.of true * PresentedGroup.of false * PresentedGroup.of true, ?_⟩
    simp [sendGenerator, meridianX, meridianY, alpha]
    group

theorem trefoilQuotient_surjective (p q : ℕ) (cert : List TrefoilRewrite.Step)
    (hc : TrefoilRewrite.run cert (encodedRelator p q) = some []) :
    Function.Surjective (trefoilQuotient p q cert hc) :=
  schubertHom_trefoil_surjective p q _

end JonesRec.Character.Presentations
