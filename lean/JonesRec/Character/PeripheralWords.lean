import JonesRec.Character.Presentations

/-!
Explicit Schubert peripheral words. For w x = y w the conventional
longitude based at x is reverse(w) w x^(-2 sum(e_i)). Identifying this
word with the topological preferred longitude uses the specified Schubert
presentation and its orientation convention. The identities here concern
these actual words in the presented groups.
-/
namespace JonesRec.Character.Presentations
open Riley

def powerWord (z : ℤ) : List (Bool × ℤ) :=
  List.replicate z.natAbs (true, if 0 ≤ z then 1 else -1)

theorem powerWord_value {G : Type*} [Group G] (x y : G) (z : ℤ) :
    wordValue x y (powerWord z) = x^z := by
  cases z with
  | ofNat n => simp [powerWord, wordValue]
  | negSucc n => simp [powerWord, wordValue, zpow_negSucc]

theorem powerWord_signed (z : ℤ) (a : Bool × ℤ) (ha : a ∈ powerWord z) :
    a.2=1 ∨ a.2 = -1 := by
  have h := (List.mem_replicate.mp ha).2
  subst a
  dsimp
  split_ifs <;> simp

def peripheralWord (p q : ℕ) : List (Bool × ℤ) :=
  let w := schubertWord p q
  w.reverse ++ w ++ powerWord (-2 * (w.map Prod.snd).sum)

theorem peripheralWord_signed (p q : ℕ) (a : Bool × ℤ) (ha : a ∈ peripheralWord p q) :
    a.2=1 ∨ a.2 = -1 := by
  simp only [peripheralWord, List.mem_append, List.mem_reverse] at ha
  rcases ha with (h | h) | h
  · exact schubert_signed p q a h
  · exact schubert_signed p q a h
  · exact powerWord_signed _ a h

theorem peripheralWord_value {G : Type*} [Group G] (x y : G) (p q : ℕ) :
    wordValue x y (peripheralWord p q) =
      wordValue x y (schubertWord p q).reverse * wordValue x y (schubertWord p q) *
        x^(-2 * ((schubertWord p q).map Prod.snd).sum) := by
  simp only [peripheralWord, wordValue_append, powerWord_value]

def repeatWord (w : List (Bool × ℤ)) : ℕ → List (Bool × ℤ)
  | 0 => []
  | n+1 => repeatWord w n ++ w

theorem repeatWord_value {G : Type*} [Group G] (x y : G) (w : List (Bool × ℤ)) (n : ℕ) :
    wordValue x y (repeatWord w n) = wordValue x y w ^ n := by
  induction n with
  | zero => simp [repeatWord, wordValue]
  | succ n ih => simp [repeatWord, wordValue_append, ih, pow_succ]

theorem repeatWord_signed (w : List (Bool × ℤ)) (hw : ∀ a ∈ w, a.2=1 ∨ a.2 = -1)
    (n : ℕ) (a : Bool × ℤ) (ha : a ∈ repeatWord w n) : a.2=1 ∨ a.2 = -1 := by
  induction n with
  | zero => simp [repeatWord] at ha
  | succ n ih =>
    rw [repeatWord, List.mem_append] at ha
    exact ha.elim ih (hw a)

theorem inverseWord_signed (w : List (Bool × ℤ)) (hw : ∀ a ∈ w, a.2=1 ∨ a.2 = -1)
    (a : Bool × ℤ) (ha : a ∈ inverseWord w) : a.2=1 ∨ a.2 = -1 := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  have h := hw b (List.mem_reverse.mp hb)
  rcases h with h | h <;> simp [h]

def peripheralComparison (p q d : ℕ) : List (Bool × ℤ) :=
  peripheralWord p q ++ inverseWord (repeatWord (peripheralWord 3 1) d)

def trefoilLongitude : TrefoilGroup := wordValue meridianX meridianY (peripheralWord 3 1)

def peripheralElement (p q : ℕ) : SchubertGroup p q :=
  wordValue (PresentedGroup.of true) (PresentedGroup.of false) (peripheralWord p q)

theorem peripheralComparison_sound (p q d : ℕ)
    (h : TrefoilRewrite.value alpha beta (encodeWord (peripheralComparison p q d)) = 1) :
    wordValue meridianX meridianY (peripheralWord p q) = trefoilLongitude^d := by
  have hs : ∀ a ∈ peripheralComparison p q d, a.2=1 ∨ a.2 = -1 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact peripheralWord_signed p q a ha
    · exact inverseWord_signed _ (repeatWord_signed _ (peripheralWord_signed 3 1) d) a ha
  rw [encodeWord_value alpha beta _ hs] at h
  change wordValue meridianX meridianY (peripheralComparison p q d) = 1 at h
  rw [peripheralComparison, wordValue_append, wordValue_inverse, repeatWord_value] at h
  exact eq_of_mul_inv_eq_one h

theorem schubertHom_peripheral {G : Type*} [Group G] (p q : ℕ) (x y : G)
    (h : wordValue x y (schubertWord p q) * x = y * wordValue x y (schubertWord p q)) :
    schubertHom p q x y h (peripheralElement p q) = wordValue x y (peripheralWord p q) := by
  rw [peripheralElement, wordValue_map]
  simp [sendGenerator]

end JonesRec.Character.Presentations

#print axioms JonesRec.Character.Presentations.peripheralComparison_sound
