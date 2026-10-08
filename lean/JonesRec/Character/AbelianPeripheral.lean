import JonesRec.Character.PeripheralWords

/-! The abelian longitude block follows from the actual peripheral word:
its total meridian exponent is zero. -/
namespace JonesRec.Character.Presentations

theorem wordValue_equal {G : Type*} [Group G] (A : G) (w : List (Bool × ℤ)) :
    wordValue A A w=A^(w.map Prod.snd).sum := by
  induction w with
  | nil => simp [wordValue]
  | cons a w ih =>
    simp only [wordValue,List.map_cons,List.prod_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases a.1 <;> simp [zpow_add]

theorem peripheralWord_equal {G : Type*} [Group G] (A : G) (p q : ℕ) :
    wordValue A A (peripheralWord p q)=1 := by
  rw [peripheralWord_value,wordValue_equal,wordValue_equal]
  rw [List.map_reverse,List.sum_reverse,←zpow_add,←zpow_add]
  rw [show (Riley.schubertWord p q |>.map Prod.snd).sum +
      (Riley.schubertWord p q |>.map Prod.snd).sum +
      -2*(Riley.schubertWord p q |>.map Prod.snd).sum = 0 by ring]
  exact zpow_zero A

end JonesRec.Character.Presentations
#print axioms JonesRec.Character.Presentations.peripheralWord_equal
