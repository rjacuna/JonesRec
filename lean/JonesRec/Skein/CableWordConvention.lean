import JonesRec.TL.BraidRep

/-! The stored cable word applies its first letter first. Endomorphism
composition therefore reverses the written word. A DAG that substitutes
the next local map into accumulated generator images composes in the
opposite order and must process the reversed list to represent this cable.
These identities use the actual categorical cable definition. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_cable_two_letters (T : TLCat.{u} K) (A : K) (n : ℕ) (a b : ℤ) :
    T.cable A n [a,b] = T.cross A n b * T.cross A n a := by
  simp only [TLCat.cable, one_mul]

theorem actual_cable_reversed_product (T : TLCat.{u} K) (A : K) (n : ℕ)
    (w : List ℤ) : T.cable A n w = (w.reverse.map (T.cross A n)).prod := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [TLCat.cable, ih, List.reverse_cons, List.map_append,
      List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]

#print axioms actual_cable_reversed_product
end JonesRec.Skein
