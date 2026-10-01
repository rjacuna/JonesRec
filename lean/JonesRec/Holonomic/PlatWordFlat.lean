import JonesRec.Holonomic.PlatBlockFlat

/-! All blocks in an actual path history contracted into one integer tuple
sum. There are three integer coordinates per word letter, independent of
color; the fusion-label guard is explicit in blockTerm_eq_guard. -/
namespace JonesRec.Holonomic.PlatWordFlat
open JonesRec.Engine JonesRec.Engine.Plat PlatProperSource PlatBlockFlat FiniteContraction
noncomputable section
variable {K : Type*} [Field K]

structure BlockSlot where
  x : ℕ
  z : ℕ
  pos : Bool
  y : ℕ
  y' : ℕ

def historySlots : List ℤ → List ℕ → List ℕ → List BlockSlot
  | l::w, p, y::h =>
      ⟨lab p (l.natAbs-1), lab p (l.natAbs+1), decide (0<l), y, lab p l.natAbs⟩ ::
        historySlots w (p.set l.natAbs y) h
  | _, _, _ => []

theorem historySlots_length (w : List ℤ) (p h : List ℕ) (hl : h.length = w.length) :
    (historySlots w p h).length = w.length := by
  induction w generalizing p h with
  | nil => simp [historySlots]
  | cons l w ih =>
    cases h with
    | nil => simp at hl
    | cons y h =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp [historySlots, ih _ _ hl]

theorem historyBlocks_eq_slots (A : K) (n : ℕ) (w : List ℤ) (p h : List ℕ) :
    historyBlocks A n w p h =
      (historySlots w p h).map (fun b => blk A b.x n b.z b.pos b.y b.y') := by
  induction w generalizing p h with
  | nil => simp [historyBlocks, historySlots]
  | cons l w ih =>
    cases h with
    | nil => simp [historyBlocks, historySlots]
    | cons y h => simp [historyBlocks, historySlots, ih]

def wordTupleTerm (A : K) (n : ℕ) (w : List ℤ) (p h : List ℕ)
    (t : Fin (historySlots w p h).length → ℤ × ℤ × ℤ) : K :=
  ∏ j : Fin (historySlots w p h).length,
    let b := (historySlots w p h)[j.val]
    blockTerm A b.x n b.z b.pos b.y b.y' (t j)

theorem wordTupleTerm_finiteSupport (A : K) (n : ℕ) (w : List ℤ) (p h : List ℕ) :
    Function.HasFiniteSupport (wordTupleTerm A n w p h) := by
  exact product_finiteSupport _ (fun j => blockTerm_finiteSupport A _ n _ _ _ _)

/-- The full word factor is one tuple sum with |word| blocks of three
integer coordinates. Every coordinate factor has proved finite support. -/
theorem historyFactor_eq_tuple_sum (A : K) (n : ℕ) (w : List ℤ) (p h : List ℕ) :
    historyFactor A n w p h =
      ∑ᶠ t : Fin (historySlots w p h).length → ℤ × ℤ × ℤ, wordTupleTerm A n w p h t := by
  rw [historyFactor_eq_product, historyBlocks_eq_slots, ← Fin.prod_univ_fun_getElem]
  simp_rw [blk_eq_finsum]
  exact product_finsum _ (fun j => blockTerm_finiteSupport A _ n _ _ _ _)

/-- Total internal summation arity is independent of the color. -/
theorem internal_coordinate_count (w : List ℤ) (p h top bot : List ℕ)
    (hl : h.length = w.length) :
    (PlatProperFlat.cupSlots top p).length +
      (PlatProperFlat.cupSlots bot (historyEnd w p h)).length +
      3 * (historySlots w p h).length = top.length + bot.length + 3 * w.length := by
  rw [PlatProperFlat.cupSlots_length, PlatProperFlat.cupSlots_length,
    historySlots_length w p h hl]

#print axioms historyFactor_eq_tuple_sum
#print axioms wordTupleTerm_finiteSupport
end
end JonesRec.Holonomic.PlatWordFlat
