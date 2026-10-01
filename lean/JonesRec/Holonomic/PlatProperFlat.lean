import JonesRec.Holonomic.PlatProperSource
import JonesRec.Holonomic.FiniteContraction
import JonesRec.Holonomic.PlatFactorialZ

/-! Fixed-coordinate proper-sum contraction for actual plat cup vectors. -/
namespace JonesRec.Holonomic.PlatProperFlat
open JonesRec.Engine JonesRec.Engine.Plat PlatProperSource PlatProperAtoms
noncomputable section
variable {K : Type*} [Field K]

def cupSlots : List ℕ → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | m::plan, p => (lab p m, lab p (m+1)) :: cupSlots plan (delPath m p)

theorem cupSlots_length (plan p : List ℕ) : (cupSlots plan p).length = plan.length := by
  induction plan generalizing p with
  | nil => rfl
  | cons m plan ih => simp [cupSlots, ih]

theorem cupFactors_eq_slots (A : K) (n : ℕ) (plan p : List ℕ) :
    cupFactors A n plan p = (cupSlots plan p).map (fun xy => cupAmp A n xy.1 xy.2) := by
  induction plan generalizing p with
  | nil => rfl
  | cons m plan ih => simp [cupFactors, cupSlots, ih]

def cupSlotSummand (A : K) (n : ℕ) (xy : ℕ × ℕ) (k : ℤ) : K :=
  wE A xy.1 n xy.1 0 * recoupleProperSummand A xy.1 n xy.2 n xy.1 0 k * dY A xy.1 n xy.1 xy.2

theorem cupSlotSummand_finiteSupport (A : K) (n : ℕ) (xy : ℕ × ℕ) :
    Function.HasFiniteSupport (cupSlotSummand A n xy) := by
  exact ((recoupleProperSummand_finiteSupport A xy.1 n xy.2 n xy.1 0).mul_right _).mul_left _

/-- Every cup contraction is ONE finite-support integer tuple sum, with
one coordinate per cup in its presentation plan. -/
theorem cupProduct_eq_tuple_sum (A : K) (n : ℕ) (plan p : List ℕ) :
    (cupFactors A n plan p).prod =
      ∑ᶠ x : Fin (cupSlots plan p).length → ℤ,
        ∏ j : Fin (cupSlots plan p).length, cupSlotSummand A n ((cupSlots plan p)[j.val]) (x j) := by
  rw [cupFactors_eq_slots, ← Fin.prod_univ_fun_getElem]
  simp_rw [cupAmp_eq_finsum]
  exact FiniteContraction.product_finsum _ (fun j => cupSlotSummand_finiteSupport A n _)

theorem cupVec_eq_tuple_sum (A : K) (n : ℕ) (plan p : List ℕ) :
    cupVec A n plan p = if cupGuard plan p then
      (∑ᶠ x : Fin (cupSlots plan p).length → ℤ,
        ∏ j : Fin (cupSlots plan p).length, cupSlotSummand A n ((cupSlots plan p)[j.val]) (x j)) else 0 := by
  rw [cupVec_eq_product, cupProduct_eq_tuple_sum]

theorem cupTuple_finiteSupport (A : K) (n : ℕ) (plan p : List ℕ) :
    Function.HasFiniteSupport (fun x : Fin (cupSlots plan p).length → ℤ =>
      ∏ j : Fin (cupSlots plan p).length, cupSlotSummand A n ((cupSlots plan p)[j.val]) (x j)) :=
  FiniteContraction.product_finiteSupport _ (fun j => cupSlotSummand_finiteSupport A n _)

#print axioms cupVec_eq_tuple_sum
#print axioms cupTuple_finiteSupport
end
end JonesRec.Holonomic.PlatProperFlat
