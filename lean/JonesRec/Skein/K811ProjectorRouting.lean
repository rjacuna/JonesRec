import JonesRec.Skein.K811BoundaryWord
import JonesRec.TL.ProjectedCupSlide

/-! Actual same-width Jones–Wenzl routing through the stored braid.
This is a diagram identity, not a group-word or finite-color test. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_far_subbox_comm (T : TLCat.{u} K) (B : K)
    (n k a b s c : ℕ) (hfar : s+c ≤ k ∨ k+a+b ≤ s) :
    T.Xab B n k a b * T.fsh n s c = T.fsh n s c * T.Xab B n k a b := by
  exact T.Xab_fsh_disjoint n k a b s c (hfar.elim Or.inr Or.inl)

noncomputable def cableBoxes (T : TLCat.{u} K) (n : ℕ) : Fin 3 → T.End (n+n+n) :=
  ![T.fsh (n+n+n) 0 n, T.fsh (n+n+n) n n, T.fsh (n+n+n) (n+n) n]

def boxSwap (l : ℤ) : Fin 3 → Fin 3 :=
  if l=2 then ![0,2,1] else ![1,0,2]

theorem actual_first_cross_box (T : TLCat.{u} K) (B : K) (hB : B ≠ 0)
    (hδ : TLCat.HδB T B) (n : ℕ) (i : Fin 3) :
    T.Xab B (n+n+n) 0 n n * cableBoxes T n i =
      cableBoxes T n (![1,0,2] i) * T.Xab B (n+n+n) 0 n n := by
  fin_cases i
  · change T.Xab B (n+n+n) 0 n n * T.fsh (n+n+n) 0 n =
      T.fsh (n+n+n) n n * T.Xab B (n+n+n) 0 n n
    simpa only [Nat.zero_add] using T.Xab_fsh_left hB hδ (n+n+n) 0 n n (by omega)
  · change T.Xab B (n+n+n) 0 n n * T.fsh (n+n+n) n n =
      T.fsh (n+n+n) 0 n * T.Xab B (n+n+n) 0 n n
    simpa only [Nat.zero_add] using T.Xab_fsh_right hB hδ (n+n+n) 0 n n (by omega)
  · exact actual_far_subbox_comm T B (n+n+n) 0 n n (n+n) n (by omega)

theorem actual_second_cross_box (T : TLCat.{u} K) (B : K) (hB : B ≠ 0)
    (hδ : TLCat.HδB T B) (n : ℕ) (i : Fin 3) :
    T.Xab B (n+n+n) n n n * cableBoxes T n i =
      cableBoxes T n (![0,2,1] i) * T.Xab B (n+n+n) n n n := by
  fin_cases i
  · exact actual_far_subbox_comm T B (n+n+n) n n n 0 n (by omega)
  · change T.Xab B (n+n+n) n n n * T.fsh (n+n+n) n n =
      T.fsh (n+n+n) (n+n) n * T.Xab B (n+n+n) n n n
    exact T.Xab_fsh_left hB hδ (n+n+n) n n n (by omega)
  · change T.Xab B (n+n+n) n n n * T.fsh (n+n+n) (n+n) n =
      T.fsh (n+n+n) n n * T.Xab B (n+n+n) n n n
    exact T.Xab_fsh_right hB hδ (n+n+n) n n n (by omega)

theorem actual_stored_cross_box (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (l : ℤ) (hl : l=2 ∨ l= -1) (i : Fin 3) :
    T.cross A n l * cableBoxes T n i =
      cableBoxes T n (boxSwap l i) * T.cross A n l := by
  rcases hl with rfl | rfl
  · change T.Xab A (n+n+n) n n n * cableBoxes T n i =
      cableBoxes T n (![0,2,1] i) * T.Xab A (n+n+n) n n n
    exact actual_second_cross_box T A hA hδ n i
  · change T.Xab A⁻¹ (n+n+n) 0 n n * cableBoxes T n i =
      cableBoxes T n (![1,0,2] i) * T.Xab A⁻¹ (n+n+n) 0 n n
    exact actual_first_cross_box T A⁻¹ (inv_ne_zero hA) hδ.inv n i

theorem actual_stored_word_boxes (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (w : List ℤ)
    (hl : ∀ l ∈ w, l=2 ∨ l= -1) (i : Fin 3) :
    T.cable A n w * cableBoxes T n i =
      cableBoxes T n (w.foldl (fun j l => boxSwap l j) i) * T.cable A n w := by
  induction w generalizing i with
  | nil => simp only [TLCat.cable, List.foldl_nil, one_mul, mul_one]
  | cons l w ih =>
    rw [TLCat.cable, mul_assoc,
      actual_stored_cross_box T A hA hδ n l (hl l List.mem_cons_self) i,
      ← mul_assoc, ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)), mul_assoc]
    rfl

/-- Actual unchanged word sends boxes1→3,2→1,3→2. -/
theorem actual811_projector_route (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (i : Fin 3) :
    T.cable A n K811BoundaryWord.word * cableBoxes T n i =
      cableBoxes T n (![2,0,1] i) * T.cable A n K811BoundaryWord.word := by
  have hl : ∀ l ∈ K811BoundaryWord.word, l=2 ∨ l= -1 := by
    intro l hl; simp [K811BoundaryWord.word] at hl; omega
  rw [actual_stored_word_boxes T A hA hδ n _ hl]
  fin_cases i <;> rfl

#print axioms actual811_projector_route
end JonesRec.Skein
