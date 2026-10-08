import JonesRec.Character.RileyRepresentation

/-!
# Degree of the Riley polynomial

The degree argument uses alternating pairs of signed meridians. The top-left
entry gains exactly one degree per pair, with a unit leading coefficient.
-/

namespace JonesRec.Character.Riley

open Polynomial

def pairedWord (es : List (ℤ × ℤ)) : List (Bool × ℤ) :=
  es.flatMap fun e => [(true, e.1), (false, e.2)]

theorem pair_entries (a b : ℤ) (w : List (Bool × ℤ)) :
    wordMatrix (X : ℤ[X]) ((true,a) :: (false,b) :: w) 0 0 =
      (1 - C (a*b) * X) * wordMatrix X w 0 0 + C a * wordMatrix X w 1 0 ∧
    wordMatrix (X : ℤ[X]) ((true,a) :: (false,b) :: w) 1 0 =
      (-C b * X) * wordMatrix X w 0 0 + wordMatrix X w 1 0 := by
  constructor <;>
    simp [wordMatrix, letter, upper, lower, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

theorem paired_degree (es : List (ℤ × ℤ))
    (hes : ∀ e ∈ es, IsUnit e.1 ∧ IsUnit e.2) :
    (wordMatrix (X : ℤ[X]) (pairedWord es) 0 0).natDegree = es.length ∧
    IsUnit (wordMatrix (X : ℤ[X]) (pairedWord es) 0 0).leadingCoeff ∧
    (wordMatrix (X : ℤ[X]) (pairedWord es) 1 0).natDegree ≤ es.length := by
  induction es with
  | nil => simp [pairedWord, wordMatrix]
  | cons e es ih =>
    obtain ⟨ha,hb⟩ := hes e (by simp)
    obtain ⟨hd,hu,hc⟩ := ih (fun e he => hes e (by simp [he]))
    let A := wordMatrix (X : ℤ[X]) (pairedWord es) 0 0
    let B := wordMatrix (X : ℤ[X]) (pairedWord es) 1 0
    let P : ℤ[X] := 1 - C (e.1 * e.2) * X
    have hab : e.1 * e.2 ≠ 0 := (ha.mul hb).ne_zero
    have hcx : (C (e.1 * e.2) * (X : ℤ[X])).natDegree = 1 := by
      rw [natDegree_C_mul hab, natDegree_X]
    have hlt : (1 : ℤ[X]).natDegree < (C (e.1 * e.2) * X).natDegree := by
      rw [hcx, natDegree_one]
      decide
    have hpd : P.natDegree = 1 := (natDegree_sub_eq_right_of_natDegree_lt hlt).trans hcx
    have hpu : IsUnit P.leadingCoeff := by
      dsimp [P]
      rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt), leadingCoeff_mul]
      simpa only [leadingCoeff_C, leadingCoeff_X, mul_one] using (ha.mul hb).neg
    have hp0 : P ≠ 0 := leadingCoeff_ne_zero.mp hpu.ne_zero
    have ha0 : A ≠ 0 := leadingCoeff_ne_zero.mp hu.ne_zero
    have hpa : (P * A).natDegree = es.length + 1 := by
      rw [natDegree_mul hp0 ha0, hpd, hd, Nat.add_comm]
    have hcb : (C e.1 * B).natDegree ≤ es.length :=
      (natDegree_C_mul_le _ _).trans hc
    have hdom : (C e.1 * B).natDegree < (P * A).natDegree := by omega
    have heq := pair_entries e.1 e.2 (pairedWord es)
    change (wordMatrix X ((true,e.1) :: (false,e.2) :: pairedWord es) 0 0).natDegree = es.length + 1 ∧
      IsUnit (wordMatrix X ((true,e.1) :: (false,e.2) :: pairedWord es) 0 0).leadingCoeff ∧
      (wordMatrix X ((true,e.1) :: (false,e.2) :: pairedWord es) 1 0).natDegree ≤ es.length + 1
    rw [heq.1, heq.2]
    refine ⟨(natDegree_add_eq_left_of_natDegree_lt hdom).trans hpa, ?_, ?_⟩
    · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hdom), leadingCoeff_mul]
      exact hpu.mul hu
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_mul_le).trans
        have hn : (-C e.2 * (X : ℤ[X])).natDegree ≤ 1 := by
          simpa only [neg_mul, natDegree_neg, natDegree_X] using
            (natDegree_C_mul_le e.2 (X : ℤ[X]))
        omega
      · exact hc.trans (Nat.le_succ _)

/-- Group an even-length alternating word into adjacent meridian pairs. -/
theorem paired_range (m : ℕ) (e : ℕ → ℤ) :
    pairedWord ((List.range m).map fun j => (e (2*j+1), e (2*j+2))) =
      (List.range (2*m)).map (fun i => ((i+1)%2 == 1, e (i+1))) := by
  induction m with
  | zero => simp [pairedWord]
  | succ m ih =>
    have he : 2 * (m + 1) = (2*m + 1) + 1 := by omega
    simp only [he, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      pairedWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at ih ⊢
    rw [ih]
    simp [Nat.add_mod, List.append_assoc]

theorem schubertWord_paired {p q : ℕ} (hp : p % 2 = 1) :
    schubertWord p q = pairedWord ((List.range ((p-1)/2)).map fun j =>
      ((if ((2*j+1)*q/p)%2 = 0 then 1 else -1),
       (if ((2*j+2)*q/p)%2 = 0 then 1 else -1))) := by
  have he : 2*((p-1)/2) = p-1 := by omega
  rw [paired_range ((p-1)/2) (fun i => if (i*q/p)%2 = 0 then 1 else -1), he]
  rfl

/-- The degree formula is valid for every odd numerator, independently of the census. -/
theorem polynomial_degree {p q : ℕ} (hp : p % 2 = 1) :
    (polynomial p q).natDegree = (p-1)/2 ∧ IsUnit (polynomial p q).leadingCoeff := by
  unfold polynomial
  rw [schubertWord_paired hp]
  have h := paired_degree ((List.range ((p-1)/2)).map fun j =>
      ((if ((2*j+1)*q/p)%2 = 0 then 1 else -1),
       (if ((2*j+2)*q/p)%2 = 0 then 1 else -1))) (by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    dsimp only
    constructor <;> split <;> simp)
  simp only [List.length_map, List.length_range] at h
  exact ⟨h.1, h.2.1⟩

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.polynomial_degree
