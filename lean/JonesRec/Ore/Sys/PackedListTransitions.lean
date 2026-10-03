import JonesRec.Ore.PackedNat
import JonesRec.Ore.Sys.WitnessComp

/-! Matrix product certificates can prove saved list transitions without
reducing the dense or sparse list multiplication again in the kernel. -/
namespace JonesRec.Ore.Sys

variable {R : Type*} [CommRing R] [DecidableEq R]

omit [DecidableEq R] in
theorem list_eq_of_toMat_eq {m : ℕ} {A B : List (List R)}
    (hA : Shape m A) (hB : Shape m B) (h : toMat m A = toMat m B) : A = B := by
  apply List.ext_getElem
  · rw [hA.1, hB.1]
  · intro i hi hi'
    have hrowA := hA.2 _ (List.getElem_mem hi)
    have hrowB := hB.2 _ (List.getElem_mem hi')
    apply List.ext_getElem
    · exact hrowA.trans hrowB.symm
    · intro j hj hj'
      have hib : i < m := by simpa only [hA.1] using hi
      have hjb : j < m := by simpa only [hrowA] using hj
      have hd := congrArg (fun M => M ⟨i, hib⟩ ⟨j, hjb⟩) h
      change (A.getD i []).getD j 0 = (B.getD i []).getD j 0 at hd
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi',
        List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] using hd

theorem mulL_eq_of_matrix_certificate {m : ℕ} {A B C : List (List R)}
    (hA : Shape m A) (hB : Shape m B) (hC : Shape m C)
    (h : toMat m A * toMat m B = toMat m C) : mulL m A B = C := by
  apply list_eq_of_toMat_eq (shape_mulL hA hB) hC
  rw [toMat_mulL hA hB]
  exact h

end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.list_eq_of_toMat_eq
#print axioms JonesRec.Ore.Sys.mulL_eq_of_matrix_certificate
