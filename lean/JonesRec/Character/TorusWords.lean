import JonesRec.Character.TorusPeripheral

/-! Schubert words and peripheral words for every positive odd two-strand
torus presentation. These identities connect the general matrix recurrence
to the actual word convention used by the repository. -/
namespace JonesRec.Character.TorusTrace
open Riley Presentations

def alternatingWord (n : ℕ) : List (Bool × ℤ) :=
  (List.range (2*n)).map fun i => ((i+1)%2 == 1,1)

theorem schubertWord_torus (n : ℕ) : schubertWord (2*n+1) 1 = alternatingWord n := by
  simp only [schubertWord,Nat.add_sub_cancel,alternatingWord]
  apply List.map_congr_left
  intro i hi
  have hlt : i<2*n := List.mem_range.mp hi
  have hd : (i+1)/(2*n+1)=0 := Nat.div_eq_of_lt (by omega)
  simp [hd]

theorem alternatingWord_succ (n : ℕ) :
    alternatingWord (n+1)=alternatingWord n ++ [(true,1),(false,1)] := by
  simp only [alternatingWord,show 2*(n+1)=2*n+2 by omega,List.range_add,List.map_append,List.map_map]
  congr 1
  norm_num [List.range_succ,Function.comp_def,Nat.add_mod,Nat.mul_mod]

theorem alternatingWord_value {G : Type*} [Group G] (A B : G) (n : ℕ) :
    wordValue A B (alternatingWord n)=(A*B)^n := by
  induction n with
  | zero => simp [alternatingWord,wordValue]
  | succ n ih => rw [alternatingWord_succ,wordValue_append,ih]; simp [wordValue,pow_succ,mul_assoc]

theorem schubertWord_torus_value {G : Type*} [Group G] (A B : G) (n : ℕ) :
    wordValue A B (schubertWord (2*n+1) 1)=(A*B)^n := by
  rw [schubertWord_torus,alternatingWord_value]

theorem alternatingWord_reverse_value {G : Type*} [Group G] (A B : G) (n : ℕ) :
    wordValue A B (alternatingWord n).reverse=(B*A)^n := by
  induction n with
  | zero => simp [alternatingWord,wordValue]
  | succ n ih =>
    rw [alternatingWord_succ,List.reverse_append,wordValue_append,ih]
    simp [wordValue,pow_succ',mul_assoc]

theorem alternatingWord_sum (n : ℕ) : ((alternatingWord n).map Prod.snd).sum=2*n := by
  induction n with
  | zero => simp [alternatingWord]
  | succ n ih => simp [alternatingWord_succ,ih]; ring

theorem torus_peripheral_value {G : Type*} [Group G] (A B : G) (n : ℕ) :
    wordValue A B (peripheralWord (2*n+1) 1) =
      (B*A)^n*(A*B)^n*(A^(4*n))⁻¹ := by
  rw [peripheralWord_value,schubertWord_torus,alternatingWord_value,
    alternatingWord_reverse_value,alternatingWord_sum]
  congr 1
  have he : (-2:ℤ)*(2*(n:ℤ)) = -((4*n:ℕ):ℤ) := by push_cast; ring
  rw [he,zpow_neg,zpow_natCast]

end JonesRec.Character.TorusTrace
#print axioms JonesRec.Character.TorusTrace.schubertWord_torus_value
#print axioms JonesRec.Character.TorusTrace.torus_peripheral_value
