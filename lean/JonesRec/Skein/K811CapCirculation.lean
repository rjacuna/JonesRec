import JonesRec.Skein.K811MixedCouponWord
import JonesRec.Skein.RibbonCupRightBend

/-! Actual cap circulation without identifying a daggered word with the
original word. The reversed diagram remains explicit until dagger is applied
again at the final raw-cut cap identity. No Ann/naturality premise is used. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_left_cap_bend_cup_stack (T : TLCat.{u} K) (r : ℕ) :
    ∀ n i : ℕ, i ≤ n →
    T.comp (T.cap (r+2*n+2) i) (T.cupsG r 0 (n+2)) =
      T.comp (T.cup (r+2*n) (2*n-i)) (T.cupsG r 0 n) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    simp only [TLCat.cupsG, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.sub_zero, T.comp_id]
    change T.comp (T.cap (r+2) 0) (T.comp (T.cup (r+2) 1) (T.cup r 0)) = T.cup r 0
    rw [← T.comp_assoc, T.zig (r+1) 0 (by omega), T.id_comp]
  | succ n ih =>
    intro i hi
    by_cases hin : i ≤ n
    · change T.comp (T.cap (r+2*n+4) i)
        (T.comp (T.cup (r+2*n+4) (0+n+2)) (T.cupsG r 0 (n+2))) =
        T.comp (T.cup (r+2*n+2) (2*n+2-i))
          (T.comp (T.cup (r+2*n) (0+n)) (T.cupsG r 0 n))
      rw [show 0+n+2=n+2 by omega, show 0+n=n by omega]
      have hcc := T.cup_cap (r+2*n+2) i (n-i) (by omega)
      rw [show i+2+(n-i)=n+2 by omega, show i+(n-i)=n by omega] at hcc
      rw [← T.comp_assoc, hcc, T.comp_assoc, ih i hin, ← T.comp_assoc]
      have hcu := T.cup_cup (r+2*n) n (n-i) (by omega)
      rw [show n+2+(n-i)=2*n+2-i by omega,
        show n+(n-i)=2*n-i by omega] at hcu
      rw [← hcu]
      rw [T.comp_assoc]
    · have hii : i=n+1 := by omega
      subst i
      change T.comp (T.cap (r+2*n+4) (n+1))
        (T.comp (T.cup (r+2*n+4) (0+n+2)) (T.cupsG r 0 (n+2))) =
        T.comp (T.cup (r+2*n+2) (2*n+2-(n+1))) (T.cupsG r 0 (n+1))
      rw [show 0+n+2=n+2 by omega]
      have hz := T.zig (r+2*n+3) (n+1) (by omega)
      rw [← T.comp_assoc, hz, T.id_comp,
        show 2*n+2-(n+1)=n+1 by omega]
      rw [T.cupsG_succ, show 0+(n+1)=n+1 by omega]
      rfl

/-- The opposite-category bend handles the other oriented ribbon turn. -/
theorem actual_left_cup_bend_cap_stack (T : TLCat.{u} K) (r n i : ℕ) (hi : i ≤ n) :
    T.comp (T.capsG r 0 (n+2)) (T.cup (r+2*n+2) i) =
      T.comp (T.capsG r 0 n) (T.cap (r+2*n) (2*n-i)) := by
  have h := actual_left_cap_bend_cup_stack T.opCat r n i hi
  simp only [TLCat.opCat_comp, TLCat.opCat_cupsG] at h
  change T.comp (T.capsG r 0 (n+2)) (T.cup (r+2*n+2) i) =
    T.comp (T.capsG r 0 n) (T.cap (r+2*n) (2*n-i)) at h
  exact h


/-- Explicit reversed diagram, with its input cable colors retained. -/
noncomputable def reverseMixed811Word (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (N a b c : ℕ) : T.End N :=
  D.dag (mixed811Word T A N c a b)

/-- No inverse-parameter substitution: this is the actual daggered cut. -/
noncomputable def mirror811Cut (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (n : ℕ) : T.End n := D.dag (raw811Cut T A n)

theorem actual_dagger_cap_stack (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (n p : ℕ) (hp : p ≤ n) (m : ℕ) :
    D.dag (T.capsG n p m) = T.cupsG n p m := by
  have h := congrArg (fun z => D.dag z) (actual_dagger_cup_stack T D n p hp m)
  rw [D.dag_dag] at h
  exact h.symm

theorem mirror811Cut_mixed_word (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (n : ℕ) :
    mirror811Cut T D A n =
      T.comp (T.capsG n 0 n)
        (T.comp (reverseMixed811Word T D A (n+2*n) n n n) (T.cupsG n 0 n)) := by
  unfold mirror811Cut
  rw [raw811Cut_mixed_word, D.dag_comp, D.dag_comp,
    actual_dagger_cup_stack T D n 0 (by omega),
    actual_dagger_cap_stack T D n 0 (by omega), T.comp_assoc]
  rfl

theorem reverse811_cup_cable3 (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N a b c i : ℕ) (hN : a+b+c ≤ N) (hi : i ≤ c) :
    T.comp (reverseMixed811Word T D A (N+2) a b (c+2))
      (T.cup N (a+b+i)) =
      T.comp (T.cup N i) (reverseMixed811Word T D A N a b c) := by
  have h := congrArg (fun z => D.dag z)
    (mixed811_cap_cable1 T D A hA hδ N c a b i (by omega) hi)
  simpa only [D.dag_comp, D.dag_cap N (a+b+i) (by omega),
    D.dag_cap N i (by omega), reverseMixed811Word] using h

theorem reverse811_cap_cable1 (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N a b c i : ℕ) (hN : a+b+c ≤ N) (hi : i ≤ a) :
    T.comp (T.cap N (c+i)) (reverseMixed811Word T D A (N+2) (a+2) b c) =
      T.comp (reverseMixed811Word T D A N a b c) (T.cap N i) := by
  have h := congrArg (fun z => D.dag z)
    (mixed811_cup_cable2 T A hA hδ N c a b i (by omega) hi)
  simpa only [D.dag_comp, D.dag_cup N (c+i) (by omega),
    D.dag_cup N i (by omega), reverseMixed811Word] using h

theorem reverse811_cup_cable2 (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N a b c i : ℕ) (hN : a+b+c ≤ N) (hi : i ≤ b) :
    T.comp (reverseMixed811Word T D A (N+2) a (b+2) c)
      (T.cup N (a+i)) =
      T.comp (T.cup N (c+a+i)) (reverseMixed811Word T D A N a b c) := by
  have h := congrArg (fun z => D.dag z)
    (mixed811_cap_cable3 T D A hA hδ N c a b i (by omega) hi)
  simpa only [D.dag_comp, D.dag_cap N (a+i) (by omega),
    D.dag_cap N (c+a+i) (by omega), reverseMixed811Word] using h

/-- The opposite component tour uses the left ribbon turns. The reversed
word is kept explicit throughout, so no self-adjointness is assumed. -/
theorem reverse811_width_cast (T : TLCat.{u} K) (D : TLCat.Dagger T) (A : K)
    {N M : ℕ} (h : N=M) (a b c : ℕ) :
    T.comp (T.eqH h) (reverseMixed811Word T D A N a b c) =
      T.comp (reverseMixed811Word T D A M a b c) (T.eqH h) := by
  subst M
  rw [T.eqH_self, T.id_comp, T.comp_id]

theorem actual811_mirror_cut_cup_naturality (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (n i : ℕ) (hi : i ≤ n) :
    T.comp (mirror811Cut T D A (n+2)) (T.cup n i) =
      T.comp (T.cup n i) (mirror811Cut T D A n) := by
  have hcu := T.cupsG_cupR n 0 (n+2) i (by omega) hi
  have hB3 := reverse811_cup_cable3 T D A hA hδ
    (n+2*(n+2)) (n+2) (n+2) n i (by omega) hi
  have hturnCap := actual_left_cup_bend_cap_stack T (n+2) n i hi
  have hBcap := reverse811_cap_cable1 T D A hA hδ
    ((n+2)+2*n) n (n+2) n (n-i) (by omega) (by omega)
  have hturnCup := actual_left_cap_bend_cup_stack T n n (n-i) (by omega)
  rw [show 2*n-(n-i)=n+i by omega] at hturnCup
  have hB2 := reverse811_cup_cable2 T D A hA hδ
    (n+2*n) n n n i (by omega) hi
  have hca := T.capsG_cupR n 0 n i (by omega) hi
  rw [mirror811Cut_mixed_word, mirror811Cut_mixed_word]
  simp only [Nat.mul_succ, two_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
    T.eqH_self, T.id_comp, T.comp_id] at hcu hB3 hturnCap hBcap hturnCup hB2 hca ⊢
  have hrefl : n+n-i = n+(n-i) := by omega
  rw [hrefl] at hturnCap
  try simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at hturnCap
  simp only [T.comp_assoc]
  rw [hcu]
  rw [← T.comp_assoc (reverseMixed811Word T D A _ _ _ _) (T.eqH _),
    ← reverse811_width_cast, T.comp_assoc]
  rw [← T.comp_assoc (reverseMixed811Word T D A _ _ _ _) (T.cup _ _), hB3,
    T.comp_assoc]
  have hbig : (n+(2*n+2+2))+2=((n+2)+(2*n+2))+2 := by omega
  rw [← T.comp_assoc (T.eqH hbig) (T.cup (n+(2*n+2+2)) (i)),
    T.eqH_cup (n' := (n+2)+(2*n+2)) hbig (i), T.comp_assoc]
  rw [← T.comp_assoc (T.capsG (n+2) 0 (n+2)) (T.cup ((n+2)+(2*n+2)) (i))]
  erw [hturnCap]
  rw [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (reverseMixed811Word T D A _ _ _ _),
    reverse811_width_cast, T.comp_assoc]
  rw [← T.comp_assoc (T.cap ((n+2)+2*n) (n+(n-i)))
    (reverseMixed811Word T D A ((n+2)+(2*n+2)) (n+2) (n+2) n)]
  erw [hBcap]
  rw [T.comp_assoc]
  rw [← T.comp_assoc (T.cap _ _) (T.eqH _), T.cap_eqH, T.comp_assoc]
  erw [hturnCup]
  rw [← T.comp_assoc (reverseMixed811Word T D A _ _ _ _) (T.eqH _),
    ← reverse811_width_cast, T.comp_assoc]
  erw [← T.comp_assoc (reverseMixed811Word T D A (n+(2*n+2)) n (n+2) n) (T.cup (n+2*n) (n+i))]
  erw [hB2]
  rw [T.comp_assoc]
  rw [← T.comp_assoc (T.capsG (n+2) 0 n) (T.eqH _),
    ← T.comp_assoc (T.comp (T.capsG (n+2) 0 n) (T.eqH _)) (T.cup (n+2*n) (n+(n+i)))]
  erw [hca]
  rw [T.comp_assoc]

theorem actual811_cut_cap_naturality (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (n i : ℕ) (hi : i ≤ n) :
    T.comp (raw811Cut T A n) (T.cap n i) =
      T.comp (T.cap n i) (raw811Cut T A (n+2)) := by
  have h := congrArg (fun z => D.dag z)
    (actual811_mirror_cut_cup_naturality T D A hA hδ n i hi)
  simpa only [D.dag_comp, mirror811Cut, D.dag_dag, D.dag_cup n i hi] using h.symm

#print axioms actual811_mirror_cut_cup_naturality
#print axioms actual811_cut_cap_naturality
end JonesRec.Skein
