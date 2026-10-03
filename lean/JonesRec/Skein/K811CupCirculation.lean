import JonesRec.Skein.K811MixedCouponWord
import JonesRec.Skein.RibbonCupRightBend

/-! Actual all-width component circulation for the stored knot cut.
The inserted cup crosses the unchanged braid three times and turns across
its two genuine ribbon bends. Neither Ann nor lower-color readout is assumed. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual811_cut_cup_naturality (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (n i : ℕ) (hi : i ≤ n) :
    T.comp (raw811Cut T A (n+2)) (T.cup n i) =
      T.comp (T.cup n i) (raw811Cut T A n) := by
  have hcu := T.cupsG_cupR n 0 (n+2) i (by omega) hi
  have hB3 := mixed811_cup_cable3 T A hA hδ
    (n+2*(n+2)) (n+2) (n+2) n i (by omega) hi
  have hturnCap := actual_right_cup_bend_cap_stack T (n+2) n i hi
  have hBcap := mixed811_cap_cable2 T D A hA hδ
    ((n+2)+2*n) (n+2) n n (n-i) (by omega) (by omega)
  have hturnCup := actual_right_cap_bend_cup_stack T n n (n-i) (by omega)
  rw [Nat.sub_sub_self hi] at hturnCup
  have hB1 := mixed811_cup_cable1 T A hA hδ (n+2*n) n n n i (by omega) hi
  have hca := T.capsG_cupR n 0 n i (by omega) hi
  rw [raw811Cut_mixed_word, raw811Cut_mixed_word]
  simp only [Nat.mul_succ, two_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
    T.eqH_self, T.id_comp, T.comp_id] at hcu hB3 hturnCap hBcap hturnCup hB1 hca ⊢
  simp only [T.comp_assoc]
  rw [hcu]
  rw [← T.comp_assoc (mixed811Word T A _ _ _ _) (T.eqH _),
    ← mixed811_width_cast, T.comp_assoc]
  rw [← T.comp_assoc (mixed811Word T A _ _ _ _) (T.cup _ _), hB3,
    T.comp_assoc]
  have hbig : (n+(2*n+2+2))+2=((n+2)+(2*n+2))+2 := by omega
  rw [← T.comp_assoc (T.eqH hbig) (T.cup (n+(2*n+2+2)) (n+(i+2))),
    T.eqH_cup (n' := (n+2)+(2*n+2)) hbig (n+(i+2)), T.comp_assoc]
  rw [← T.comp_assoc (T.capsG (n+2) 0 (n+2)) (T.cup ((n+2)+(2*n+2)) (n+(i+2)))]
  erw [hturnCap]
  rw [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (mixed811Word T A _ _ _ _),
    mixed811_width_cast, T.comp_assoc]
  rw [← T.comp_assoc (T.cap ((n+2)+2*n) (n-i))
    (mixed811Word T A ((n+2)+(2*n+2)) (n+2) (n+2) n)]
  erw [hBcap]
  rw [T.comp_assoc]
  rw [← T.comp_assoc (T.cap _ _) (T.eqH _), T.cap_eqH, T.comp_assoc]
  erw [hturnCup]
  rw [← T.comp_assoc (mixed811Word T A _ _ _ _) (T.eqH _),
    ← mixed811_width_cast, T.comp_assoc]
  erw [← T.comp_assoc (mixed811Word T A (n+(2*n+2)) (n+2) n n) (T.cup (n+2*n) (i))]
  erw [hB1]
  rw [T.comp_assoc]
  rw [← T.comp_assoc (T.capsG (n+2) 0 n) (T.eqH _),
    ← T.comp_assoc (T.comp (T.capsG (n+2) 0 n) (T.eqH _)) (T.cup (n+2*n) (n+(n+i)))]
  erw [hca]
  rw [T.comp_assoc]

#print axioms actual811_cut_cup_naturality
end JonesRec.Skein
