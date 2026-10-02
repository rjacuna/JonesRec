import JonesRec.TL.Arc
import JonesRec.TL.TetNet
/-! Universal cup slides for symbolic braid sources. A block crossing moves
an inserted cup through itself; iterating gives the all-color nested-cup
and adjacent-crossing identities. No knot formula or sequence recurrence
is assumed. Projector insertion and recoupling extraction are separate. -/
namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K) {B : K}
set_option maxHeartbeats 1000000
/-- A cup commutes with a crossing wholly to its left. -/
theorem cup_X_left (n p i : ℕ) (hi : 1 ≤ i) (hip : i+1 ≤ p) (hp : p ≤ n) :
    T.comp (T.cup n p) (T.X B n i) = T.comp (T.X B (n+2) i) (T.cup n p) := by
  obtain ⟨N,rfl⟩ : ∃ N, n = N+2 := ⟨n-2,by omega⟩
  have he := T.cup_e_far_left N (i-1) (p-i-1) (by omega)
  rw [show i-1+1=i by omega, show i-1+2+(p-i-1)=p by omega] at he
  simp only [X,T.comp_add_left,T.comp_add_right,T.comp_smul_left,T.comp_smul_right,
    one_def,T.id_comp,T.comp_id,he]

/-- Every crossing in a strand sweep is left of the cup. -/
theorem cup_sOver_left (n p k b : ℕ) (hkp : k+b+1 ≤ p) (hp : p ≤ n) :
    T.comp (T.cup n p) (T.sOver B n k b) =
      T.comp (T.sOver B (n+2) k b) (T.cup n p) := by
  induction b with
  | zero => simp only [sOver,one_def,T.comp_id,T.id_comp]
  | succ b ih =>
    simp only [sOver,mul_def,T.comp_assoc]
    rw [← T.comp_assoc,T.cup_X_left n p (k+b+1) (by omega) (by omega) hp,
      T.comp_assoc,ih (by omega)]

/-- A single strand passes over both ends of an inserted cup. -/
theorem sOver_cup (hB : B ≠ 0) (hδ : HδB T B) (n k b j : ℕ)
    (hkn : k+b < n) (hj : j ≤ b) :
    T.comp (T.sOver B (n+2) k (b+2)) (T.cup n (k+1+j)) =
      T.comp (T.cup n (k+j)) (T.sOver B n k b) := by
  induction b generalizing j with
  | zero =>
    have ej : j=0 := by omega
    subst j
    simp only [sOver,mul_one,Nat.add_zero]
    simp only [one_def,T.comp_id]
    simpa [show k+1+1=k+2 by omega] using T.XX_cup hB hδ n k (by omega)
  | succ b ih =>
    by_cases hjb : j ≤ b
    · rw [show b+1+2=(b+2)+1 by omega,sOver,mul_def,T.comp_assoc,
        ih j (by omega) hjb,← T.comp_assoc]
      rw [show k+(b+2)+1 = (k+b+1)+2 by omega,
        ← T.cup_X_right n (k+j) (k+b+1) (by omega),T.comp_assoc]
      rfl
    · have ej : j=b+1 := by omega
      subst j
      rw [show b+1+2=(b+1)+1+1 by omega,sOver,sOver,mul_def,mul_def]
      rw [T.comp_assoc,T.comp_assoc,← T.cup_sOver_left n (k+1+(b+1)) k (b+1) (by omega) (by omega),
        ← T.comp_assoc,← T.comp_assoc]
      simp only [show k+(b+2)+1=(k+b+1)+2 by omega,
        show k+1+(b+1)=(k+b+1)+1 by omega,
        show k+(b+1)=k+b+1 by omega]
      have hx := T.XX_cup hB hδ n (k+b+1) (by omega)
      rw [mul_def] at hx
      rw [hx]
/-- A block crossing carries an inserted cup to the opposite side. -/
theorem Xab_cup (hB : B ≠ 0) (hδ : HδB T B) (n k a b j : ℕ)
    (hn : k+a+b ≤ n) (hj : j ≤ b) :
    T.comp (T.Xab B (n+2) k a (b+2)) (T.cup n (k+a+j)) =
      T.comp (T.cup n (k+j)) (T.Xab B n k a b) := by
  induction a with
  | zero => simp only [Xab,one_def,T.comp_id,T.id_comp,Nat.add_zero]
  | succ a ih =>
    rw [Xab_succ,mul_def,T.comp_assoc,
      show k+(a+1)+j=(k+a)+1+j by omega,
      T.sOver_cup hB hδ n (k+a) b j (by omega) hj,
      ← T.comp_assoc,ih (by omega),T.comp_assoc]
    rw [← mul_def,← Xab_succ]

/-- A cable passes over a complete nested cup stack, at every cable size. -/
theorem Xab_cupsG (hB : B ≠ 0) (hδ : HδB T B) (n k a : ℕ)
    (hn : k+a ≤ n) : ∀ m : ℕ,
    T.comp (T.Xab B (n+2*m) k a (2*m)) (T.cupsG n (k+a) m) = T.cupsG n k m
  | 0 => by simp only [Nat.mul_zero,Nat.add_zero,Xab_zero_right,cupsG,one_def,T.id_comp]
  | m+1 => by
    change T.comp (T.Xab B (n+2*m+2) k a (2*m+2))
      (T.comp (T.cup (n+2*m) (k+a+m)) (T.cupsG n (k+a) m)) =
      T.comp (T.cup (n+2*m) (k+m)) (T.cupsG n k m)
    rw [← T.comp_assoc,T.Xab_cup hB hδ (n+2*m) k a (2*m) m (by omega) (by omega),
      T.comp_assoc,Xab_cupsG hB hδ n k a hn m]

/-- The two adjacent crossings move the right cup to the left, for any color. -/
theorem three_cables_cup (hB : B ≠ 0) (hδ : HδB T B) (n : ℕ) :
    T.comp (T.Xab B (n+2*n) n n n * T.Xab B (n+2*n) 0 n n)
      (T.cupsG n n n) = T.cupsG n 0 n := by
  have hs := T.Xab_split_right (B := B) (n+2*n) 0 n n n
  simp only [Nat.zero_add] at hs
  rw [← hs,show n+n=2*n by omega]
  simpa only [Nat.zero_add] using T.Xab_cupsG hB hδ n 0 n (by omega) n

/-- The opposite positive crossing pair moves the left cup to the right. -/
theorem three_cables_cup_reverse (hB : B ≠ 0) (hδ : HδB T B) (n : ℕ) :
    T.comp (T.Xab B (n+2*n) 0 n n * T.Xab B (n+2*n) n n n)
      (T.cupsG n 0 n) = T.cupsG n n n := by
  have h := T.three_cables_cup (inv_ne_zero hB) (HδB.inv T hδ) n
  have h0 := T.Xab_inv (inv_ne_zero hB) (HδB.inv T hδ) (n+2*n) 0 n n (by omega)
  have h1 := T.Xab_inv (inv_ne_zero hB) (HδB.inv T hδ) (n+2*n) n n n (by omega)
  simp only [inv_inv] at h0 h1
  have hm :
      (T.Xab B (n+2*n) 0 n n * T.Xab B (n+2*n) n n n) *
      (T.Xab B⁻¹ (n+2*n) n n n * T.Xab B⁻¹ (n+2*n) 0 n n) = 1 := by
    calc
      _ = T.Xab B (n+2*n) 0 n n *
        (T.Xab B (n+2*n) n n n * T.Xab B⁻¹ (n+2*n) n n n) *
        T.Xab B⁻¹ (n+2*n) 0 n n := by simp only [mul_assoc]
      _ = 1 := by rw [h1,mul_one,h0]
  have hh := congrArg
    (fun f => T.comp (T.Xab B (n+2*n) 0 n n * T.Xab B (n+2*n) n n n) f) h
  rw [← T.comp_assoc,← mul_def,hm,one_def,T.id_comp] at hh
  exact hh.symm

#print axioms sOver_cup
#print axioms Xab_cup
#print axioms Xab_cupsG
#print axioms three_cables_cup
#print axioms three_cables_cup_reverse
end JonesRec.TLC.TLCat
