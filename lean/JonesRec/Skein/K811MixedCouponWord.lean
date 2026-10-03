import JonesRec.Skein.FusionCouponLeft
import JonesRec.Skein.FusionCouponMirror
import JonesRec.Skein.K811ParallelCut

/-! Mixed-width replay of the unchanged eight-letter braid. These three
cup transports are the actual braid segments of the component circulation,
not a same-color substitution or a proposed peripheral relation. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

/-- A cup beyond both crossed blocks leaves their braid untouched. -/
theorem actual_cup_beyond_block (T : TLCat.{u} K) (A : K)
    (N p k a b : ℕ) (hp : p ≤ N) (hk : k+a+b ≤ p) :
    T.comp (T.Xab A (N+2) k a b) (T.cup N p) =
      T.comp (T.cup N p) (T.Xab A N k a b) := by
  symm
  induction a with
  | zero => simp only [TLCat.Xab, T.one_def, T.comp_id, T.id_comp]
  | succ a ih =>
    rw [T.Xab_succ, T.Xab_succ]
    exact T.cup_mul (ih (by omega)) (T.cup_sOver_left N p (k+a) b (by omega) hp)

/-- The one-cup instance of the already checked left-block stack slide. -/
theorem actual_left_single_cup (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (N k a b i : ℕ)
    (hn : k+a+b ≤ N) (hi : i ≤ a) :
    T.comp (T.Xab A (N+2) k (a+2) b) (T.cup N (k+i)) =
      T.comp (T.cup N (k+b+i)) (T.Xab A N k a b) := by
  simpa only [Nat.mul_one, TLCat.cupsG_succ, TLCat.cupsG_zero,
    Nat.mul_zero, Nat.add_zero, T.comp_id] using
      actual_left_cup_stack_slide T A hA hδ N k a b i 1 hn hi

/-- Chronological colored replay: after the eight crossings, cable order
is b,c,a. The multiplication order agrees with the stored cable convention. -/
noncomputable def mixed811Word (T : TLCat.{u} K) (A : K)
    (N a b c : ℕ) : T.End N :=
  T.comp (T.Xab A N b a c)
    (T.comp (T.Xab A⁻¹ N 0 a b)
      (T.comp (T.Xab A⁻¹ N 0 b a)
        (T.comp (T.Xab A N b c a)
          (T.comp (T.Xab A N b a c)
            (T.comp (T.Xab A⁻¹ N 0 a b)
              (T.comp (T.Xab A N a c b) (T.Xab A N a b c)))))))

/-- The uniform-width specialization is literally the stored cable word;
no change of braid closure, word reversal or quantum parameter is made. -/
theorem mixed811_uniform_actual (T : TLCat.{u} K) (A : K) (n : ℕ) :
    mixed811Word T A (n+n+n) n n n = T.cable A n K811BoundaryWord.word := by
  unfold mixed811Word
  rw [K811BoundaryWord.word]
  simp only [TLCat.cable, T.mul_def, T.one_def, T.id_comp, T.comp_assoc]
  rfl

/-- Width casts transport the literal mixed word, without altering any
block widths or letter signs. -/
theorem mixed811_width_cast (T : TLCat.{u} K) (A : K) {N M : ℕ}
    (h : N=M) (a b c : ℕ) :
    T.comp (T.eqH h) (mixed811Word T A N a b c) =
      T.comp (mixed811Word T A M a b c) (T.eqH h) := by
  subst M
  rw [T.eqH_self, T.id_comp, T.comp_id]

/-- Literal raw-cut binding in the cup-stack ambient width, allowing
component circulation to use the mixed-word identities without hiding casts. -/
theorem raw811Cut_mixed_word (T : TLCat.{u} K) (A : K) (n : ℕ) :
    raw811Cut T A n =
      T.comp (T.capsG n 0 n)
        (T.comp (mixed811Word T A (n+2*n) n n n) (T.cupsG n 0 n)) := by
  unfold raw811Cut
  rw [← mixed811_uniform_actual T A n]
  rw [← T.comp_assoc (T.eqH _) (mixed811Word T A (n+n+n) n n n),
    mixed811_width_cast T A (by omega : n+n+n=n+2*n) n n n,
    T.comp_assoc, ← T.comp_assoc (T.eqH _) (T.eqH _),
    T.eqH_comp_eqH, T.eqH_self, T.id_comp]

theorem mixed811_cup_cable1 (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (N a b c i : ℕ) (hN : a+b+c ≤ N)
    (hi : i ≤ a) :
    T.comp (mixed811Word T A (N+2) (a+2) (b) (c))
      (T.cup N (i)) =
    T.comp (T.cup N (b+c+i)) (mixed811Word T A N a b c) := by
  have h1 : T.comp (T.Xab A (N+2) (a+2) (b) (c)) (T.cup N (i)) =
      T.comp (T.cup N (i)) (T.Xab A N (a) (b) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (T.cup_Xab_right (B := A) N (i) (a) (b) (c) (by omega)).symm
  have h2 : T.comp (T.Xab A (N+2) (a+2) (c) (b)) (T.cup N (i)) =
      T.comp (T.cup N (i)) (T.Xab A N (a) (c) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (T.cup_Xab_right (B := A) N (i) (a) (c) (b) (by omega)).symm
  have h3 : T.comp (T.Xab A⁻¹ (N+2) (0) (a+2) (b)) (T.cup N (i)) =
      T.comp (T.cup N (b+i)) (T.Xab A⁻¹ N (0) (a) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_left_single_cup T A⁻¹ (inv_ne_zero hA) hδ.inv N (0) (a) (b) i (by omega) hi
  have h4 : T.comp (T.Xab A (N+2) (b) (a+2) (c)) (T.cup N (b+i)) =
      T.comp (T.cup N (b+c+i)) (T.Xab A N (b) (a) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_left_single_cup T A hA hδ N (b) (a) (c) i (by omega) hi
  have h5 : T.comp (T.Xab A (N+2) (b) (c) (a+2)) (T.cup N (b+c+i)) =
      T.comp (T.cup N (b+i)) (T.Xab A N (b) (c) (a)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using T.Xab_cup hA hδ N (b) (c) (a) i (by omega) hi
  have h6 : T.comp (T.Xab A⁻¹ (N+2) (0) (b) (a+2)) (T.cup N (b+i)) =
      T.comp (T.cup N (i)) (T.Xab A⁻¹ N (0) (b) (a)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using T.Xab_cup (inv_ne_zero hA) hδ.inv N (0) (b) (a) i (by omega) hi
  have h7 : T.comp (T.Xab A⁻¹ (N+2) (0) (a+2) (b)) (T.cup N (i)) =
      T.comp (T.cup N (b+i)) (T.Xab A⁻¹ N (0) (a) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_left_single_cup T A⁻¹ (inv_ne_zero hA) hδ.inv N (0) (a) (b) i (by omega) hi
  have h8 : T.comp (T.Xab A (N+2) (b) (a+2) (c)) (T.cup N (b+i)) =
      T.comp (T.cup N (b+c+i)) (T.Xab A N (b) (a) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_left_single_cup T A hA hδ N (b) (a) (c) i (by omega) hi
  unfold mixed811Word
  simp only [T.comp_assoc]
  rw [h1]
  rw [← T.comp_assoc (T.Xab A (N+2) (a+2) (c) (b)) (T.cup N (i)), h2, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (a+2) (b)) (T.cup N (i)), h3, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b) (a+2) (c)) (T.cup N (b+i)), h4, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b) (c) (a+2)) (T.cup N (b+c+i)), h5, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (b) (a+2)) (T.cup N (b+i)), h6, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (a+2) (b)) (T.cup N (i)), h7, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b) (a+2) (c)) (T.cup N (b+i)), h8, T.comp_assoc]

theorem mixed811_cup_cable2 (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (N a b c i : ℕ) (hN : a+b+c ≤ N)
    (hi : i ≤ b) :
    T.comp (mixed811Word T A (N+2) (a) (b+2) (c))
      (T.cup N (a+i)) =
    T.comp (T.cup N (i)) (mixed811Word T A N a b c) := by
  have h1 : T.comp (T.Xab A (N+2) (a) (b+2) (c)) (T.cup N (a+i)) =
      T.comp (T.cup N (a+c+i)) (T.Xab A N (a) (b) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_left_single_cup T A hA hδ N (a) (b) (c) i (by omega) hi
  have h2 : T.comp (T.Xab A (N+2) (a) (c) (b+2)) (T.cup N (a+c+i)) =
      T.comp (T.cup N (a+i)) (T.Xab A N (a) (c) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using T.Xab_cup hA hδ N (a) (c) (b) i (by omega) hi
  have h3 : T.comp (T.Xab A⁻¹ (N+2) (0) (a) (b+2)) (T.cup N (a+i)) =
      T.comp (T.cup N (i)) (T.Xab A⁻¹ N (0) (a) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using T.Xab_cup (inv_ne_zero hA) hδ.inv N (0) (a) (b) i (by omega) hi
  have h4 : T.comp (T.Xab A (N+2) (b+2) (a) (c)) (T.cup N (i)) =
      T.comp (T.cup N (i)) (T.Xab A N (b) (a) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (T.cup_Xab_right (B := A) N (i) (b) (a) (c) (by omega)).symm
  have h5 : T.comp (T.Xab A (N+2) (b+2) (c) (a)) (T.cup N (i)) =
      T.comp (T.cup N (i)) (T.Xab A N (b) (c) (a)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (T.cup_Xab_right (B := A) N (i) (b) (c) (a) (by omega)).symm
  have h6 : T.comp (T.Xab A⁻¹ (N+2) (0) (b+2) (a)) (T.cup N (i)) =
      T.comp (T.cup N (a+i)) (T.Xab A⁻¹ N (0) (b) (a)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_left_single_cup T A⁻¹ (inv_ne_zero hA) hδ.inv N (0) (b) (a) i (by omega) hi
  have h7 : T.comp (T.Xab A⁻¹ (N+2) (0) (a) (b+2)) (T.cup N (a+i)) =
      T.comp (T.cup N (i)) (T.Xab A⁻¹ N (0) (a) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using T.Xab_cup (inv_ne_zero hA) hδ.inv N (0) (a) (b) i (by omega) hi
  have h8 : T.comp (T.Xab A (N+2) (b+2) (a) (c)) (T.cup N (i)) =
      T.comp (T.cup N (i)) (T.Xab A N (b) (a) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (T.cup_Xab_right (B := A) N (i) (b) (a) (c) (by omega)).symm
  unfold mixed811Word
  simp only [T.comp_assoc]
  rw [h1]
  rw [← T.comp_assoc (T.Xab A (N+2) (a) (c) (b+2)) (T.cup N (a+c+i)), h2, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (a) (b+2)) (T.cup N (a+i)), h3, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b+2) (a) (c)) (T.cup N (i)), h4, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b+2) (c) (a)) (T.cup N (i)), h5, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (b+2) (a)) (T.cup N (i)), h6, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (a) (b+2)) (T.cup N (a+i)), h7, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b+2) (a) (c)) (T.cup N (i)), h8, T.comp_assoc]

theorem mixed811_cup_cable3 (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (N a b c i : ℕ) (hN : a+b+c ≤ N)
    (hi : i ≤ c) :
    T.comp (mixed811Word T A (N+2) (a) (b) (c+2))
      (T.cup N (a+b+i)) =
    T.comp (T.cup N (b+i)) (mixed811Word T A N a b c) := by
  have h1 : T.comp (T.Xab A (N+2) (a) (b) (c+2)) (T.cup N (a+b+i)) =
      T.comp (T.cup N (a+i)) (T.Xab A N (a) (b) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using T.Xab_cup hA hδ N (a) (b) (c) i (by omega) hi
  have h2 : T.comp (T.Xab A (N+2) (a) (c+2) (b)) (T.cup N (a+i)) =
      T.comp (T.cup N (a+b+i)) (T.Xab A N (a) (c) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_left_single_cup T A hA hδ N (a) (c) (b) i (by omega) hi
  have h3 : T.comp (T.Xab A⁻¹ (N+2) (0) (a) (b)) (T.cup N (a+b+i)) =
      T.comp (T.cup N (b+a+i)) (T.Xab A⁻¹ N (0) (a) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_cup_beyond_block T A⁻¹ N (a+b+i) (0) (a) (b) (by omega) (by omega)
  have h4 : T.comp (T.Xab A (N+2) (b) (a) (c+2)) (T.cup N (b+a+i)) =
      T.comp (T.cup N (b+i)) (T.Xab A N (b) (a) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using T.Xab_cup hA hδ N (b) (a) (c) i (by omega) hi
  have h5 : T.comp (T.Xab A (N+2) (b) (c+2) (a)) (T.cup N (b+i)) =
      T.comp (T.cup N (b+a+i)) (T.Xab A N (b) (c) (a)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_left_single_cup T A hA hδ N (b) (c) (a) i (by omega) hi
  have h6 : T.comp (T.Xab A⁻¹ (N+2) (0) (b) (a)) (T.cup N (b+a+i)) =
      T.comp (T.cup N (a+b+i)) (T.Xab A⁻¹ N (0) (b) (a)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_cup_beyond_block T A⁻¹ N (b+a+i) (0) (b) (a) (by omega) (by omega)
  have h7 : T.comp (T.Xab A⁻¹ (N+2) (0) (a) (b)) (T.cup N (a+b+i)) =
      T.comp (T.cup N (b+a+i)) (T.Xab A⁻¹ N (0) (a) (b)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using actual_cup_beyond_block T A⁻¹ N (a+b+i) (0) (a) (b) (by omega) (by omega)
  have h8 : T.comp (T.Xab A (N+2) (b) (a) (c+2)) (T.cup N (b+a+i)) =
      T.comp (T.cup N (b+i)) (T.Xab A N (b) (a) (c)) := by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using T.Xab_cup hA hδ N (b) (a) (c) i (by omega) hi
  unfold mixed811Word
  simp only [T.comp_assoc]
  rw [h1]
  rw [← T.comp_assoc (T.Xab A (N+2) (a) (c+2) (b)) (T.cup N (a+i)), h2, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (a) (b)) (T.cup N (a+b+i)), h3, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b) (a) (c+2)) (T.cup N (b+a+i)), h4, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b) (c+2) (a)) (T.cup N (b+i)), h5, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (b) (a)) (T.cup N (b+a+i)), h6, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A⁻¹ (N+2) (0) (a) (b)) (T.cup N (a+b+i)), h7, T.comp_assoc]
  rw [← T.comp_assoc (T.Xab A (N+2) (b) (a) (c+2)) (T.cup N (b+a+i)), h8, T.comp_assoc]


/-- Cap transport through the actual word, retaining its chronological order. -/
theorem mixed811_cap_cable1 (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N a b c i : ℕ) (hN : a+b+c ≤ N) (hi : i ≤ a) :
    T.comp (T.cap N (b+c+i))
      (mixed811Word T A (N+2) (a+2) (b) (c)) =
    T.comp (mixed811Word T A N a b c) (T.cap N (i)) := by
  have h1 : T.comp (T.cap N (i)) (T.Xab A (N+2) (a+2) (b) (c)) =
      T.comp (T.Xab A N (a) (b) (c)) (T.cap N (i)) := by
    have h := congrArg (fun z => D.dag z) ((T.cup_Xab_right (B := A) N (i) (a) (c) (b) (by omega)).symm)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h2 : T.comp (T.cap N (i)) (T.Xab A (N+2) (a+2) (c) (b)) =
      T.comp (T.Xab A N (a) (c) (b)) (T.cap N (i)) := by
    have h := congrArg (fun z => D.dag z) ((T.cup_Xab_right (B := A) N (i) (a) (b) (c) (by omega)).symm)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h3 : T.comp (T.cap N (b+i)) (T.Xab A⁻¹ (N+2) (0) (a+2) (b)) =
      T.comp (T.Xab A⁻¹ N (0) (a) (b)) (T.cap N (i)) := by
    have h := congrArg (fun z => D.dag z) (T.Xab_cup (inv_ne_zero hA) hδ.inv N (0) (b) (a) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h4 : T.comp (T.cap N (b+c+i)) (T.Xab A (N+2) (b) (a+2) (c)) =
      T.comp (T.Xab A N (b) (a) (c)) (T.cap N (b+i)) := by
    have h := congrArg (fun z => D.dag z) (T.Xab_cup hA hδ N (b) (c) (a) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h5 : T.comp (T.cap N (b+i)) (T.Xab A (N+2) (b) (c) (a+2)) =
      T.comp (T.Xab A N (b) (c) (a)) (T.cap N (b+c+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_left_single_cup T A hA hδ N (b) (a) (c) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h6 : T.comp (T.cap N (i)) (T.Xab A⁻¹ (N+2) (0) (b) (a+2)) =
      T.comp (T.Xab A⁻¹ N (0) (b) (a)) (T.cap N (b+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_left_single_cup T A⁻¹ (inv_ne_zero hA) hδ.inv N (0) (a) (b) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h7 : T.comp (T.cap N (b+i)) (T.Xab A⁻¹ (N+2) (0) (a+2) (b)) =
      T.comp (T.Xab A⁻¹ N (0) (a) (b)) (T.cap N (i)) := by
    have h := congrArg (fun z => D.dag z) (T.Xab_cup (inv_ne_zero hA) hδ.inv N (0) (b) (a) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h8 : T.comp (T.cap N (b+c+i)) (T.Xab A (N+2) (b) (a+2) (c)) =
      T.comp (T.Xab A N (b) (a) (c)) (T.cap N (b+i)) := by
    have h := congrArg (fun z => D.dag z) (T.Xab_cup hA hδ N (b) (c) (a) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  unfold mixed811Word
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+c+i)) (T.Xab A (N+2) (b) (a+2) (c)), h8, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+i)) (T.Xab A⁻¹ (N+2) (0) (a+2) (b)), h7, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (i)) (T.Xab A⁻¹ (N+2) (0) (b) (a+2)), h6, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+i)) (T.Xab A (N+2) (b) (c) (a+2)), h5, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+c+i)) (T.Xab A (N+2) (b) (a+2) (c)), h4, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+i)) (T.Xab A⁻¹ (N+2) (0) (a+2) (b)), h3, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (i)) (T.Xab A (N+2) (a+2) (c) (b)), h2, T.comp_assoc]
  rw [h1]

/-- Cap transport through the actual word, retaining its chronological order. -/
theorem mixed811_cap_cable2 (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N a b c i : ℕ) (hN : a+b+c ≤ N) (hi : i ≤ b) :
    T.comp (T.cap N (i))
      (mixed811Word T A (N+2) (a) (b+2) (c)) =
    T.comp (mixed811Word T A N a b c) (T.cap N (a+i)) := by
  have h1 : T.comp (T.cap N (a+c+i)) (T.Xab A (N+2) (a) (b+2) (c)) =
      T.comp (T.Xab A N (a) (b) (c)) (T.cap N (a+i)) := by
    have h := congrArg (fun z => D.dag z) (T.Xab_cup hA hδ N (a) (c) (b) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h2 : T.comp (T.cap N (a+i)) (T.Xab A (N+2) (a) (c) (b+2)) =
      T.comp (T.Xab A N (a) (c) (b)) (T.cap N (a+c+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_left_single_cup T A hA hδ N (a) (b) (c) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h3 : T.comp (T.cap N (i)) (T.Xab A⁻¹ (N+2) (0) (a) (b+2)) =
      T.comp (T.Xab A⁻¹ N (0) (a) (b)) (T.cap N (a+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_left_single_cup T A⁻¹ (inv_ne_zero hA) hδ.inv N (0) (b) (a) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h4 : T.comp (T.cap N (i)) (T.Xab A (N+2) (b+2) (a) (c)) =
      T.comp (T.Xab A N (b) (a) (c)) (T.cap N (i)) := by
    have h := congrArg (fun z => D.dag z) ((T.cup_Xab_right (B := A) N (i) (b) (c) (a) (by omega)).symm)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h5 : T.comp (T.cap N (i)) (T.Xab A (N+2) (b+2) (c) (a)) =
      T.comp (T.Xab A N (b) (c) (a)) (T.cap N (i)) := by
    have h := congrArg (fun z => D.dag z) ((T.cup_Xab_right (B := A) N (i) (b) (a) (c) (by omega)).symm)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h6 : T.comp (T.cap N (a+i)) (T.Xab A⁻¹ (N+2) (0) (b+2) (a)) =
      T.comp (T.Xab A⁻¹ N (0) (b) (a)) (T.cap N (i)) := by
    have h := congrArg (fun z => D.dag z) (T.Xab_cup (inv_ne_zero hA) hδ.inv N (0) (a) (b) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h7 : T.comp (T.cap N (i)) (T.Xab A⁻¹ (N+2) (0) (a) (b+2)) =
      T.comp (T.Xab A⁻¹ N (0) (a) (b)) (T.cap N (a+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_left_single_cup T A⁻¹ (inv_ne_zero hA) hδ.inv N (0) (b) (a) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h8 : T.comp (T.cap N (i)) (T.Xab A (N+2) (b+2) (a) (c)) =
      T.comp (T.Xab A N (b) (a) (c)) (T.cap N (i)) := by
    have h := congrArg (fun z => D.dag z) ((T.cup_Xab_right (B := A) N (i) (b) (c) (a) (by omega)).symm)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  unfold mixed811Word
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (i)) (T.Xab A (N+2) (b+2) (a) (c)), h8, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (i)) (T.Xab A⁻¹ (N+2) (0) (a) (b+2)), h7, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (a+i)) (T.Xab A⁻¹ (N+2) (0) (b+2) (a)), h6, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (i)) (T.Xab A (N+2) (b+2) (c) (a)), h5, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (i)) (T.Xab A (N+2) (b+2) (a) (c)), h4, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (i)) (T.Xab A⁻¹ (N+2) (0) (a) (b+2)), h3, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (a+i)) (T.Xab A (N+2) (a) (c) (b+2)), h2, T.comp_assoc]
  rw [h1]

/-- Cap transport through the actual word, retaining its chronological order. -/
theorem mixed811_cap_cable3 (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A)
    (N a b c i : ℕ) (hN : a+b+c ≤ N) (hi : i ≤ c) :
    T.comp (T.cap N (b+i))
      (mixed811Word T A (N+2) (a) (b) (c+2)) =
    T.comp (mixed811Word T A N a b c) (T.cap N (a+b+i)) := by
  have h1 : T.comp (T.cap N (a+i)) (T.Xab A (N+2) (a) (b) (c+2)) =
      T.comp (T.Xab A N (a) (b) (c)) (T.cap N (a+b+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_left_single_cup T A hA hδ N (a) (c) (b) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h2 : T.comp (T.cap N (a+b+i)) (T.Xab A (N+2) (a) (c+2) (b)) =
      T.comp (T.Xab A N (a) (c) (b)) (T.cap N (a+i)) := by
    have h := congrArg (fun z => D.dag z) (T.Xab_cup hA hδ N (a) (b) (c) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h3 : T.comp (T.cap N (b+a+i)) (T.Xab A⁻¹ (N+2) (0) (a) (b)) =
      T.comp (T.Xab A⁻¹ N (0) (a) (b)) (T.cap N (a+b+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_cup_beyond_block T A⁻¹ N (a+b+i) (0) (b) (a) (by omega) (by omega))
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h4 : T.comp (T.cap N (b+i)) (T.Xab A (N+2) (b) (a) (c+2)) =
      T.comp (T.Xab A N (b) (a) (c)) (T.cap N (b+a+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_left_single_cup T A hA hδ N (b) (c) (a) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h5 : T.comp (T.cap N (b+a+i)) (T.Xab A (N+2) (b) (c+2) (a)) =
      T.comp (T.Xab A N (b) (c) (a)) (T.cap N (b+i)) := by
    have h := congrArg (fun z => D.dag z) (T.Xab_cup hA hδ N (b) (a) (c) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h6 : T.comp (T.cap N (a+b+i)) (T.Xab A⁻¹ (N+2) (0) (b) (a)) =
      T.comp (T.Xab A⁻¹ N (0) (b) (a)) (T.cap N (b+a+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_cup_beyond_block T A⁻¹ N (b+a+i) (0) (a) (b) (by omega) (by omega))
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h7 : T.comp (T.cap N (b+a+i)) (T.Xab A⁻¹ (N+2) (0) (a) (b)) =
      T.comp (T.Xab A⁻¹ N (0) (a) (b)) (T.cap N (a+b+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_cup_beyond_block T A⁻¹ N (a+b+i) (0) (b) (a) (by omega) (by omega))
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  have h8 : T.comp (T.cap N (b+i)) (T.Xab A (N+2) (b) (a) (c+2)) =
      T.comp (T.Xab A N (b) (a) (c)) (T.cap N (b+a+i)) := by
    have h := congrArg (fun z => D.dag z) (actual_left_single_cup T A hA hδ N (b) (c) (a) i (by omega) hi)
    simp (disch := omega) only [D.dag_comp, actual_dagger_block_cross T D,
      D.dag_cup] at h
    simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  unfold mixed811Word
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+i)) (T.Xab A (N+2) (b) (a) (c+2)), h8, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+a+i)) (T.Xab A⁻¹ (N+2) (0) (a) (b)), h7, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (a+b+i)) (T.Xab A⁻¹ (N+2) (0) (b) (a)), h6, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+a+i)) (T.Xab A (N+2) (b) (c+2) (a)), h5, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+i)) (T.Xab A (N+2) (b) (a) (c+2)), h4, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (b+a+i)) (T.Xab A⁻¹ (N+2) (0) (a) (b)), h3, T.comp_assoc]
  rw [← T.comp_assoc (T.cap N (a+b+i)) (T.Xab A (N+2) (a) (c+2) (b)), h2, T.comp_assoc]
  rw [h1]

#print axioms mixed811_cup_cable1
#print axioms mixed811_cup_cable2
#print axioms mixed811_cup_cable3
#print axioms mixed811_cap_cable1
#print axioms mixed811_cap_cable2
#print axioms mixed811_cap_cable3
end JonesRec.Skein
