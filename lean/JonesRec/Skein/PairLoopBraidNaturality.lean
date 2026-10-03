import JonesRec.Skein.BoundaryGenerators
import JonesRec.Skein.BoundaryChannel

/-! A pair-loop is fixed by a crossing inside that pair. This is genuine
TL loop naturality, independent of a fitted sphere-algebra relation and of
any vacuum quotient. It supplies the fixed-generator cases of the word DAG. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem firstPairLoop_commutes_firstBlock (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (B : K) (n : ℕ) :
    T.comp (firstPairLoop T A n) (T.Xab B (n + n + n) 0 n n) =
      T.comp (T.Xab B (n + n + n) 0 n n) (firstPairLoop T A n) := by
  have hn := bareEncircling_natural T D A hA hδ
    (T.Xab_mem_gen (B := B) (n + n) 0 n n)
  have h := congrArg (fun z => T.wrn n z) hn
  rw [T.wrn_comp, T.wrn_comp, T.wrn_Xab (n + n) 0 n n n (by omega)] at h
  exact h

theorem firstPairLoop_commutes_positiveCross (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (n : ℕ) :
    T.comp (firstPairLoop T A n) (T.cross A n 1) =
      T.comp (T.cross A n 1) (firstPairLoop T A n) := by
  simpa only [TLCat.cross, show (0 : ℤ) < 1 by decide, if_true,
    show Int.natAbs (1) ≠ 2 by decide, if_false] using
    firstPairLoop_commutes_firstBlock T D A hA hδ A n

#print axioms firstPairLoop_commutes_firstBlock

theorem lastPairLoop_commutes_lastBlock (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0)
    (B : K) (n : ℕ) :
    T.comp (lastPairLoop T hδ0 A n) (T.Xab B (n + n + n) n n n) =
      T.comp (T.Xab B (n + n + n) n n n) (lastPairLoop T hδ0 A n) := by
  have hn := bareEncircling_natural (T.shiftL n hδ0) (D.shiftL n hδ0) A hA hδ
    ((T.shiftL n hδ0).Xab_mem_gen (B := B) (n + n) 0 n n)
  rw [T.shiftL_Xab hδ0 n (n + n) 0 n n (by omega)] at hn
  simp only [Nat.add_zero] at hn
  change T.comp (bareEncircling (T.shiftL n hδ0) A (n + n))
      (T.Xab B (n + (n + n)) n n n) =
    T.comp (T.Xab B (n + (n + n)) n n n)
      (bareEncircling (T.shiftL n hδ0) A (n + n)) at hn
  unfold lastPairLoop
  simp only [T.comp_assoc]
  rw [← T.Xab_eqH (Nat.add_assoc n n n),
    ← T.comp_assoc (bareEncircling (T.shiftL n hδ0) A (n + n)), hn,
    T.comp_assoc, ← T.comp_assoc (T.eqH (Nat.add_assoc n n n).symm),
    ← T.Xab_eqH (Nat.add_assoc n n n).symm, T.comp_assoc]

theorem lastPairLoop_commutes_positiveCross (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ) :
    T.comp (lastPairLoop T hδ0 A n) (T.cross A n 2) =
      T.comp (T.cross A n 2) (lastPairLoop T hδ0 A n) := by
  simpa only [TLCat.cross, show (0 : ℤ) < 2 by decide, if_true,
    show Int.natAbs (2) = 2 by decide] using
    lastPairLoop_commutes_lastBlock T D A hA hδ hδ0 A n

#print axioms lastPairLoop_commutes_lastBlock
end JonesRec.Skein
