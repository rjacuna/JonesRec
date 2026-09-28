import JonesRec.TL.Vertex

/-!
# The dagger (mirror image) on a Temperley–Lieb category

Optional structure over `T` (`Cat.lean` does not ask for it): a linear contravariant involution `D.dag` with
`† cup = cap` (for `i ≤ n`, the range `Cat.lean` constrains), `† wr = wr †` and `tr ∘ † = tr`. From these
axioms: the letters, the Jones–Wenzl idempotents `f`, `fsh`, `ff` and the partial closures are self-adjoint or
swap (`dag_e`, `dag_JWf`, `dag_f`, `dag_fsh`, `dag_ff`, `dag_cupsN`), and the positional vertex and its dual are exchanged: `† V = Vs` (`dag_V`, `dag_Vs`).
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

variable {K : Type*} [Field K]

/-- **A dagger on a Temperley–Lieb category**: the mirror image in a horizontal line.  Optional data over `T`
(`Cat.lean` does not ask for it); the tensor model has one (`J^{⊗n} xᵀ J^{⊗m}`), and so does every `shiftL`. -/
structure Dagger (T : TLCat.{u} K) where
  dag : ∀ {n m : ℕ}, T.Hom n m →ₗ[K] T.Hom m n
  dag_comp : ∀ {n m k : ℕ} (x : T.Hom m k) (y : T.Hom n m), dag (T.comp x y) = T.comp (dag y) (dag x)
  dag_id : ∀ n, dag (T.id n) = T.id n
  dag_wr : ∀ {n m : ℕ} (x : T.Hom n m), dag (T.wr x) = T.wr (dag x)
  dag_cup : ∀ n i, i ≤ n → dag (T.cup n i) = T.cap n i
  dag_dag : ∀ {n m : ℕ} (x : T.Hom n m), dag (dag x) = x
  tr_dag : ∀ n (x : T.Hom n n), T.tr n (dag x) = T.tr n x

namespace Dagger

variable {T : TLCat.{u} K} (D : Dagger T)

theorem dag_cap (n i : ℕ) (hi : i ≤ n) : D.dag (T.cap n i) = T.cup n i := by
  rw [← D.dag_cup n i hi, D.dag_dag]

theorem dag_mul {n : ℕ} (x y : T.End n) : D.dag (x * y) = D.dag y * D.dag x := D.dag_comp x y

theorem dag_one (n : ℕ) : D.dag (1 : T.End n) = 1 := D.dag_id n

theorem dag_e (n i : ℕ) : D.dag (T.e n i) = T.e n i := by
  match n with
  | 0 => simp [e]
  | 1 => simp [e]
  | n + 2 =>
    simp only [e]
    split_ifs with h
    · rw [D.dag_comp, D.dag_cup n (i - 1) (by omega), D.dag_cap n (i - 1) (by omega)]
    · simp

/-- Any Temperley–Lieb structure whose letters are self-adjoint has a self-adjoint Jones–Wenzl idempotent. -/
theorem dag_JWf {n : ℕ} (S : JW.TL K (T.End n)) (hS : ∀ i, D.dag (S.e i) = S.e i) :
    ∀ m, D.dag (JW.f S m) = JW.f S m
  | 0 => by simp [dag_one]
  | 1 => by simp [dag_one]
  | m + 2 => by
    rw [JW.f_add_two, map_sub, map_smul, dag_mul, dag_mul, hS, dag_JWf S hS (m + 1), mul_assoc]

theorem dag_f (n m : ℕ) : D.dag (T.f n m) = T.f n m := D.dag_JWf (T.tl n) (fun i => D.dag_e n i) m

theorem dag_fsh (n k m : ℕ) : D.dag (T.fsh n k m) = T.fsh n k m :=
  D.dag_JWf (T.tlShift n k) (fun i => D.dag_e n (k + i)) m

theorem dag_ff (N a b : ℕ) (hab : a + b ≤ N) : D.dag (T.ff N a b) = T.ff N a b := by
  rw [ff, dag_mul, D.dag_f, D.dag_fsh]
  exact (T.f_comm_fsh N a a b le_rfl hab).symm

theorem dag_cupsN (n p : ℕ) : ∀ m, D.dag (T.cupsN n p m) = T.capsN n p m
  | 0 => D.dag_id _
  | m + 1 => by rw [cupsN_succ, D.dag_comp, D.dag_cup _ _ (by omega), dag_cupsN n p m, capsN_succ]

/-- **`† V = Vs`.** -/
theorem dag_V (m n p : ℕ) : D.dag (T.V m n p) = T.Vs m n p := by
  rw [V, D.dag_comp, D.dag_comp, D.dag_f, D.dag_cupsN, D.dag_ff _ _ _ (by omega), Vs, T.comp_assoc]

theorem dag_Vs (m n p : ℕ) : D.dag (T.Vs m n p) = T.V m n p := by
  rw [← D.dag_V, D.dag_dag]

end Dagger
end TLCat
end TLC
end JonesRec

-- Axiom check: each prints only the three standard axioms.
#print axioms JonesRec.TLC.TLCat.Dagger.dag_cap
#print axioms JonesRec.TLC.TLCat.Dagger.dag_mul
#print axioms JonesRec.TLC.TLCat.Dagger.dag_one
#print axioms JonesRec.TLC.TLCat.Dagger.dag_e
#print axioms JonesRec.TLC.TLCat.Dagger.dag_JWf
#print axioms JonesRec.TLC.TLCat.Dagger.dag_f
#print axioms JonesRec.TLC.TLCat.Dagger.dag_fsh
#print axioms JonesRec.TLC.TLCat.Dagger.dag_ff
#print axioms JonesRec.TLC.TLCat.Dagger.dag_cupsN
#print axioms JonesRec.TLC.TLCat.Dagger.dag_V
#print axioms JonesRec.TLC.TLCat.Dagger.dag_Vs
