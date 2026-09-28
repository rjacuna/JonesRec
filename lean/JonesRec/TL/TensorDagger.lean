import JonesRec.TL.Dagger
import JonesRec.TL.Tensor

/-!
# The dagger of the tensor model

The tensor model `tensorCat A hA` carries a dagger (`TLCat.Dagger`): `x ↦ J^{⊗n} xᵀ J^{⊗m}` with
`J = diag (1, -1)`, entrywise `dagM x g f = sg n g * sg m f * x f g`. It is contravariant (`dagM_mul`),
unital (`dagM_one`), an involution (`dagM_dagM`), commutes with adding a strand (`dagM_wrM`), exchanges
cups and caps (`dagM_cupEnd`, `dagM_capEnd`, `dagM_cupP`), preserves the quantum trace (`qtr_dagM`) and the
generated span `HomS` (`gen_dagM`, `dagM_mem`). Assembled: `tensorDagger`.
-/

namespace JonesRec.TLC.Tensor

variable {K : Type*} [Field K] (A : K)

/-- The sign `(-1)^a` of one strand state, `J = diag (1, -1)`. -/
def sgn (a : Fin 2) : K := if a = 0 then 1 else -1
/-- The sign of a bit-string, the diagonal of `J^{⊗n}`. -/
def sg (n : ℕ) (f : Fin n → Fin 2) : K := ∏ j, sgn (f j)

omit [Field K] in
theorem sgn_mul_self [Field K] (a : Fin 2) : sgn (K := K) a * sgn a = 1 := by
  fin_cases a <;> simp [sgn]

theorem sg_mul_self (n : ℕ) (f : Fin n → Fin 2) : sg (K := K) n f * sg n f = 1 := by
  rw [sg, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ => sgn_mul_self _

theorem sg_snoc (n : ℕ) (f : Fin n → Fin 2) (a : Fin 2) : sg (K := K) (n + 1) (Fin.snoc f a) = sg n f * sgn a := by
  simp [sg, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **The tensor-model dagger** `x ↦ J^{⊗n} xᵀ J^{⊗m}`, entrywise. -/
def dagM {n m : ℕ} (x : M K n m) : M K m n := fun g f => sg n g * sg m f * x f g

theorem dagM_mul {n m k : ℕ} (x : M K m k) (y : M K n m) : dagM (x * y) = dagM y * dagM x := by
  ext g f
  simp only [dagM, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have := sg_mul_self (K := K) m h
  linear_combination (sg n g * sg k f * x f h * y h g) * this.symm

theorem dagM_one (n : ℕ) : dagM (1 : M K n n) = 1 := by
  ext g f
  simp only [dagM, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · subst h1; rw [sg_mul_self, one_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem dagM_dagM {n m : ℕ} (x : M K n m) : dagM (dagM x) = x := by
  ext f g
  simp only [dagM]
  have h1 := sg_mul_self (K := K) n g
  have h2 := sg_mul_self (K := K) m f
  linear_combination (sg n g * sg n g * x f g) * h2 + x f g * h1

theorem dagM_wrM {n m : ℕ} (x : M K n m) : dagM (wrM x) = wrM (dagM x) := by
  apply ext_snoc
  intro g a f b
  simp only [dagM, wrM_snoc, sg_snoc]
  by_cases h : b = a
  · subst h; rw [if_pos rfl, if_pos rfl]
    have := sgn_mul_self (K := K) b
    linear_combination (sg n g * sg m f * x f g) * this
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem sgn_U (a b : Fin 2) : sgn (K := K) a * sgn b * U A a b = C A a b := by
  fin_cases a <;> fin_cases b <;> simp [sgn, U, C]

theorem dagM_cupEnd (n : ℕ) : dagM (cupEnd A n) = capEnd A n := by
  ext g f
  rw [← Fin.snoc_init_self f, ← Fin.snoc_init_self (Fin.init f)]
  simp only [dagM, cupEnd_snoc, capEnd_snoc, sg_snoc]
  by_cases h : Fin.init (Fin.init f) = g
  · subst h
    rw [if_pos rfl, if_pos rfl]
    generalize Fin.init (Fin.init f) = g
    have := sg_mul_self (K := K) n g
    generalize Fin.init f (Fin.last n) = a
    generalize f (Fin.last (n + 1)) = b
    rw [show sg n g * (sg n g * sgn a * sgn b) * U A a b = (sg n g * sg n g) * (sgn a * sgn b * U A a b) by ring,
      this, one_mul]
    fin_cases a <;> fin_cases b <;> simp [sgn, U, C]
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem qtr_dagM (n : ℕ) (x : M K n n) : qtr A n (dagM x) = qtr A n x := by
  simp only [qtr_apply, dagM]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sg_mul_self, one_mul]

theorem dagM_add {n m : ℕ} (x y : M K n m) : dagM (x + y) = dagM x + dagM y := by
  ext g f; simp only [dagM, Matrix.add_apply]; ring

theorem dagM_smul {n m : ℕ} (c : K) (x : M K n m) : dagM (c • x) = c • dagM x := by
  ext g f; simp only [dagM, Matrix.smul_apply, smul_eq_mul]; ring

theorem dagM_capEnd (n : ℕ) : dagM (capEnd A n) = cupEnd A n := by
  rw [← dagM_cupEnd, dagM_dagM]

theorem gen_dagM {n m : ℕ} {x : M K n m} (hx : Gen A n m x) : Gen A m n (dagM x) := by
  induction hx with
  | id n => rw [dagM_one]; exact Gen.id n
  | cup n => rw [dagM_cupEnd]; exact Gen.cap n
  | cap n => rw [dagM_capEnd]; exact Gen.cup n
  | wr _ ih => rw [dagM_wrM]; exact Gen.wr ih
  | comp _ _ ihx ihy => rw [dagM_mul]; exact Gen.comp ihy ihx

theorem dagM_mem {n m : ℕ} {x : M K n m} (hx : x ∈ HomS A n m) : dagM x ∈ HomS A m n := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (gen_dagM A hx)
  | zero => rw [show dagM (0 : M K n m) = 0 by ext; simp [dagM]]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [dagM_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [dagM_smul]; exact Submodule.smul_mem _ c hx

theorem dagM_cupP (n i : ℕ) : dagM (cupP A n i) = capP A n i := by
  induction n with
  | zero => exact dagM_cupEnd A 0
  | succ n ih =>
    by_cases h : i ≤ n
    · rw [cupP_succ_of_le A n i h, capP_succ_of_le A n i h, dagM_wrM, ih]
    · rw [cupP_of_ge A (n + 1) i (by omega), capP_of_ge A (n + 1) i (by omega), dagM_cupEnd]

/-- **The dagger of the tensor model.** -/
noncomputable def tensorDagger (hA : A ≠ 0) : TLCat.Dagger (tensorCat A hA) where
  dag := { toFun := fun x => ⟨dagM x.1, dagM_mem A x.2⟩
           map_add' := fun x y => Subtype.ext (dagM_add x.1 y.1)
           map_smul' := fun c x => Subtype.ext (dagM_smul c x.1) }
  dag_comp x y := Subtype.ext (dagM_mul x.1 y.1)
  dag_id n := Subtype.ext (dagM_one n)
  dag_wr x := Subtype.ext (dagM_wrM x.1)
  dag_cup n i _ := Subtype.ext (dagM_cupP A n i)
  dag_dag x := Subtype.ext (dagM_dagM x.1)
  tr_dag n x := qtr_dagM A n x.1

end JonesRec.TLC.Tensor

#print axioms JonesRec.TLC.Tensor.dagM_cupP
#print axioms JonesRec.TLC.Tensor.qtr_dagM
#print axioms JonesRec.TLC.Tensor.dagM_mem
#print axioms JonesRec.TLC.Tensor.tensorDagger
