import Mathlib

/-! Witnessed numerator/denominator degree bounds. Arithmetic uses the
presented fractions, so cancellation cannot invalidate the upper bounds. -/
namespace JonesRec.Holonomic.RatFuncHeight
open Polynomial
variable {K : Type*} [Field K]
noncomputable section

def Bounded (f : RatFunc K) (B : ℕ) : Prop :=
  ∃ p d : K[X], d ≠ 0 ∧ p.natDegree ≤ B ∧ d.natDegree ≤ B ∧
    algebraMap K[X] (RatFunc K) d * f = algebraMap K[X] (RatFunc K) p

def intrinsic (f : RatFunc K) : ℕ := max f.num.natDegree f.denom.natDegree

theorem bounded_intrinsic (f : RatFunc K) : Bounded f (intrinsic f) := by
  refine ⟨f.num,f.denom,f.denom_ne_zero,le_max_left _ _,le_max_right _ _,?_⟩
  have hd : algebraMap K[X] (RatFunc K) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have he := RatFunc.num_div_denom f
  simpa only [mul_comm] using (eq_div_iff hd).mp he.symm

theorem mono {f : RatFunc K} {B C : ℕ} (h : Bounded f B) (hBC : B ≤ C) :
    Bounded f C := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := h
  exact ⟨p,d,hd,hp.trans hBC,hD.trans hBC,he⟩

theorem polynomial (p : K[X]) :
    Bounded (algebraMap K[X] (RatFunc K) p) p.natDegree := by
  exact ⟨p,1,one_ne_zero,le_rfl,by simp,by simp⟩

theorem constant (a : K) : Bounded (RatFunc.C a) 0 := by
  simpa using polynomial (C a)

theorem zero : Bounded (0 : RatFunc K) 0 := by simpa using constant (0:K)

theorem one : Bounded (1 : RatFunc K) 0 := by simpa using constant (1:K)

theorem mul {f g : RatFunc K} {B C : ℕ} (hf : Bounded f B) (hg : Bounded g C) :
    Bounded (f*g) (B+C) := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  obtain ⟨a,b,hb,ha,hbD,hg⟩ := hg
  refine ⟨p*a,d*b,mul_ne_zero hd hb,
    natDegree_mul_le.trans (Nat.add_le_add hp ha),
    natDegree_mul_le.trans (Nat.add_le_add hD hbD),?_⟩
  rw [map_mul,map_mul]
  calc
    _ = (algebraMap K[X] (RatFunc K) d*f)*(algebraMap K[X] (RatFunc K) b*g) := by ring
    _ = _ := by rw [he,hg]

theorem add {f g : RatFunc K} {B C : ℕ} (hf : Bounded f B) (hg : Bounded g C) :
    Bounded (f+g) (B+C) := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  obtain ⟨a,b,hb,ha,hbD,hg⟩ := hg
  refine ⟨p*b+d*a,d*b,mul_ne_zero hd hb,?_,
    natDegree_mul_le.trans (Nat.add_le_add hD hbD),?_⟩
  · exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hp hbD))
      (natDegree_mul_le.trans (Nat.add_le_add hD ha)))
  · simp only [map_add,map_mul]
    calc
      _ = (algebraMap K[X] (RatFunc K) d*f)*algebraMap K[X] (RatFunc K) b +
          algebraMap K[X] (RatFunc K) d*(algebraMap K[X] (RatFunc K) b*g) := by ring
      _ = _ := by rw [he,hg]

theorem neg {f : RatFunc K} {B : ℕ} (hf : Bounded f B) : Bounded (-f) B := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  refine ⟨-p,d,hd,by simpa using hp,hD,?_⟩
  simpa using congrArg Neg.neg he

theorem inv {f : RatFunc K} {B : ℕ} (hf : Bounded f B) : Bounded f⁻¹ B := by
  by_cases hz : f = 0
  · subst f
    simpa using mono (zero (K:=K)) (Nat.zero_le B)
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  have hd' : algebraMap K[X] (RatFunc K) d ≠ 0 := RatFunc.algebraMap_ne_zero hd
  have hp' : p ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact mul_ne_zero hd' hz he
  refine ⟨d,p,hp',hD,hp,?_⟩
  rw [←he,mul_assoc,mul_inv_cancel₀ hz,mul_one]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) (B : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded (f i) (B i)) :
    Bounded (∑ i ∈ s, f i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (K:=K)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) (B : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded (f i) (B i)) :
    Bounded (∏ i ∈ s, f i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (K:=K)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- A whole finite coefficient family can be cleared at a cost equal to the
sum of its presented heights, including every numerator's degree. -/
theorem common_denominator {ι : Type*} [Fintype ι]
    (f : ι → RatFunc K) (B : ι → ℕ) (hf : ∀ i, Bounded (f i) (B i)) :
    ∃ d : K[X], d ≠ 0 ∧ d.natDegree ≤ ∑ i, B i ∧
      ∃ p : ι → K[X], ∀ i, (p i).natDegree ≤ ∑ j, B j ∧
        algebraMap K[X] (RatFunc K) d * f i = algebraMap K[X] (RatFunc K) (p i) := by
  classical
  choose p d hd hp hD he using hf
  let D := ∏ i, d i
  have hDn : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  have hDeg : D.natDegree ≤ ∑ i, B i :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun i _ => hD i))
  refine ⟨D,hDn,hDeg,fun i => (∏ j ∈ Finset.univ.erase i, d j)*p i,?_⟩
  intro i
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hsplit : D = (∏ j ∈ Finset.univ.erase i, d j)*d i :=
    (Finset.prod_erase_mul _ _ hi).symm
  constructor
  · apply natDegree_mul_le.trans
    apply (Nat.add_le_add
      ((natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun j _ => hD j))) (hp i)).trans
    exact le_of_eq (Finset.sum_erase_add _ _ hi)
  · rw [hsplit,map_mul,map_mul,mul_assoc,he]

/-- Clearing a polynomial-Q family preserves its Q-degree and bounds every
remaining base-parameter coefficient by the number of input coefficients
times their uniform presented height. -/
theorem clear_polynomial_family {ι : Type*} [Fintype ι]
    (f : ι → (RatFunc K)[X]) (D H : ℕ)
    (hD : ∀ i, (f i).natDegree ≤ D)
    (hH : ∀ i (j : Fin (D+1)), Bounded ((f i).coeff j.val) H) :
    ∃ d : K[X], d ≠ 0 ∧ d.natDegree ≤ Fintype.card ι*(D+1)*H ∧
      ∃ p : ι → K[X][X], (∀ i, (p i).natDegree ≤ D) ∧
        (∀ i j, ((p i).coeff j).natDegree ≤ Fintype.card ι*(D+1)*H) ∧
        ∀ i, (p i).map (algebraMap K[X] (RatFunc K)) =
          C (algebraMap K[X] (RatFunc K) d)*f i := by
  classical
  obtain ⟨d,hd,hdb,a,ha⟩ := common_denominator
    (fun z : ι × Fin (D+1) => (f z.1).coeff z.2.val)
    (fun _ => H) (fun z => hH z.1 z.2)
  have hcount : (∑ _ : ι × Fin (D+1), H) = Fintype.card ι*(D+1)*H := by
    simp [Nat.mul_assoc]
  rw [hcount] at hdb ha
  let p : ι → K[X][X] := fun i => ofFn (D+1) (fun j => a (i,j))
  refine ⟨d,hd,hdb,p,?_,?_,?_⟩
  · intro i
    exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  · intro i j
    by_cases hj : j < D+1
    · simpa only [p,ofFn_coeff_eq_val_of_lt _ hj] using (ha (i,⟨j,hj⟩)).1
    · simp only [p,ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),natDegree_zero]
      exact Nat.zero_le _
  · intro i
    ext j
    rw [coeff_map,coeff_C_mul]
    by_cases hj : j < D+1
    · simpa only [p,ofFn_coeff_eq_val_of_lt _ hj] using (ha (i,⟨j,hj⟩)).2.symm
    · rw [show (f i).coeff j = 0 from coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hD i) (by omega))]
      simp [p,ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj)]

end
end JonesRec.Holonomic.RatFuncHeight
